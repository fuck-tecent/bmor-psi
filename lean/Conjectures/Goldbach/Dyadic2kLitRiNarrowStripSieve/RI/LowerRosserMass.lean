import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.PresievedMassBasics
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.ProfileIdentities
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserProfiles
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.AsymptoticReduction
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.DyadicSwitchDesign

/-! Lower main term for the presieved Rosser weight at the design level. -/

open Filter Finset MeasureTheory
open scoped Topology
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace Dyadic2k.RI
noncomputable section

open Dyadic2k.P3star (twinConstant twinConstant_pos)

private theorem rosserLowerProfile_pos {s : ℝ} (hs : 4 ≤ s) : 0 < rosserLowerProfile s := by
  unfold rosserLowerProfile
  have hlog : 0 < Real.log (s - 1) := Real.log_pos (by linarith)
  have hi : 0 ≤ ∫ t in (0 : ℝ)..(s - 4), profilePrimitive t / (3 + t) := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    exact div_nonneg (profilePrimitive_nonneg ht.1) (by linarith [ht.1])
  exact div_pos (by linarith) (by linarith)

private theorem rosserLowerProfile_continuousAt {s : ℝ} (hs : 4 < s) :
    ContinuousAt rosserLowerProfile s := by
  let f (t : ℝ) := profilePrimitive (max 0 t) / (3 + max 0 t)
  have hm : Continuous (fun t : ℝ => max 0 t) := continuous_const.max continuous_id
  have hf : Continuous f :=
    profilePrimitive_max_continuous.div (continuous_const.add hm)
      (fun t => by linarith [le_max_left (0 : ℝ) t])
  have hF : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, f u) :=
    intervalIntegral.continuous_primitive (fun t₁ t₂ => hf.intervalIntegrable t₁ t₂) 0
  have hcont : ContinuousAt (fun t : ℝ =>
      (Real.log (t - 1) + ∫ u in (0 : ℝ)..t - 4, f u) / t) s := by
    have hshift : Continuous (fun t : ℝ => t - 4) := continuous_id.sub continuous_const
    have hlog := ((continuous_id.sub continuous_const).continuousAt (x := s)).log
      (by linarith : s - 1 ≠ 0)
    exact (hlog.add (hF.comp hshift).continuousAt).div continuousAt_id (by linarith)
  apply hcont.congr
  filter_upwards [eventually_gt_nhds hs] with t ht
  unfold rosserLowerProfile
  congr 1
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (show 0 ≤ t - 4 by linarith)]
  intro u hu
  simp only [f, max_eq_right hu.1]

private theorem cutoffLo_eventually_le_rosserRoot {s : ℝ} (hs : 0 < s) (hsa : s * a < design) :
    ∀ᶠ k in atTop,
      cutoffLo k ≤ ⌈(dyadicFloorPower design k : ℝ) ^ (1 / s)⌉₊ := by
  let H (k : ℕ) : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hH : Tendsto H atTop atTop := dyadicCast_tendsto_atTop
  have hgap := sub_pos.mpr hsa
  have hd : 0 < design := by norm_num [design]
  filter_upwards [hH.eventually_gt_atTop 1,
    ((tendsto_rpow_atTop hgap).comp hH).eventually_ge_atTop 2] with k hk hkg
  have hH₀ : 0 < H k := zero_lt_one.trans hk
  have hbig : 2 * H k ^ (s * a) ≤ H k ^ design := by
    calc
      _ ≤ H k ^ (design - s * a) * H k ^ (s * a) :=
        mul_le_mul_of_nonneg_right hkg (by positivity)
      _ = _ := by rw [← Real.rpow_add hH₀, sub_add_cancel]
  have hfloor : H k ^ (s * a) ≤ (dyadicFloorPower design k : ℝ) := by
    have h := half_le_nat_floor (Real.one_le_rpow hk.le hd.le)
    exact (by linarith : H k ^ (s * a) ≤ H k ^ design / 2).trans h
  have hroot : H k ^ a ≤ (dyadicFloorPower design k : ℝ) ^ (1 / s) := by
    have h := Real.rpow_le_rpow (by positivity) hfloor (by positivity : 0 ≤ 1 / s)
    rw [← Real.rpow_mul hH₀.le, show s * a * (1 / s) = a by field_simp] at h
    exact h
  exact Nat.ceil_mono hroot

set_option maxHeartbeats 500000 in
theorem lowerRosser_normalized_eventually_ge {ε σ : ℝ} (hε : 0 < ε)
    (hσ : σ + design ≤ 14 / 25) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < e₀ →
      ∀ (z : ℕ → ℕ) (sL sU : ℕ → ArithmeticFunction ℝ),
        (∀ᶠ k in atTop, z k < cutoffLo k ∧
          AuxiliarySieveSpec (z k) (dyadicFloorPower σ k) e (sL k) (sU k)) →
        ∀ᶠ k in atTop,
          let Q := largeRosserPrimes (z k) (cutoffLo k)
          let D := dyadicFloorPower design k
          4 * twinConstant * lowerRichertShape - ε ≤ normalizedTotientMass k
            (presievedLower (sL k) (sU k)
              (rosserArithmeticWeight Q D false) (rosserArithmeticWeight Q D true)) := by
  let s₀ := design / a
  let C := 4 * twinConstant / a
  have ha : 0 < a := by norm_num [a]
  have hs₀ : 4 < s₀ := by norm_num [s₀, a, design]
  have hs₀' : s₀ < 6 := by norm_num [s₀, a, design]
  have hC : 0 < C := by dsimp [C]; exact div_pos (mul_pos (by norm_num) twinConstant_pos) ha
  have hid : C * rosserLowerProfile s₀ = 4 * twinConstant * lowerRichertShape := by
    unfold lowerRichertShape rosserLowerProfile C s₀ width
    rw [show design / a - 1 = (design - a) / a by field_simp]
    field_simp [show design ≠ 0 by norm_num [design]]
  have hApp := ((rosserLowerProfile_continuousAt hs₀).const_mul C).tendsto.eventually
    (eventually_gt_nhds (show C * rosserLowerProfile s₀ - ε / 2 < C * rosserLowerProfile s₀ by linarith))
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp hApp
  let δ := min (r / 2) ((s₀ - 4) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  let s := s₀ - δ
  have hs : 4 ≤ s := by dsimp [s]; linarith [min_le_right (r / 2) ((s₀ - 4) / 2)]
  have hs' : s ≤ 6 := by dsimp [s]; linarith
  have hsa : s * a < design := by
    have h₀ : s₀ * a = design := div_mul_cancel₀ _ ha.ne'
    dsimp [s]
    nlinarith [mul_pos ha hδ]
  have hclose : dist s s₀ < r := by
    rw [Real.dist_eq, show s - s₀ = -δ by dsimp [s]; ring, abs_neg, abs_of_pos hδ]
    linarith [min_le_left (r / 2) ((s₀ - 4) / 2)]
  have hAPP : C * rosserLowerProfile s₀ - ε / 2 < C * rosserLowerProfile s := hnear hclose
  let m (e : ℝ) :=
    rosserLowerProfile s - e - (Real.exp e - 1 + e * Real.exp e) * (1 / 3 + e)
  have hm : Continuous m := by unfold m; fun_prop
  have hm₀ : m 0 = rosserLowerProfile s := by simp [m]
  have hev := (hm.continuousAt (x := 0)).const_mul C |>.tendsto.eventually
    (eventually_gt_nhds (show C * rosserLowerProfile s₀ - ε < C * m 0 by rw [hm₀]; linarith))
  obtain ⟨r₀, hr₀, hr₀p⟩ := Metric.eventually_nhds_iff.mp hev
  let e₀ := min r₀ (rosserLowerProfile s)
  have he₀ : 0 < e₀ := lt_min hr₀ (rosserLowerProfile_pos hs)
  refine ⟨e₀, he₀, ?_⟩
  intro e he he' z sL sU haux
  have hme : C * rosserLowerProfile s₀ - ε < C * m e :=
    hr₀p (by rw [Real.dist_eq, sub_zero, abs_of_pos he]; exact he'.trans_le (min_le_left _ _))
  have hfe : 0 ≤ rosserLowerProfile s - e := by
    have h := he'.trans_le (min_le_right r₀ (rosserLowerProfile s))
    linarith
  have hnormalizer := (rosserNormalizer_tendsto.mul_const (m e)).eventually_const_lt hme
  have hBpos : 0 < design := by norm_num [design]
  have hB := dyadicFloorPower_tendsto hBpos
  have hamp : 0 < suzukiLowerSieveAmplitude := by rw [rosserSieveAmplitude_eq]; positivity
  have herr : 0 < suzukiLowerSieveAmplitude * e := mul_pos hamp he
  have hL := hB.eventually (rosser_lower_density (show 2 ≤ s by linarith) herr)
  have hU := hB.eventually (rosser_upper_density (s := 3) (by norm_num) (by norm_num) herr)
  filter_upwards [haux, hL, hU, hnormalizer, cutoffLo_eventually_le_rosserRoot (show 0 < s by linarith) hsa,
    cutoffLo_eventually_le_rosserRoot (s := 3) (by norm_num) (by norm_num [design, a]),
    hB.eventually_ge_atTop (2 : ℕ)] with k hk hkl hku hmain hkroot hkroot' hkB
  obtain ⟨hz, hss, hsb, hspL, hspU, hsp, haL, haU, haB, haLU⟩ := hk
  let Q := largeRosserPrimes (z k) (cutoffLo k)
  let D := dyadicFloorPower design k
  let A := dyadicFloorPower σ k
  have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ 2 < p :=
    ⟨(largeRosserPrimes_mem hp).1, (largeRosserPrimes_mem hp).2.1⟩
  have hl := hkl Q hQ (fun p hp => (largeRosserPrimes_mem hp).2.2.trans_le hkroot)
  have hu := hku Q hQ (fun p hp => (largeRosserPrimes_mem hp).2.2.trans_le hkroot')
  rw [suzukiLowerFactor_eq_rosserLowerProfile hs hs', ← mul_sub] at hl
  rw [suzukiUpperFactor_eq_rosserUpperProfile (by norm_num : (1 : ℝ) < 3) (by norm_num),
    show rosserUpperProfile 3 = (1 : ℝ) / 3 by norm_num [rosserUpperProfile, profilePrimitive], ← mul_add] at hu
  have hAD : A * D ≤ sieveLevel k := dyadicFloorPower_mul_le hσ k
  have hcut : cutoffLo k ≤ D := by
    refine hkroot.trans (Nat.ceil_le.mpr ?_)
    exact Real.rpow_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ D))
      ((div_le_one (by linarith : 0 < s)).mpr (by linarith))
  have hmass := (narrowPresievedRosser_weights (z k) (cutoffLo k) A D (sieveLevel k)
    (by omega) hz hcut (by omega) hAD (sL k) (sU k) hspL hspU hss hsb hsp).2.2.2.1
  have hcombine := (presievedRosser_density_bounds (goldbachEulerProduct_nonneg (z k))
    (rosserDensityProduct_nonneg Q (fun p hp => (hQ p hp).2))
    (mul_nonneg hamp.le hfe) (mul_nonneg hamp.le (by linarith : 0 ≤ 1 / 3 + e))
    haL haU haB haLU hl hu).1
  rw [← hmass, goldbachEulerProduct_mul_large hz] at hcombine
  have hmul := mul_le_mul_of_nonneg_left hcombine (Real.log_natCast_nonneg (2 ^ k : ℕ))
  change 4 * twinConstant * lowerRichertShape - ε ≤
    Real.log ((2 ^ k : ℕ) : ℝ) * oddTotientMass (sieveLevel k) _
  rw [← hid]
  refine hmain.le.trans ?_
  refine le_trans ?_ hmul
  unfold rosserNormalizer m
  ring_nf
  exact le_rfl

end
end Dyadic2k.RI
