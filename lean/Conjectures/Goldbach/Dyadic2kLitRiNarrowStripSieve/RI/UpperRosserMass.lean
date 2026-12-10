import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.FirstRosserDensity
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.FirstSwitchMass
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.PresievedMassBasics

/-! Upper bound on the actual totient mass of the first switch. -/

open Filter Finset
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace Dyadic2k.RI
noncomputable section

open Dyadic2k.P3star (twinConstant twinConstant_pos)

private theorem firstRosserProfile_identity (t : ℝ) :
    (4 * twinConstant / a) * rosserUpperProfile (firstRosserParameter t) = firstSwitchProfile t := by
  unfold rosserUpperProfile firstRosserParameter firstSwitchProfile firstSwitchShape wideArg
  have ha : a ≠ 0 := by norm_num [a]
  by_cases hd : design - t = 0
  · simp [hd]
  · field_simp

private theorem firstRosserProfile_bounded :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc a middle,
      0 ≤ rosserUpperProfile (firstRosserParameter t) ∧ rosserUpperProfile (firstRosserParameter t) ≤ K := by
  have ha : 0 < a := by norm_num [a]
  have hC : ContinuousOn (fun t => rosserUpperProfile (firstRosserParameter t)) (Set.Icc a middle) := by
    have hP : Continuous firstRosserParameter := by unfold firstRosserParameter; fun_prop
    have hnum : Continuous (fun t => 1 + profilePrimitive (max 0 (firstRosserParameter t - 3))) :=
      continuous_const.add (profilePrimitive_max_continuous.comp (hP.sub continuous_const))
    refine ContinuousOn.div (f := fun t => 1 + profilePrimitive (max 0 (firstRosserParameter t - 3)))
      (g := firstRosserParameter) hnum.continuousOn hP.continuousOn ?_
    intro t ht
    have h : 0 < design - t := (by norm_num [design, middle, b] : 0 < design - middle).trans_le
      (sub_le_sub_left ht.2 _)
    exact (div_pos h ha).ne'
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hC).bddAbove
  refine ⟨max 0 K, le_max_left _ _, ?_⟩
  intro t ht
  have h : 0 < design - t := (by norm_num [design, middle, b] : 0 < design - middle).trans_le
    (sub_le_sub_left ht.2 _)
  refine ⟨?_, (hK ⟨t, ht, rfl⟩).trans (le_max_right _ _)⟩
  unfold rosserUpperProfile firstRosserParameter
  exact div_nonneg (by linarith [profilePrimitive_nonneg (le_max_left 0 ((design - t) / a - 3))])
    (div_nonneg h.le ha.le)

private theorem prime_coprime_presievedUpper {z z₀ B q d : ℕ} {sU : ArithmeticFunction ℝ}
    (hU : HasPrimeSupport (oddPrimesUpTo z) sU) (hz : z < z₀) (hq : q.Prime) (hlo : z₀ ≤ q)
    (hd : presievedUpper sU (rosserArithmeticWeight (largeRosserPrimes z z₀) B true) d ≠ 0) :
    q.Coprime d := by
  classical
  let Q := largeRosserPrimes z z₀
  let R := rosserArithmeticWeight Q B true
  have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ Odd p := by
    obtain ⟨_, hP, hodd⟩ := mem_filter.mp (mem_sdiff.mp hp).1
    exact ⟨hP, hodd⟩
  have hR : HasPrimeSupport Q R := fun n hn => (rosserArithmeticWeight_support Q B true hQ hn).2.2.2
  change (sU * R) d ≠ 0 at hd
  rw [convolution_apply] at hd
  obtain ⟨l, hl, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hdl := Nat.mem_divisors.mp hl
  have heq := Nat.mul_div_cancel' hdl.1
  by_contra hcop
  have hdiv : q ∣ d := not_not.mp (mt hq.coprime_iff_not_dvd.mpr hcop)
  rw [← heq] at hdiv
  rcases hq.dvd_mul.mp hdiv with h | h
  · have hl₀ : l ≠ 0 := by rintro rfl; simp at hprod
    have hmem := hU l (left_ne_zero_of_mul hprod) (Nat.mem_primeFactors.mpr ⟨hq, h, hl₀⟩)
    have hlt := mem_range.mp (mem_filter.mp hmem).1
    omega
  · have hr₀ : d / l ≠ 0 := by intro h0; simp [h0] at hprod
    have hmem := hR (d / l) (right_ne_zero_of_mul hprod) (Nat.mem_primeFactors.mpr ⟨hq, h, hr₀⟩)
    exact not_lt_of_ge hlo (largeRosserPrimes_mem hmem).2.2

set_option maxHeartbeats 500000 in
theorem upperRosser_normalized_eventually_le {ε σ : ℝ} (hε : 0 < ε)
    (hσ : σ + design ≤ 14 / 25) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < e₀ →
      ∀ (z : ℕ → ℕ) (sL sU : ℕ → ArithmeticFunction ℝ),
        (∀ᶠ k in atTop, z k < cutoffLo k ∧
          AuxiliarySieveSpec (z k) (dyadicFloorPower σ k) e (sL k) (sU k)) →
        ∀ᶠ k in atTop,
          let Q := largeRosserPrimes (z k) (cutoffLo k)
          let w j := presievedUpper (sU k) (rosserArithmeticWeight Q (firstSwitchLevel k j) true)
          normalizedTotientMass k (switchCoeff (cutoffLo k) (cutoffMid k) (firstSwitchUpper k w)) ≤
            4 * twinConstant * (∫ t in a..middle, firstSwitchShape t / t) + ε := by
  classical
  obtain ⟨δ, hδ, integrate⟩ := firstSwitch_integrate ε hε
  obtain ⟨K, hK, hbnd⟩ := firstRosserProfile_bounded
  let C := 4 * twinConstant / a
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (mul_pos (by norm_num) twinConstant_pos) (by norm_num [a])
  let err (ν : ℝ) := ((C + ν) * (1 + ν) - C) * K + (C + ν) * (1 + ν) * ν
  have hErr : Continuous err := by unfold err; fun_prop
  have h₀ : err 0 = 0 := by simp [err]
  have hev := (hErr.continuousAt (x := 0)).tendsto.eventually
    (eventually_lt_nhds (show err 0 < δ by rwa [h₀]))
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp hev
  let ν := r / 2
  have hν : 0 < ν := by positivity
  have hδ' : err ν < δ := hnear (by rw [Real.dist_eq, sub_zero, abs_of_pos hν]; dsimp [ν]; linarith)
  let e₀ := Real.log (1 + ν)
  have he₀ : 0 < e₀ := Real.log_pos (by linarith)
  refine ⟨e₀, he₀, ?_⟩
  intro e he he' z sL sU haux
  let Q (k : ℕ) := largeRosserPrimes (z k) (cutoffLo k)
  let w (k j : ℕ) :=
    presievedUpper (sU k) (rosserArithmeticWeight (Q k) (firstSwitchLevel k j) true)
  have hexp : Real.exp e ≤ 1 + ν := by
    have hh := Real.exp_le_exp.mpr he'.le
    rwa [Real.exp_log (by positivity : 0 < 1 + ν)] at hh
  refine integrate (fun k => firstSwitchUpper k (w k)) ?_ ?_
  · filter_upwards [haux] with k hk q d hq hd
    change (if inBand (cutoffLo k) (cutoffMid k) q then w k (Nat.log 2 q) d else 0) ≠ 0 at hd
    rw [ite_eq_left hq] at hd
    exact prime_coprime_presievedUpper hk.2.2.2.2.1 hk.1 hq.1 hq.2.1 hd
  · let G := suzukiLowerSieveAmplitude
    have hG : 0 < G := by dsimp [G]; rw [rosserSieveAmplitude_eq]; positivity
    let ρ := (design - middle - a) / 2
    have hρ : 0 < ρ := by norm_num [ρ, design, middle, b, a]
    have hT := dyadicCast_tendsto_atTop
    have hN := rosserNormalizer_tendsto.eventually_lt_const (show C < C + ν by linarith)
    have hU := firstRosser_density_uniform (mul_pos hG hν)
    have hcut (k q : ℕ) (hq : inBand (cutoffLo k) (cutoffMid k) q) :
        dyadicFloorPower σ k * firstSwitchLevel k (Nat.log 2 q) ≤ sieveLevel k / q := by
      apply (Nat.le_div_iff_mul_le hq.1.pos).mpr
      have hq' := (firstSwitchBin_prime_bounds ⟨hq.2.1, hq.2.2, rfl⟩ hq.1.pos).1
      calc
        _ ≤ dyadicFloorPower σ k * firstSwitchLevel k (Nat.log 2 q) * binEnd (Nat.log 2 q) :=
          Nat.mul_le_mul_left _ hq'
        _ = dyadicFloorPower σ k * (binEnd (Nat.log 2 q) * firstSwitchLevel k (Nat.log 2 q)) := by ring
        _ ≤ dyadicFloorPower σ k * dyadicFloorPower design k :=
          Nat.mul_le_mul_left _ (firstSwitchLevel_product_le k _)
        _ ≤ sieveLevel k := dyadicFloorPower_mul_le hσ k
    filter_upwards [haux, hU, hN, hT.eventually_gt_atTop 1, firstSwitchLevel_eventually_ge 2,
      firstSwitchLevel_eventually_lower hρ] with k hk hU' hN' hH hD hlevel q hq
    obtain ⟨hz, hss, hsb, hspL, hspU, hsp, haL, haU, haV, haLU⟩ := hk
    let H : ℝ := ((2 ^ k : ℕ) : ℝ)
    let t := Real.log q / Real.log H
    let D := firstSwitchLevel k (Nat.log 2 q)
    let A := dyadicFloorPower σ k
    let V := goldbachEulerProduct (z k)
    let W := rosserDensityProduct (Q k)
    let u := rosserUpperProfile (firstRosserParameter t)
    obtain ⟨hco, hprime⟩ := mem_filter.mp hq
    have hqi := mem_Ico.mp hco
    have hqB : inBand (cutoffLo k) (cutoffMid k) q := ⟨hprime, hqi.1, hqi.2⟩
    have ht := switchPrimeBand_exponent_mem hH hq
    have hU₀ := (hbnd t ht).1
    have hU₁ := (hbnd t ht).2
    have hpr (p : ℕ) (hp : p ∈ Q k) : p.Prime ∧ 2 < p :=
      ⟨(largeRosserPrimes_mem hp).1, (largeRosserPrimes_mem hp).2.1⟩
    have hros := hU' q hq (Q k) hpr (fun p hp => (largeRosserPrimes_mem hp).2.2)
    change oddTotientMass D (rosserArithmeticWeight (Q k) D true) ≤ W * (G * u + G * ν) at hros
    rw [← mul_add] at hros
    have hDL : cutoffLo k ≤ D := by
      apply Nat.ceil_le.mpr
      have htm : t ≤ middle := ht.2
      have h_exp : a ≤ design - t - ρ := by dsimp [ρ] at hρ ⊢; linarith
      exact (Real.rpow_le_rpow_of_exponent_le hH.le h_exp).trans (hlevel q hq)
    have hmass := (narrowPresievedRosser_weights (z k) (cutoffLo k) A D (sieveLevel k / q)
      (by omega) hz hDL (by have := hD q hq; omega) (hcut k q hqB)
      (sL k) (sU k) hspL hspU hss hsb hsp).2.2.2.2
    have hV : 0 ≤ V := goldbachEulerProduct_nonneg _
    have ha0 := hV.trans haV
    have hW : 0 ≤ W := rosserDensityProduct_nonneg _ (fun p hp => (hpr p hp).2)
    have hW' : 0 ≤ W * (G * (u + ν)) := mul_nonneg hW (mul_nonneg hG.le (add_nonneg hU₀ hν.le))
    have hM := (mul_le_mul_of_nonneg_left hros ha0).trans (mul_le_mul_of_nonneg_right haU hW')
    have hmass' : oddTotientMass (sieveLevel k / q) (w k (Nat.log 2 q)) ≤
        V * W * G * (Real.exp e * (u + ν)) := by
      rw [hmass]
      convert hM using 1
      ring
    have hlog := Real.log_natCast_nonneg (2 ^ k : ℕ)
    have hscale := mul_le_mul_of_nonneg_left hmass' hlog
    rw [goldbachEulerProduct_mul_large hz] at hscale
    have hstep : Real.log H * oddTotientMass (sieveLevel k / q) (w k (Nat.log 2 q)) ≤
        rosserNormalizer k * Real.exp e * (u + ν) := by
      convert hscale using 1
      unfold rosserNormalizer
      ring
    have hstep' := mul_le_mul_of_nonneg_right
      (mul_le_mul hN'.le hexp (Real.exp_pos _).le (add_nonneg hC.le hν.le)) (add_nonneg hU₀ hν.le)
    have herr : (C + ν) * (1 + ν) * (u + ν) ≤ C * u + err ν := by
      have hcoef : 0 ≤ (C + ν) * (1 + ν) - C := by nlinarith
      have hh := mul_le_mul_of_nonneg_left hU₁ hcoef
      unfold err
      linarith only [show (C + ν) * (1 + ν) * (u + ν) - C * u =
          ((C + ν) * (1 + ν) - C) * u + (C + ν) * (1 + ν) * ν by ring, hh]
    have hout := hstep.trans (hstep'.trans (herr.trans (add_le_add_right hδ'.le _)))
    rw [show C * u = firstSwitchProfile t from firstRosserProfile_identity t] at hout
    simpa only [firstSwitchUpper, ite_eq_left hqB, oddTotientMass, H, t] using hout

end
end Dyadic2k.RI
