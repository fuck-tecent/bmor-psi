import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseSwitchedRem
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseSwitchedMass_P01

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.CoarseSwitchedMass (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical

open Complex MeasureTheory Set

set_option maxHeartbeats 1200000 in
theorem coarse_windows_cover_switchedTripleSum
    {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj} {envTab : CoarseEnvTab}
    {c : CoarseCellCertDP} (u : UnpackedCoarseCellDP gs trajs envTab c)
    {N : ℕ} (hN_pos : 0 < N)
    (hlo : (c.a : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (c.b : ℝ))
    (hvol_le : (c.volumeLo : ℝ) / (SCALE : ℝ) ≤ sieveVolume N (Real.exp ((c.zBin * c.step : ℕ) : ℝ)))
    {S_sw : FinDivSieve N}
    (hS_ev : ∀ n, (if ∀ p ∈ allOddSievePrimes N (Real.exp ((c.cutoff * c.step : ℕ) : ℝ)), ¬ p ∣ n then (1 : ℝ) else 0) ≤ S_sw.eval n)
    (hcut_le_a : c.cutoff * c.step ≤ c.a) (ha65 : c.a ≤ 65536) :
    let Z := Real.exp ((c.zBin * c.step : ℕ) : ℝ)
    let Y := Real.exp ((c.yBin * c.step : ℕ) : ℝ)
    let wins := buildCoarseFamilyWindows c.b c.step c.zBin c.yBin
    switchedTripleSum .linear N Z Y ≤
      ((c.swEndHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) +
      Real.log (N : ℝ) * coarseWindowTotalWeight N wins S_sw := by
  intro Z Y wins
  set Zc := Real.exp ((c.cutoff * c.step : ℕ) : ℝ)
  set Δ : ℝ := 1 / 1000
  have hΔ_pos : (0 : ℝ) < Δ := by dsimp [Δ]; norm_num
  have hS := SCALE_real_pos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by exact_mod_cast (by have := u.ha3684; omega : 0 < c.a)) hlo
  have hvol_pos : 0 < sieveVolume N Z :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast (u.hvol_eq ▸ u.hvolZ_pos)) hS) hvol_le
  have hXV_pos : 0 < modeVolumeX .linear (N : ℝ) * sieveVolume N Z := by
    unfold modeVolumeX modeNormConst; positivity

  have hdisj_med : ∀ n, oneMediumTriple Z Y n → ¬ zeroMediumTriple Y n := by
    intro n ⟨q1, r1, s1, hq1, _, _, _, hq1Y, _, _, hn1⟩ ⟨q2, r2, s2, hq2, hr2, hs2, hq2Y, hqr2, hrs2, hn2⟩
    have hdvd : q1 ∣ q2 * r2 * s2 := by rw [← hn2, hn1]; exact dvd_mul_of_dvd_left (dvd_mul_right q1 r1) s1
    rcases (hq1.dvd_mul.mp hdvd) with h12 | h3
    · rcases (hq1.dvd_mul.mp h12) with h1 | h2
      · have heq : (q1 : ℝ) = (q2 : ℝ) := by exact_mod_cast (Nat.prime_dvd_prime_iff_eq hq1 hq2).mp h1
        linarith
      · have heq : (q1 : ℝ) = (r2 : ℝ) := by exact_mod_cast (Nat.prime_dvd_prime_iff_eq hq1 hr2).mp h2
        have hlt : (q2 : ℝ) < (r2 : ℝ) := by exact_mod_cast hqr2
        linarith
    · have heq : (q1 : ℝ) = (s2 : ℝ) := by exact_mod_cast (Nat.prime_dvd_prime_iff_eq hq1 hs2).mp h3
      have hlt : (q2 : ℝ) < (s2 : ℝ) := by exact_mod_cast (lt_trans hqr2 hrs2)
      linarith

  have hS_nn : ∀ m : ℕ, 0 ≤ S_sw.eval m := fun m => by
    have h := hS_ev m
    have h0 : (0 : ℝ) ≤ (if ∀ p ∈ allOddSievePrimes N Zc, ¬ p ∣ m then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    exact h0.trans h

  have hkern_nn : ∀ u : ℝ, 0 ≤ (logSmoothLinearKernelC Δ u).re := fun x => by
    unfold logSmoothLinearKernelC
    split_ifs with h1 h2 h3
    · exact h1.le
    · rw [Complex.ofReal_re]
      have hl : Real.log x ≤ Δ := by have := Real.log_le_log h1 h3; rwa [Real.log_exp] at this
      exact mul_nonneg h1.le (sub_nonneg.mpr ((div_le_one hΔ_pos).mpr hl))
    · simp
    · simp

  set S1 := (sievedPrimesReal N Z).filter (fun p => oneMediumTriple Z Y (N - p))
  set S0 := (sievedPrimesReal N Z).filter (fun p => zeroMediumTriple Y (N - p))
  have hS1_split : ∑ p ∈ S1, primeShiftWeight .linear N p =
      (∑ p ∈ S1.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p) +
      (∑ p ∈ S1.filter (fun p => ¬ p ≤ Nat.floor Zc), primeShiftWeight .linear N p) :=
    (Finset.sum_filter_add_sum_filter_not S1 (fun p => p ≤ Nat.floor Zc) _).symm
  have hS0_split : ∑ p ∈ S0, primeShiftWeight .linear N p =
      (∑ p ∈ S0.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p) +
      (∑ p ∈ S0.filter (fun p => ¬ p ≤ Nat.floor Zc), primeShiftWeight .linear N p) :=
    (Finset.sum_filter_add_sum_filter_not S0 (fun p => p ≤ Nat.floor Zc) _).symm

  have hsmall_bd :
      (1 / 2 : ℝ) * (∑ p ∈ S1.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p) +
      (∑ p ∈ S0.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p) ≤
      ((c.swEndHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
    have hdisj_sm : Disjoint (S1.filter (fun p => p ≤ Nat.floor Zc)) (S0.filter (fun p => p ≤ Nat.floor Zc)) := by
      rw [Finset.disjoint_left]; intro p h1 h0
      exact hdisj_med (N - p) (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).2
    have hsub_sm : S1.filter (fun p => p ≤ Nat.floor Zc) ∪ S0.filter (fun p => p ≤ Nat.floor Zc) ⊆
        Finset.Icc 1 (Nat.floor Zc) := fun p hp => by
      simp only [Finset.mem_union, Finset.mem_filter, S1, S0, sievedPrimesReal, Finset.mem_Icc] at hp ⊢
      rcases hp with ⟨⟨⟨_, hp_pr, _, _⟩, _⟩, hle⟩ | ⟨⟨⟨_, hp_pr, _, _⟩, _⟩, hle⟩ <;> exact ⟨hp_pr.one_le, hle⟩
    have hpw_le : ∀ p ∈ S1.filter (fun p => p ≤ Nat.floor Zc) ∪ S0.filter (fun p => p ≤ Nat.floor Zc),
        primeShiftWeight .linear N p ≤ (c.b : ℝ) := fun p hp => by
      have hpN : p < N ∧ p.Prime := by
        simp only [Finset.mem_union, Finset.mem_filter, S1, S0, sievedPrimesReal, Finset.mem_range] at hp
        rcases hp with ⟨⟨⟨h1, h2, _, _⟩, _⟩, _⟩ | ⟨⟨⟨h1, h2, _, _⟩, _⟩, _⟩ <;> exact ⟨h1, h2⟩
      unfold primeShiftWeight modeWeight; dsimp only
      have hdiv_nn : 0 ≤ (p : ℝ) / (N : ℝ) := by positivity
      have hlogp_le : Real.log (p : ℝ) ≤ (c.b : ℝ) :=
        (Real.log_le_log (Nat.cast_pos.mpr hpN.2.pos) (Nat.cast_le.mpr hpN.1.le)).trans hhi
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpN.2.one_le)
      calc Real.log (p : ℝ) * (1 - (p : ℝ) / (N : ℝ))
          ≤ Real.log (p : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith) hlogp_nn
        _ ≤ (c.b : ℝ) := by linarith
    have hpw_nn : ∀ p ∈ S1.filter (fun p => p ≤ Nat.floor Zc), 0 ≤ primeShiftWeight .linear N p := fun p hp => by
      have hpN : p < N ∧ p.Prime := by
        simp only [Finset.mem_filter, S1, sievedPrimesReal, Finset.mem_range] at hp; exact ⟨hp.1.1.1, hp.1.1.2.1⟩
      unfold primeShiftWeight modeWeight; dsimp only
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hpN.2.one_le))
        (sub_nonneg.mpr ((div_le_one hNR).mpr (Nat.cast_le.mpr hpN.1.le)))
    have hhalf_le : (1 / 2 : ℝ) * (∑ p ∈ S1.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p) ≤
        ∑ p ∈ S1.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p := by
      have hnn := Finset.sum_nonneg hpw_nn; linarith
    have hsum_le_Zc :
        (∑ p ∈ S1.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p) +
        (∑ p ∈ S0.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p) ≤ Zc * (c.b : ℝ) := by
      rw [← Finset.sum_union hdisj_sm]
      calc _ ≤ ∑ _p ∈ S1.filter (fun p => p ≤ Nat.floor Zc) ∪ S0.filter (fun p => p ≤ Nat.floor Zc), (c.b : ℝ) :=
            Finset.sum_le_sum hpw_le
        _ ≤ ∑ _p ∈ Finset.Icc 1 (Nat.floor Zc), (c.b : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_sm fun _ _ _ => Nat.cast_nonneg _
        _ = ((Nat.floor Zc : ℕ) : ℝ) * (c.b : ℝ) := by simp
        _ ≤ Zc * (c.b : ℝ) := mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le) (Nat.cast_nonneg _)

    have hcoeff_mem : SciHi.MemUpper ((2 * (c.b : ℝ) * Real.exp (((c.cutoff * c.step : ℕ) : ℝ) - (c.a : ℝ))) / ((c.volumeLo : ℝ) / (SCALE : ℝ)))
        (((SciHi.ofNat (2 * c.b)).mul (expSciHiRat (((c.cutoff * c.step : ℕ) : ℤ) - (c.a : ℤ)) 1)).divPosLo c.volumeLo) := by
      have h2b := SciHi.ofNat_mem (2 * c.b)
      have hexp : SciHi.MemUpper (Real.exp (((c.cutoff * c.step : ℕ) : ℝ) - (c.a : ℝ)))
          (expSciHiRat (((c.cutoff * c.step : ℕ) : ℤ) - (c.a : ℤ)) 1) := by
        have h := expSciHiRat_mem (num := ((c.cutoff * c.step : ℕ) : ℤ) - (c.a : ℤ)) (den := 1) (by decide)
          (by rw [abs_le]; constructor <;> omega)
        simpa using h
      have hmul := SciHi.mul_mem (Nat.cast_nonneg _) (Real.exp_pos _).le h2b hexp
      have hdiv := SciHi.divPosLo_mem (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
        (u.hvol_eq ▸ u.hvolZ_pos) le_rfl hmul
      simpa [Nat.cast_mul] using hdiv
    have hswEnd_le := SciHi.toScaleHi_mem hcoeff_mem u.hswEnd_to
    have hN_ge_ea : Real.exp (c.a : ℝ) ≤ (N : ℝ) := (Real.le_log_iff_exp_le hNR).mp hlo
    have hvol_lo_pos : (0 : ℝ) < (c.volumeLo : ℝ) / (SCALE : ℝ) :=
      div_pos (by exact_mod_cast (u.hvol_eq ▸ u.hvolZ_pos)) hS
    have hZc_le : Zc * (c.b : ℝ) ≤
        ((2 * (c.b : ℝ) * Real.exp (((c.cutoff * c.step : ℕ) : ℝ) - (c.a : ℝ))) / ((c.volumeLo : ℝ) / (SCALE : ℝ))) *
          (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
      unfold modeVolumeX modeNormConst
      have h1 : Zc * (c.b : ℝ) = (2 * (c.b : ℝ) * Real.exp (((c.cutoff * c.step : ℕ) : ℝ) - (c.a : ℝ))) * (Real.exp (c.a : ℝ) / 2) := by
        dsimp [Zc]; rw [Real.exp_sub]; field_simp [(Real.exp_pos _).ne']
      rw [h1]
      have h2 : Real.exp (c.a : ℝ) / 2 ≤ (N : ℝ) / 2 := by linarith
      have h3 : (1 : ℝ) ≤ sieveVolume N Z / ((c.volumeLo : ℝ) / (SCALE : ℝ)) :=
        (one_le_div hvol_lo_pos).mpr hvol_le
      calc (2 * (c.b : ℝ) * Real.exp (((c.cutoff * c.step : ℕ) : ℝ) - (c.a : ℝ))) * (Real.exp (c.a : ℝ) / 2)
          ≤ (2 * (c.b : ℝ) * Real.exp (((c.cutoff * c.step : ℕ) : ℝ) - (c.a : ℝ))) * ((N : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (2 * (c.b : ℝ) * Real.exp (((c.cutoff * c.step : ℕ) : ℝ) - (c.a : ℝ))) * ((N : ℝ) / 2) *
              (sieveVolume N Z / ((c.volumeLo : ℝ) / (SCALE : ℝ))) :=
            le_mul_of_one_le_right (by positivity) h3
        _ = ((2 * (c.b : ℝ) * Real.exp (((c.cutoff * c.step : ℕ) : ℝ) - (c.a : ℝ))) / ((c.volumeLo : ℝ) / (SCALE : ℝ))) *
              ((N : ℝ) / 2 * sieveVolume N Z) := by ring
    have hfin1 := add_le_add_right hhalf_le (∑ p ∈ S0.filter (fun p => p ≤ Nat.floor Zc), primeShiftWeight .linear N p)
    have hfin2 := mul_le_mul_of_nonneg_right hswEnd_le hXV_pos.le
    linarith only [hfin1, hsum_le_Zc, hZc_le, hfin2]

  let winHit : CoarseWindowU → ℕ → ℝ := fun w n =>
    ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
      if q * r * s = n then coarseWinWS w s else 0
  have hhit_nn : ∀ w n, 0 ≤ winHit w n := fun w n =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl
  have hsingle_hit : ∀ (w : CoarseWindowU) (q r s n : ℕ),
      q ∈ coarseWinQ N w → r ∈ coarseWinR N w → s ∈ coarseWinS N w →
      q * r * s = n → coarseWinWS w s ≤ winHit w n := fun w q r s n hq hr hs hmul => by
    dsimp [winHit]
    have hs1 : coarseWinWS w s ≤ ∑ s' ∈ coarseWinS N w, if q * r * s' = n then coarseWinWS w s' else 0 := by
      have hle := Finset.single_le_sum (f := fun s' => if q * r * s' = n then coarseWinWS w s' else 0)
        (fun s' _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hs
      simpa [hmul] using hle
    have hr1 : (∑ s' ∈ coarseWinS N w, if q * r * s' = n then coarseWinWS w s' else 0) ≤
        ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q * r' * s' = n then coarseWinWS w s' else 0 :=
      Finset.single_le_sum (f := fun r' => ∑ s' ∈ coarseWinS N w, if q * r' * s' = n then coarseWinWS w s' else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hr
    have hq1 : (∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q * r' * s' = n then coarseWinWS w s' else 0) ≤
        ∑ q' ∈ coarseWinQ N w, ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q' * r' * s' = n then coarseWinWS w s' else 0 :=
      Finset.single_le_sum (f := fun q' => ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q' * r' * s' = n then coarseWinWS w s' else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hq
    exact hs1.trans (hr1.trans hq1)
  have htwo_hit_rs : ∀ (w : CoarseWindowU) (q r s n : ℕ), r ≠ s →
      q ∈ coarseWinQ N w → r ∈ coarseWinR N w → s ∈ coarseWinR N w →
      r ∈ coarseWinS N w → s ∈ coarseWinS N w →
      q * r * s = n → coarseWinWS w s + coarseWinWS w r ≤ winHit w n := fun w q r s n hne hq hrR hsR hrS hsS hmul => by
    dsimp [winHit]
    have hpair : coarseWinWS w s + coarseWinWS w r ≤
        ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q * r' * s' = n then coarseWinWS w s' else 0 := by
      have h1 : coarseWinWS w s ≤ ∑ s' ∈ coarseWinS N w, if q * r * s' = n then coarseWinWS w s' else 0 := by
        have := Finset.single_le_sum (f := fun s' => if q * r * s' = n then coarseWinWS w s' else 0)
          (fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hsS
        simpa [hmul] using this
      have h2 : coarseWinWS w r ≤ ∑ s' ∈ coarseWinS N w, if q * s * s' = n then coarseWinWS w s' else 0 := by
        have hmul' : q * s * r = n := by rw [← hmul]; ring
        have := Finset.single_le_sum (f := fun s' => if q * s * s' = n then coarseWinWS w s' else 0)
          (fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hrS
        simpa [hmul'] using this
      have hsub : ({r, s} : Finset ℕ) ⊆ coarseWinR N w := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun r' => ∑ s' ∈ coarseWinS N w, if q * r' * s' = n then coarseWinWS w s' else 0)
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl)
      rw [Finset.sum_pair hne] at hsum2
      linarith
    have hq1 : (∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q * r' * s' = n then coarseWinWS w s' else 0) ≤
        ∑ q' ∈ coarseWinQ N w, ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q' * r' * s' = n then coarseWinWS w s' else 0 :=
      Finset.single_le_sum (f := fun q' => ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q' * r' * s' = n then coarseWinWS w s' else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hq
    exact hpair.trans hq1
  have htwo_hit_qr : ∀ (w : CoarseWindowU) (q r s n : ℕ), q ≠ r →
      q ∈ coarseWinQ N w → r ∈ coarseWinQ N w →
      q ∈ coarseWinR N w → r ∈ coarseWinR N w → s ∈ coarseWinS N w →
      q * r * s = n → 2 * coarseWinWS w s ≤ winHit w n := fun w q r s n hne hqQ hrQ hqR hrR hsS hmul => by
    dsimp [winHit]
    have h1 : coarseWinWS w s ≤ ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q * r' * s' = n then coarseWinWS w s' else 0 := by
      have ha : coarseWinWS w s ≤ ∑ s' ∈ coarseWinS N w, if q * r * s' = n then coarseWinWS w s' else 0 := by
        have := Finset.single_le_sum (f := fun s' => if q * r * s' = n then coarseWinWS w s' else 0)
          (fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hsS
        simpa [hmul] using this
      exact ha.trans (Finset.single_le_sum (f := fun r' => ∑ s' ∈ coarseWinS N w, if q * r' * s' = n then coarseWinWS w s' else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hrR)
    have h2 : coarseWinWS w s ≤ ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if r * r' * s' = n then coarseWinWS w s' else 0 := by
      have hmul' : r * q * s = n := by rw [← hmul]; ring
      have ha : coarseWinWS w s ≤ ∑ s' ∈ coarseWinS N w, if r * q * s' = n then coarseWinWS w s' else 0 := by
        have := Finset.single_le_sum (f := fun s' => if r * q * s' = n then coarseWinWS w s' else 0)
          (fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hsS
        simpa [hmul'] using this
      exact ha.trans (Finset.single_le_sum (f := fun r' => ∑ s' ∈ coarseWinS N w, if r * r' * s' = n then coarseWinWS w s' else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hqR)
    have hsub : ({q, r} : Finset ℕ) ⊆ coarseWinQ N w := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun q' => ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q' * r' * s' = n then coarseWinWS w s' else 0)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl)
    rw [Finset.sum_pair hne] at hsum2
    linarith
  have hsix_hit : ∀ (w : CoarseWindowU) (q r s n : ℕ), q < r → r < s →
      q ∈ coarseWinQ N w → r ∈ coarseWinQ N w → s ∈ coarseWinQ N w →
      q ∈ coarseWinR N w → r ∈ coarseWinR N w → s ∈ coarseWinR N w →
      q ∈ coarseWinS N w → r ∈ coarseWinS N w → s ∈ coarseWinS N w →
      coarseWinWS w q = 1 → coarseWinWS w r = 1 → coarseWinWS w s = 1 →
      q * r * s = n → (6 : ℝ) ≤ winHit w n := fun w q r s n hqr hrs hqQ hrQ hsQ hqR hrR hsR hqS hrS hsS h1q h1r h1s hmul => by
    dsimp [winHit]
    have hsubQ : ({q, r, s} : Finset ℕ) ⊆ coarseWinQ N w := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hsum3 := Finset.sum_le_sum_of_subset_of_nonneg hsubQ
      (f := fun q' => ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if q' * r' * s' = n then coarseWinWS w s' else 0)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl)
    have hpair_ge : ∀ a b c : ℕ, b ≠ c → b ∈ coarseWinR N w → c ∈ coarseWinR N w →
        b ∈ coarseWinS N w → c ∈ coarseWinS N w → coarseWinWS w b = 1 → coarseWinWS w c = 1 →
        a * b * c = n → (2 : ℝ) ≤ ∑ r' ∈ coarseWinR N w, ∑ s' ∈ coarseWinS N w, if a * r' * s' = n then coarseWinWS w s' else 0 := by
      intro a b c hbc hbR hcR hbS hcS h1b h1c habc
      have h1 : (1 : ℝ) ≤ ∑ s' ∈ coarseWinS N w, if a * b * s' = n then coarseWinWS w s' else 0 := by
        have := Finset.single_le_sum (f := fun s' => if a * b * s' = n then coarseWinWS w s' else 0)
          (fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hcS
        simpa [habc, h1c] using this
      have h2 : (1 : ℝ) ≤ ∑ s' ∈ coarseWinS N w, if a * c * s' = n then coarseWinWS w s' else 0 := by
        have habc' : a * c * b = n := by rw [← habc]; ring
        have := Finset.single_le_sum (f := fun s' => if a * c * s' = n then coarseWinWS w s' else 0)
          (fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl) hbS
        simpa [habc', h1b] using this
      have hsubR : ({b, c} : Finset ℕ) ⊆ coarseWinR N w := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsumR := Finset.sum_le_sum_of_subset_of_nonneg hsubR
        (f := fun r' => ∑ s' ∈ coarseWinS N w, if a * r' * s' = n then coarseWinWS w s' else 0)
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact trapezoidWindow_nonneg _ _ _ _ _; exact le_rfl)
      rw [Finset.sum_pair hbc] at hsumR; linarith
    have hq_ge : (2 : ℝ) ≤ _ := hpair_ge q r s hrs.ne hrR hsR hrS hsS h1r h1s hmul
    have hr_ge : (2 : ℝ) ≤ _ := hpair_ge r q s (lt_trans hqr hrs).ne hqR hsR hqS hsS h1q h1s (by rw [← hmul]; ring)
    have hs_ge : (2 : ℝ) ≤ _ := hpair_ge s q r hqr.ne hqR hrR hqS hrS h1q h1r (by rw [← hmul]; ring)
    have hnot_q : q ∉ ({r, s} : Finset ℕ) := by simp [hqr.ne, (lt_trans hqr hrs).ne]
    rw [Finset.sum_insert hnot_q, Finset.sum_pair hrs.ne] at hsum3
    linarith
  have hlist_mem_le : ∀ (w : CoarseWindowU) (n : ℕ), w ∈ wins →
      (1 / (w.facDen : ℝ)) * winHit w n ≤ (wins.map fun w' => (1 / (w'.facDen : ℝ)) * winHit w' n).sum := by
    intro w n hw
    have hgen : ∀ (ws : List CoarseWindowU), w ∈ ws →
        (1 / (w.facDen : ℝ)) * winHit w n ≤ (ws.map fun w' => (1 / (w'.facDen : ℝ)) * winHit w' n).sum := by
      intro ws; induction ws with
      | nil => intro h; simp at h
      | cons a tl ih =>
        intro hmem
        simp only [List.map_cons, List.sum_cons]
        have htl_nn : 0 ≤ (tl.map fun w' => (1 / (w'.facDen : ℝ)) * winHit w' n).sum :=
          List.sum_nonneg fun x hx => by
            rcases List.mem_map.mp hx with ⟨w', _, rfl⟩
            exact mul_nonneg (by positivity) (hhit_nn w' n)
        have ha_nn : 0 ≤ (1 / (a.facDen : ℝ)) * winHit a n := mul_nonneg (by positivity) (hhit_nn a n)
        rcases List.mem_cons.mp hmem with rfl | htl
        · linarith
        · linarith [ih htl]
    exact hgen wins hw

  have hmem_Ioc_exp : ∀ (aU bU p : ℕ), p.Prime → ¬ p ∣ N →
      (aU : ℝ) / 100000 < Real.log (p : ℝ) → Real.log (p : ℝ) ≤ (bU : ℝ) / 100000 →
      p ∈ (Finset.Ioc (Nat.floor (Real.exp ((aU : ℝ) / 100000)))
                      (Nat.floor (Real.exp ((bU : ℝ) / 100000)))).filter (fun q => q.Prime ∧ ¬ q ∣ N) := by
    intro aU bU p hpr hnd hlo_p hhi_p
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr, hnd⟩
    · exact Nat.floor_lt (Real.exp_pos _).le |>.mpr ((Real.lt_log_iff_exp_lt hp_pos).mp hlo_p)
    · exact Nat.le_floor ((Real.log_le_iff_le_exp hp_pos).mp hhi_p)
  have hmem_S_and_one : ∀ (w : CoarseWindowU) (s : ℕ), s.Prime → ¬ s ∣ N →
      (w.sLoU : ℝ) / 100000 ≤ Real.log (s : ℝ) → Real.log (s : ℝ) ≤ (w.sHiU : ℝ) / 100000 →
      s ∈ coarseWinS N w ∧ coarseWinWS w s = 1 := by
    intro w s hpr hnd hlo_s hhi_s
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hpr.pos
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr, hnd⟩, ?_⟩
    · exact Nat.floor_lt (Real.exp_pos _).le |>.mpr ((Real.lt_log_iff_exp_lt hs_pos).mp (by linarith))
    · exact Nat.le_floor ((Real.log_le_iff_le_exp hs_pos).mp (by linarith))
    · exact trapezoidWindow_eq_one_of_mem_Icc (by norm_num) hlo_s hhi_s

  have hndvd_N : ∀ (p q : ℕ), p < N → p.Prime → ¬ p ∣ N → q.Prime → q ∣ N - p → ¬ q ∣ N := by
    intro p q hpN hp_pr hp_nd hq_pr hq_sub hqN
    have hqp : q ∣ p := by
      have h1 : N - (N - p) = p := Nat.sub_sub_self hpN.le
      rw [← h1]; exact Nat.dvd_sub hqN hq_sub
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).mp hqp
    exact hp_nd (heq ▸ hqN)

  have hcover_one : ∀ p ∈ S1, (1 / 2 : ℝ) ≤ (wins.map fun w => (1 / (w.facDen : ℝ)) * winHit w (N - p)).sum := by
    intro p hp
    have hpS := Finset.mem_filter.mp hp
    have hpR := Finset.mem_filter.mp hpS.1
    have hpN : p < N := Finset.mem_range.mp hpR.1
    have hp_pr : p.Prime := hpR.2.1
    have hp_nd : ¬ p ∣ N := hpR.2.2.1
    obtain ⟨q, r, s, hq_pr, hr_pr, hs_pr, hZq, hqY, hYr, hrs, hmul⟩ := hpS.2
    have hq_nd : ¬ q ∣ N := hndvd_N p q hpN hp_pr hp_nd hq_pr (by rw [hmul]; exact dvd_mul_of_dvd_left (dvd_mul_right q r) s)
    have hr_nd : ¬ r ∣ N := hndvd_N p r hpN hp_pr hp_nd hr_pr (by rw [hmul]; exact dvd_mul_of_dvd_left (dvd_mul_left r q) s)
    have hs_nd : ¬ s ∣ N := hndvd_N p s hpN hp_pr hp_nd hs_pr (by rw [hmul]; exact dvd_mul_left s (q * r))
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pr.pos
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pr.pos
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pr.pos
    have hprod_lt : (q : ℝ) * (r : ℝ) * (s : ℝ) < (N : ℝ) := by
      have hp_pos : 0 < p := hp_pr.pos
      have : q * r * s < N := by rw [← hmul]; omega
      exact_mod_cast this
    have hsum_log : Real.log (q : ℝ) + Real.log (r : ℝ) + Real.log (s : ℝ) < (c.b : ℝ) := by
      have h1 := Real.log_lt_log (by positivity) hprod_lt
      rw [Real.log_mul (by positivity) hs_pos.ne', Real.log_mul hq_pos.ne' hr_pos.ne'] at h1
      linarith
    set zU := 100000 * c.zBin * c.step
    set yU := 100000 * c.yBin * c.step
    set bU := 100000 * c.b + 100
    set lastQU := if Nat.ble yU (bU - 2 * yU) then yU else bU - 2 * yU
    set span100 := (lastQU - zU) / 100
    set brk1 := zU + 54 * span100
    set brk2 := zU + 80 * span100
    have hzU_eq : (zU : ℝ) / 100000 = ((c.zBin * c.step : ℕ) : ℝ) := by dsimp [zU]; push_cast; ring
    have hyU_eq : (yU : ℝ) / 100000 = ((c.yBin * c.step : ℕ) : ℝ) := by dsimp [yU]; push_cast; ring
    have hlogq_gt : (zU : ℝ) / 100000 < Real.log (q : ℝ) := by
      rw [hzU_eq]; exact (Real.lt_log_iff_exp_lt hq_pos).mpr hZq
    have hlogq_le_y : Real.log (q : ℝ) ≤ (yU : ℝ) / 100000 := by
      rw [hyU_eq]; exact (Real.log_le_iff_le_exp hq_pos).mpr hqY
    have hlogr_gt : (yU : ℝ) / 100000 < Real.log (r : ℝ) := by
      rw [hyU_eq]; exact (Real.lt_log_iff_exp_lt hr_pos).mpr hYr
    have hlogs_gt : Real.log (r : ℝ) < Real.log (s : ℝ) := Real.log_lt_log hr_pos (by exact_mod_cast hrs)
    have hlogq_lt_b2y : Real.log (q : ℝ) < ((bU - 2 * yU : ℕ) : ℝ) / 100000 := by
      have h2y_lt_bU : 2 * yU < bU := by
        have h1 : 2 * ((yU : ℝ) / 100000) < (c.b : ℝ) := by linarith
        have h2 : (2 * yU : ℝ) < 100000 * (c.b : ℝ) := by linarith
        have h3 : 2 * yU < 100000 * c.b := by exact_mod_cast h2
        omega
      rw [Nat.cast_sub h2y_lt_bU.le]; dsimp [bU]; push_cast; linarith
    have hlogq_le_last : Real.log (q : ℝ) ≤ (lastQU : ℝ) / 100000 := by
      dsimp [lastQU]; split_ifs
      · exact hlogq_le_y
      · exact hlogq_lt_b2y.le

    have hex_pair : ∃ lU rU : ℕ, (lU, rU) ∈ [(zU, brk1), (brk1, brk2), (brk2, lastQU)] ∧
        (lU : ℝ) / 100000 < Real.log (q : ℝ) ∧ Real.log (q : ℝ) ≤ (rU : ℝ) / 100000 := by
      by_cases h1 : Real.log (q : ℝ) ≤ (brk1 : ℝ) / 100000
      · exact ⟨zU, brk1, by simp, hlogq_gt, h1⟩
      · by_cases h2 : Real.log (q : ℝ) ≤ (brk2 : ℝ) / 100000
        · exact ⟨brk1, brk2, by simp, lt_of_not_ge h1, h2⟩
        · exact ⟨brk2, lastQU, by simp, lt_of_not_ge h2, hlogq_le_last⟩
    obtain ⟨lU, rU, hpair_mem, hlU_q, hrU_q⟩ := hex_pair
    set smallU := (bU - lU) / 2
    set largeU := bU - lU - yU
    have hlU_lt_bU : lU + yU < bU := by
      have h1 : (lU : ℝ) / 100000 + (yU : ℝ) / 100000 < (c.b : ℝ) := by linarith
      have h2 : ((lU + yU : ℕ) : ℝ) < 100000 * (c.b : ℝ) := by push_cast; linarith
      have h3 : lU + yU < 100000 * c.b := by exact_mod_cast h2
      omega
    have hsum_rs_lt : Real.log (r : ℝ) + Real.log (s : ℝ) < 2 * ((smallU : ℝ) / 100000) := by
      have h2sm : bU - lU - 1 ≤ 2 * smallU := by dsimp [smallU]; omega
      have h2smR : (bU : ℝ) - (lU : ℝ) - 1 ≤ 2 * (smallU : ℝ) := by
        have h1 : bU - lU ≤ 2 * smallU + 1 := by omega
        have h2 : ((bU - lU : ℕ) : ℝ) ≤ (2 * smallU + 1 : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub (by omega : lU ≤ bU)] at h2; linarith
      dsimp [bU] at h2smR; push_cast at h2smR; linarith
    have hlogr_le_sm : Real.log (r : ℝ) ≤ (smallU : ℝ) / 100000 := by linarith
    have hlogs_le_lg : Real.log (s : ℝ) ≤ (largeU : ℝ) / 100000 := by
      have hlg : (largeU : ℝ) = (bU : ℝ) - (lU : ℝ) - (yU : ℝ) := by
        dsimp [largeU]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      dsimp [bU] at hlg; push_cast at hlg; linarith
    have hwin_in : ∀ w', (w' = ⟨4, lU, rU, yU, smallU, yU, smallU⟩ ∨ w' = ⟨2, lU, rU, yU, smallU, smallU, largeU⟩) → w' ∈ wins := by
      intro w' hor
      dsimp only [wins, buildCoarseFamilyWindows]
      by_cases h3y : Nat.ble (3 * (100000 * c.yBin * c.step) + 1) (100000 * c.b + 100) = true
      · simp only [h3y, ↓reduceIte]
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(lU, rU), hpair_mem, ?_⟩)
        simpa [smallU, largeU, zU, yU, bU, lastQU, span100, brk1, brk2] using hor
      · simp only [h3y, Bool.false_eq_true, ↓reduceIte]
        refine List.mem_flatMap.mpr ⟨(lU, rU), hpair_mem, ?_⟩
        simpa [smallU, largeU, zU, yU, bU, lastQU, span100, brk1, brk2] using hor
    by_cases hs_sm : Real.log (s : ℝ) ≤ (smallU : ℝ) / 100000
    · set w4 : CoarseWindowU := ⟨4, lU, rU, yU, smallU, yU, smallU⟩
      have hw4_mem : w4 ∈ wins := hwin_in w4 (Or.inl rfl)
      have hqW : q ∈ coarseWinQ N w4 := hmem_Ioc_exp lU rU q hq_pr hq_nd hlU_q hrU_q
      have hrW : r ∈ coarseWinR N w4 := hmem_Ioc_exp yU smallU r hr_pr hr_nd hlogr_gt hlogr_le_sm
      have hsW : s ∈ coarseWinR N w4 := hmem_Ioc_exp yU smallU s hs_pr hs_nd (lt_trans hlogr_gt hlogs_gt) hs_sm
      have hrS := hmem_S_and_one w4 r hr_pr hr_nd hlogr_gt.le hlogr_le_sm
      have hsS := hmem_S_and_one w4 s hs_pr hs_nd (lt_trans hlogr_gt hlogs_gt).le hs_sm
      have h2 := htwo_hit_rs w4 q r s (N - p) hrs.ne hqW hrW hsW hrS.1 hsS.1 hmul.symm
      rw [hsS.2, hrS.2] at h2
      have h1 := hlist_mem_le w4 (N - p) hw4_mem
      have hfac4 : (w4.facDen : ℝ) = 4 := by dsimp [w4]
      rw [hfac4] at h1; linarith
    · set w2 : CoarseWindowU := ⟨2, lU, rU, yU, smallU, smallU, largeU⟩
      have hw2_mem : w2 ∈ wins := hwin_in w2 (Or.inr rfl)
      have hqW : q ∈ coarseWinQ N w2 := hmem_Ioc_exp lU rU q hq_pr hq_nd hlU_q hrU_q
      have hrW : r ∈ coarseWinR N w2 := hmem_Ioc_exp yU smallU r hr_pr hr_nd hlogr_gt hlogr_le_sm
      have hsS := hmem_S_and_one w2 s hs_pr hs_nd (le_of_not_ge hs_sm) hlogs_le_lg
      have h1_hit := hsingle_hit w2 q r s (N - p) hqW hrW hsS.1 hmul.symm
      rw [hsS.2] at h1_hit
      have h1 := hlist_mem_le w2 (N - p) hw2_mem
      have hfac2 : (w2.facDen : ℝ) = 2 := by dsimp [w2]
      rw [hfac2] at h1; linarith

  have hcover_zero : ∀ p ∈ S0, (1 : ℝ) ≤ (wins.map fun w => (1 / (w.facDen : ℝ)) * winHit w (N - p)).sum := by
    intro p hp
    have hpS := Finset.mem_filter.mp hp
    have hpR := Finset.mem_filter.mp hpS.1
    have hpN : p < N := Finset.mem_range.mp hpR.1
    have hp_pr : p.Prime := hpR.2.1
    have hp_nd : ¬ p ∣ N := hpR.2.2.1
    obtain ⟨q, r, s, hq_pr, hr_pr, hs_pr, hYq, hqr, hrs, hmul⟩ := hpS.2
    have hq_nd : ¬ q ∣ N := hndvd_N p q hpN hp_pr hp_nd hq_pr (by rw [hmul]; exact dvd_mul_of_dvd_left (dvd_mul_right q r) s)
    have hr_nd : ¬ r ∣ N := hndvd_N p r hpN hp_pr hp_nd hr_pr (by rw [hmul]; exact dvd_mul_of_dvd_left (dvd_mul_left r q) s)
    have hs_nd : ¬ s ∣ N := hndvd_N p s hpN hp_pr hp_nd hs_pr (by rw [hmul]; exact dvd_mul_left s (q * r))
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pr.pos
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pr.pos
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pr.pos
    have hprod_lt : (q : ℝ) * (r : ℝ) * (s : ℝ) < (N : ℝ) := by
      have hp_pos : 0 < p := hp_pr.pos
      have : q * r * s < N := by rw [← hmul]; omega
      exact_mod_cast this
    have hsum_log : Real.log (q : ℝ) + Real.log (r : ℝ) + Real.log (s : ℝ) < (c.b : ℝ) := by
      have h1 := Real.log_lt_log (by positivity) hprod_lt
      rw [Real.log_mul (by positivity) hs_pos.ne', Real.log_mul hq_pos.ne' hr_pos.ne'] at h1
      linarith
    set yU := 100000 * c.yBin * c.step
    set bU := 100000 * c.b + 100
    have hyU_eq : (yU : ℝ) / 100000 = ((c.yBin * c.step : ℕ) : ℝ) := by dsimp [yU]; push_cast; ring
    have hlogq_gt : (yU : ℝ) / 100000 < Real.log (q : ℝ) := by rw [hyU_eq]; exact (Real.lt_log_iff_exp_lt hq_pos).mpr hYq
    have hlogr_gt : Real.log (q : ℝ) < Real.log (r : ℝ) := Real.log_lt_log hq_pos (by exact_mod_cast hqr)
    have hlogs_gt : Real.log (r : ℝ) < Real.log (s : ℝ) := Real.log_lt_log hr_pos (by exact_mod_cast hrs)
    have h3y_lt_bU : 3 * yU + 1 ≤ bU := by
      have h1 : 3 * ((yU : ℝ) / 100000) < (c.b : ℝ) := by linarith
      have h2 : (3 * yU : ℝ) < 100000 * (c.b : ℝ) := by linarith
      have h3 : 3 * yU < 100000 * c.b := by exact_mod_cast h2
      omega
    set short0U := (bU - yU) / 2
    set long0U := bU - 2 * yU
    have hsum_rs_lt : Real.log (r : ℝ) + Real.log (s : ℝ) < 2 * ((short0U : ℝ) / 100000) := by
      have h1 : bU - yU ≤ 2 * short0U + 1 := by dsimp [short0U]; omega
      have h2 : ((bU - yU : ℕ) : ℝ) ≤ (2 * short0U + 1 : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega : yU ≤ bU)] at h2
      dsimp [bU] at h2; push_cast at h2; linarith
    have hlogr_le_sh : Real.log (r : ℝ) ≤ (short0U : ℝ) / 100000 := by linarith
    have hlogq_le_sh : Real.log (q : ℝ) ≤ (short0U : ℝ) / 100000 := by linarith
    have hlogs_le_lg : Real.log (s : ℝ) ≤ (long0U : ℝ) / 100000 := by
      have hlg : (long0U : ℝ) = (bU : ℝ) - 2 * (yU : ℝ) := by
        dsimp [long0U]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      dsimp [bU] at hlg; push_cast at hlg; linarith
    have hwin0_in : ∀ w', (w' = ⟨6, yU, short0U, yU, short0U, yU, short0U⟩ ∨ w' = ⟨2, yU, short0U, yU, short0U, short0U, long0U⟩) → w' ∈ wins := by
      intro w' hor
      dsimp only [wins, buildCoarseFamilyWindows]
      have hble : Nat.ble (3 * (100000 * c.yBin * c.step) + 1) (100000 * c.b + 100) = true := Nat.ble_eq.mpr h3y_lt_bU
      simp only [hble, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inr hor
    by_cases hs_sh : Real.log (s : ℝ) ≤ (short0U : ℝ) / 100000
    · set w6 : CoarseWindowU := ⟨6, yU, short0U, yU, short0U, yU, short0U⟩
      have hw6_mem : w6 ∈ wins := hwin0_in w6 (Or.inl rfl)
      have hqQ : q ∈ coarseWinQ N w6 := hmem_Ioc_exp yU short0U q hq_pr hq_nd hlogq_gt hlogq_le_sh
      have hrQ : r ∈ coarseWinQ N w6 := hmem_Ioc_exp yU short0U r hr_pr hr_nd (lt_trans hlogq_gt hlogr_gt) hlogr_le_sh
      have hsQ : s ∈ coarseWinQ N w6 := hmem_Ioc_exp yU short0U s hs_pr hs_nd (lt_trans hlogq_gt (lt_trans hlogr_gt hlogs_gt)) hs_sh
      have hqS := hmem_S_and_one w6 q hq_pr hq_nd hlogq_gt.le hlogq_le_sh
      have hrS := hmem_S_and_one w6 r hr_pr hr_nd (lt_trans hlogq_gt hlogr_gt).le hlogr_le_sh
      have hsS := hmem_S_and_one w6 s hs_pr hs_nd (lt_trans hlogq_gt (lt_trans hlogr_gt hlogs_gt)).le hs_sh
      have h6 := hsix_hit w6 q r s (N - p) hqr hrs hqQ hrQ hsQ hqQ hrQ hsQ hqS.1 hrS.1 hsS.1 hqS.2 hrS.2 hsS.2 hmul.symm
      have h1 := hlist_mem_le w6 (N - p) hw6_mem
      have hfac6 : (w6.facDen : ℝ) = 6 := by dsimp [w6]
      rw [hfac6] at h1; linarith
    · set w2 : CoarseWindowU := ⟨2, yU, short0U, yU, short0U, short0U, long0U⟩
      have hw2_mem : w2 ∈ wins := hwin0_in w2 (Or.inr rfl)
      have hqQ : q ∈ coarseWinQ N w2 := hmem_Ioc_exp yU short0U q hq_pr hq_nd hlogq_gt hlogq_le_sh
      have hrQ : r ∈ coarseWinQ N w2 := hmem_Ioc_exp yU short0U r hr_pr hr_nd (lt_trans hlogq_gt hlogr_gt) hlogr_le_sh
      have hsS := hmem_S_and_one w2 s hs_pr hs_nd (le_of_not_ge hs_sh) hlogs_le_lg
      have h2 := htwo_hit_qr w2 q r s (N - p) hqr.ne hqQ hrQ hqQ hrQ hsS.1 hmul.symm
      rw [hsS.2] at h2
      have h1 := hlist_mem_le w2 (N - p) hw2_mem
      have hfac2 : (w2.facDen : ℝ) = 2 := by dsimp [w2]
      rw [hfac2] at h1; linarith

  set S_gt := S1.filter (fun p => ¬ p ≤ Nat.floor Zc) ∪ S0.filter (fun p => ¬ p ≤ Nat.floor Zc)
  have hdisj_gt : Disjoint (S1.filter (fun p => ¬ p ≤ Nat.floor Zc)) (S0.filter (fun p => ¬ p ≤ Nat.floor Zc)) := by
    rw [Finset.disjoint_left]; intro p h1 h0
    exact hdisj_med (N - p) (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).2
  have hgt_pt : ∀ p ∈ S_gt,
      primeShiftWeight .linear N p ≤
        Real.log (N : ℝ) * (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
          S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ))) := fun p hp => by
    have hpI : p < N ∧ p.Prime ∧ Zc < (p : ℝ) := by
      simp only [S_gt, Finset.mem_union, Finset.mem_filter, S1, S0, sievedPrimesReal, Finset.mem_range] at hp
      rcases hp with ⟨⟨⟨h1, h2, _, _⟩, _⟩, hgt⟩ | ⟨⟨⟨h1, h2, _, _⟩, _⟩, hgt⟩ <;>
        exact ⟨h1, h2, (Nat.lt_floor_add_one Zc).trans_le (by exact_mod_cast (by omega : Nat.floor Zc + 1 ≤ p))⟩
    have hS1 : (1 : ℝ) ≤ S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ))) := by
      have habs : Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)) = p := by omega
      rw [habs]
      have hnd : ∀ ℓ ∈ allOddSievePrimes N Zc, ¬ ℓ ∣ p := fun ℓ hℓ hdvd => by
        simp only [allOddSievePrimes, Finset.mem_filter, Finset.mem_Ioc] at hℓ
        have heq := (Nat.prime_dvd_prime_iff_eq hℓ.2.1 hpI.2.1).mp hdvd
        have hle : (p : ℝ) ≤ Zc := heq ▸ ((Nat.cast_le.mpr hℓ.1.2).trans (Nat.floor_le (Real.exp_pos _).le))
        linarith [hpI.2.2]
      have h := hS_ev p
      have h1 : (if ∀ ℓ ∈ allOddSievePrimes N Zc, ¬ ℓ ∣ p then (1 : ℝ) else 0) = 1 := by
        split_ifs; rfl
      rwa [h1] at h
    have hsub_pos : (0 : ℝ) < ((N - p : ℕ) : ℝ) / (N : ℝ) := by
      have : 0 < N - p := by omega
      exact div_pos (Nat.cast_pos.mpr this) hNR
    have hsub_le1 : ((N - p : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hNR).mpr (Nat.cast_le.mpr (Nat.sub_le N p))
    have hkern_eq : (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re = 1 - (p : ℝ) / (N : ℝ) := by
      unfold logSmoothLinearKernelC
      simp only [hsub_pos, hsub_le1, ↓reduceIte, Complex.ofReal_re]
      rw [Nat.cast_sub hpI.1.le, sub_div, div_self hNR.ne']
    unfold primeShiftWeight modeWeight; dsimp only
    rw [hkern_eq]
    have hlog_le : Real.log (p : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (Nat.cast_pos.mpr hpI.2.1.pos) (Nat.cast_le.mpr hpI.1.le)
    have h1m_nn : 0 ≤ 1 - (p : ℝ) / (N : ℝ) := sub_nonneg.mpr ((div_le_one hNR).mpr (Nat.cast_le.mpr hpI.1.le))
    calc Real.log (p : ℝ) * (1 - (p : ℝ) / (N : ℝ))
        ≤ Real.log (N : ℝ) * (1 - (p : ℝ) / (N : ℝ)) := mul_le_mul_of_nonneg_right hlog_le h1m_nn
      _ = Real.log (N : ℝ) * (1 - (p : ℝ) / (N : ℝ)) * 1 := (mul_one _).symm
      _ ≤ Real.log (N : ℝ) * (1 - (p : ℝ) / (N : ℝ)) * S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ))) :=
          mul_le_mul_of_nonneg_left hS1 (by positivity)
  have hgt_bd :
      (1 / 2 : ℝ) * (∑ p ∈ S1.filter (fun p => ¬ p ≤ Nat.floor Zc), primeShiftWeight .linear N p) +
      (∑ p ∈ S0.filter (fun p => ¬ p ≤ Nat.floor Zc), primeShiftWeight .linear N p) ≤
      Real.log (N : ℝ) * coarseWindowTotalWeight N wins S_sw := by
    have hstep1 :
        (1 / 2 : ℝ) * (∑ p ∈ S1.filter (fun p => ¬ p ≤ Nat.floor Zc), primeShiftWeight .linear N p) +
        (∑ p ∈ S0.filter (fun p => ¬ p ≤ Nat.floor Zc), primeShiftWeight .linear N p) ≤
        Real.log (N : ℝ) * ∑ p ∈ S_gt,
          (wins.map fun w => (1 / (w.facDen : ℝ)) * winHit w (N - p)).sum *
            (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
            S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ))) := by
      rw [Finset.sum_union hdisj_gt, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_sum fun p hp => ?_)
      · have h1 := hcover_one p (Finset.mem_filter.mp hp).1
        have h2 := hgt_pt p (Finset.mem_union_left _ hp)
        have h3 : (1 / 2 : ℝ) * primeShiftWeight .linear N p ≤
            (1 / 2 : ℝ) * (Real.log (N : ℝ) * (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
              S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
        have h4 : (1 / 2 : ℝ) * ((logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
              S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) ≤
            (wins.map fun w => (1 / (w.facDen : ℝ)) * winHit w (N - p)).sum *
              ((logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
              S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (hkern_nn _) (hS_nn _))
        have h5 := mul_le_mul_of_nonneg_left h4 hlogN_pos.le
        linarith
      · have h1 := hcover_zero p (Finset.mem_filter.mp hp).1
        have h2 := hgt_pt p (Finset.mem_union_right _ hp)
        have h4 : (1 : ℝ) * ((logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
              S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) ≤
            (wins.map fun w => (1 / (w.facDen : ℝ)) * winHit w (N - p)).sum *
              ((logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
              S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (hkern_nn _) (hS_nn _))
        have h5 := mul_le_mul_of_nonneg_left h4 hlogN_pos.le
        linarith

    have hstep2 :
        (∑ p ∈ S_gt,
          (wins.map fun w => (1 / (w.facDen : ℝ)) * winHit w (N - p)).sum *
            (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
            S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) ≤
        coarseWindowTotalWeight N wins S_sw := by
      have hswap_list : ∀ ws : List CoarseWindowU,
          (∑ p ∈ S_gt,
            (ws.map fun w => (1 / (w.facDen : ℝ)) * winHit w (N - p)).sum *
              (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
              S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) =
          (ws.map fun w =>
            (1 / (w.facDen : ℝ)) *
              ∑ p ∈ S_gt, winHit w (N - p) *
                (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
                S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))).sum := by
        intro ws; induction ws with
        | nil => simp
        | cons w tl ih =>
          simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
          congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [hswap_list wins]
      unfold coarseWindowTotalWeight
      have hlist_le : ∀ (ws : List CoarseWindowU) (f g : CoarseWindowU → ℝ),
          (∀ w ∈ ws, f w ≤ g w) → (ws.map f).sum ≤ (ws.map g).sum := by
        intro ws f g hfg; induction ws with
        | nil => simp
        | cons w tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hfg w (List.mem_cons_self ..)) (ih fun w' hw' => hfg w' (List.mem_cons_of_mem w hw'))
      refine hlist_le wins _ _ fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)

      have hinner_swap :
          (∑ p ∈ S_gt, winHit w (N - p) *
            (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
            S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) =
          ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
            ∑ p ∈ S_gt,
              (if q * r * s = N - p then coarseWinWS w s else 0) *
                (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
                S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ))) := by
        dsimp [winHit]
        simp_rw [Finset.sum_mul]
        calc _ = ∑ q ∈ coarseWinQ N w, ∑ p ∈ S_gt, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
                    (if q * r * s = N - p then coarseWinWS w s else 0) *
                      (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
                      S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ))) := Finset.sum_comm
          _ = ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ p ∈ S_gt, ∑ s ∈ coarseWinS N w, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hinner_swap]
      refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
      have hterm_nn : 0 ≤ coarseWinWS w s *
          (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re *
          S_sw.eval (Int.natAbs ((N : ℤ) - ((q * r * s : ℕ) : ℤ))) :=
        mul_nonneg (mul_nonneg (trapezoidWindow_nonneg _ _ _ _ _) (hkern_nn _)) (hS_nn _)
      have hfilt_eq :
          (∑ p ∈ S_gt, (if q * r * s = N - p then coarseWinWS w s else 0) *
              (logSmoothLinearKernelC Δ (((N - p : ℕ) : ℝ) / (N : ℝ))).re *
              S_sw.eval (Int.natAbs ((N : ℤ) - ((N - p : ℕ) : ℤ)))) =
          ∑ _p ∈ S_gt.filter (fun p => q * r * s = N - p),
            coarseWinWS w s * (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re *
              S_sw.eval (Int.natAbs ((N : ℤ) - ((q * r * s : ℕ) : ℤ))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h : q * r * s = N - p
        · simp [h]
        · simp [h]
      rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul]
      have hcard_le1 : (S_gt.filter (fun p => q * r * s = N - p)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun p1 h1 p2 h2 => ?_
        have hp1N : p1 < N := by
          have hp := (Finset.mem_filter.mp h1).1
          simp only [S_gt, Finset.mem_union, Finset.mem_filter, S1, S0, sievedPrimesReal, Finset.mem_range] at hp
          rcases hp with ⟨⟨⟨h, _⟩, _⟩, _⟩ | ⟨⟨⟨h, _⟩, _⟩, _⟩ <;> exact h
        have hp2N : p2 < N := by
          have hp := (Finset.mem_filter.mp h2).1
          simp only [S_gt, Finset.mem_union, Finset.mem_filter, S1, S0, sievedPrimesReal, Finset.mem_range] at hp
          rcases hp with ⟨⟨⟨h, _⟩, _⟩, _⟩ | ⟨⟨⟨h, _⟩, _⟩, _⟩ <;> exact h
        have he1 := (Finset.mem_filter.mp h1).2
        have he2 := (Finset.mem_filter.mp h2).2
        omega
      have hcR : ((S_gt.filter (fun p => q * r * s = N - p)).card : ℝ) ≤ 1 := by exact_mod_cast hcard_le1
      calc ((S_gt.filter (fun p => q * r * s = N - p)).card : ℝ) * _
          ≤ 1 * _ := mul_le_mul_of_nonneg_right hcR hterm_nn
        _ = _ := one_mul _
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hlogN_pos.le)
  unfold switchedTripleSum
  change (1 / 2 : ℝ) * (∑ p ∈ S1, primeShiftWeight .linear N p) + (∑ p ∈ S0, primeShiftWeight .linear N p) ≤ _
  rw [hS1_split, hS0_split]
  linarith only [hsmall_bd, hgt_bd]

end BuchstabSwitchingK2.FiniteSlabs
