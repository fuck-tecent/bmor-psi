import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseSieveSoundness
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseSnapshotLookup.BuchstabSwitchingK2.FiniteSlabs.CoarseDpTypes
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseDpSoundness_P01

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.CoarseDpSoundness (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

theorem runGapBins_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    {sz : ℕ} {Vhead : ℝ} (hVhead_pos : 0 < Vhead)
    (hhead_nn : 0 ≤ g.head.survLo)
    (hhead_surv : (g.head.survLo : ℝ) / (SCALE : ℝ) ≤ Vhead)
    (N : ℕ) :
    ∀ (m : ℕ) (vol : ℤ) (g0 g1 : List ℤ),
      m ≤ g.maxBin → m * g.step ≤ 60000 →
      runGapBins primes g sz m 1 (initGapState g sz) = some (vol, g0, g1) →
      0 ≤ vol ∧
      (0 < vol →
        (vol : ℝ) / (SCALE : ℝ) ≤ Vhead * binSieveVol totientInv (gridBinsSpec g.step m N)) ∧
      (0 < vol →
        g0.length = sz ∧ g1.length = sz ∧
        (∀ k, 0 ≤ getListIntD g0 k) ∧ (∀ k, 0 ≤ getListIntD g1 k) ∧
        (∀ k < sz, binGapPlus totientInv (gridBinsSpec g.step m N) k ≤ (getListIntD g0 k : ℝ) / (SCALE : ℝ)) ∧
        (∀ k < sz, (∀ b ∈ gridBinsSpec g.step m N, b.2.1 ≤ k) →
          binGapMinus totientInv (gridBinsSpec g.step m N) k ≤ (getListIntD g1 k : ℝ) / (SCALE : ℝ))) := by
  have hS := SCALE_real_pos
  have hstep_ge2 : 2 ≤ g.step := by
    unfold checkSingleCoarseGrid at hg; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg; omega
  intro m
  induction m with
  | zero =>
    intro vol g0 g1 _ _ hrun
    simp only [runGapBins, initGapState, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl⟩
    refine ⟨hhead_nn, fun _ => by simpa [gridBinsSpec, binSieveVol] using hhead_surv, fun _ => ?_⟩
    refine ⟨List.length_replicate, List.length_replicate,
      fun k => by by_cases h : k < sz <;> [rw [getListIntD_replicate h]; rw [getListIntD_eq_zero_of_ge (by simp; omega)]],
      fun k => by by_cases h : k < sz <;> [rw [getListIntD_replicate h]; rw [getListIntD_eq_zero_of_ge (by simp; omega)]],
      fun k hk => by simp [gridBinsSpec, binGapPlus, binRosserDivisorSum, binSieveVol, totientInv_one, getListIntD_replicate hk],
      fun k hk _ => by simp [gridBinsSpec, binGapMinus, binRosserDivisorSum, binSieveVol, totientInv_one, getListIntD_replicate hk]⟩
  | succ k ih =>
    intro vol g0 g1 hk_le hk60 hrun
    have hsplit : ∀ (a : ℕ) (j0 : ℕ) (st st2 : ℤ × List ℤ × List ℤ),
        runGapBins primes g sz (a + 1) j0 st = some st2 →
        ∃ st1, runGapBins primes g sz a j0 st = some st1 ∧ stepGapBin primes g sz (j0 + a) st1 = some st2 := by
      intro a; induction a with
      | zero =>
        intro j0 st st2 h
        simp only [runGapBins, Nat.add_zero] at h ⊢
        cases hs : stepGapBin primes g sz j0 st with
        | none => simp [hs] at h
        | some s1 => simp only [hs, Option.some.injEq] at h; subst h; exact ⟨st, rfl, hs⟩
      | succ a' iha =>
        intro j0 st st2 h
        simp only [runGapBins] at h ⊢
        cases hs : stepGapBin primes g sz j0 st with
        | none => simp [hs] at h
        | some s1 =>
          simp only [hs] at h ⊢
          rcases iha (j0 + 1) s1 st2 h with ⟨st1, hr1, hst⟩
          exact ⟨st1, hr1, by simpa [Nat.add_assoc, Nat.add_comm 1] using hst⟩
    rcases hsplit k 1 (initGapState g sz) (vol, g0, g1) hrun with ⟨⟨vol0, p0, p1⟩, hrun0, hstep⟩
    rw [show 1 + k = k + 1 by omega] at hstep
    unfold stepGapBin at hstep
    cases hget : g.bins.get (k + 1) with
    | none => simp [hget] at hstep
    | some bx =>
      simp only [hget, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨hvol_eq, hg_eq⟩
      rw [addGapBinListFast_eq] at hg_eq
      have hbin := checkSingleCoarseGrid_bin_sound hGRH hprimes hg (by omega) hk_le hk60 hget
      have hbx_nn : 0 ≤ bx.survivalLo := hbin.2.2.1
      have hsurv_le_P : (bx.survivalLo : ℝ) / (SCALE : ℝ) ≤ ∏ p ∈ gridBinPrimes g.step (k + 1) N, (1 - totientInv p) := by
        have hsub : gridBinPrimes g.step (k + 1) N ⊆ binPrimes (if k + 1 == 1 then gridHeadCutoff g.step else k * g.step) ((k + 1) * g.step) :=
          Finset.filter_subset _ _
        have hfull_eq : ∏ p ∈ binPrimes (if k + 1 == 1 then gridHeadCutoff g.step else k * g.step) ((k + 1) * g.step),
            (1 - (1 : ℝ) / ((p : ℝ) - 1)) =
            ∏ p ∈ binPrimes (if k + 1 == 1 then gridHeadCutoff g.step else k * g.step) ((k + 1) * g.step),
            (1 - totientInv p) :=
          Finset.prod_congr rfl fun p hp => by
            have hpr : p.Prime := by simp only [binPrimes, Finset.mem_filter] at hp; exact hp.2.1
            rw [totientInv_prime hpr]
        have hmono := prod_one_sub_mono hsub (fun p hp => by
          simp only [binPrimes, Finset.mem_filter] at hp
          have hb := totientInv_prime_bounds hp.2.1 hp.2.2
          exact ⟨hb.1, hb.2.le⟩)
        exact (hbin.2.2.2.2.2.2.2.2.1.trans hfull_eq.le).trans hmono
      have hih := ih vol0 p0 p1 (by omega) (by nlinarith) hrun0
      have hv0_nn : 0 ≤ vol0 := hih.1
      have hvol_nn : 0 ≤ vol := by
        rw [← hvol_eq]; exact Int.ediv_nonneg (mul_nonneg hv0_nn hbx_nn) SCALE_nonneg
      have hvol_signs : 0 < vol → 0 < vol0 ∧ 0 < bx.survivalLo := by
        intro hvp
        have hmul_pos : 0 < vol0 * bx.survivalLo := by
          have := ediv_real_le (vol0 * bx.survivalLo) SCALE_pos
          have hvR : (0 : ℝ) < (vol : ℝ) := by exact_mod_cast hvp
          rw [← hvol_eq] at hvR
          have hmR : (0 : ℝ) < ((vol0 * bx.survivalLo : ℤ) : ℝ) / (SCALE : ℝ) := lt_of_lt_of_le hvR this
          have : (0 : ℝ) < ((vol0 * bx.survivalLo : ℤ) : ℝ) := (div_pos_iff_of_pos_right hS).mp hmR
          exact_mod_cast this
        exact ⟨by nlinarith, by nlinarith⟩
      refine ⟨hvol_nn, fun hvp => ?_, fun hvp => ?_⟩
      · obtain ⟨hv0_pos, hbx_pos⟩ := hvol_signs hvp
        have hvol_prev := hih.2.1 hv0_pos
        have hed := div_le_div_of_nonneg_right (ediv_real_le (vol0 * bx.survivalLo) SCALE_pos) hS.le
        have hrew : ((vol0 * bx.survivalLo : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) =
            ((vol0 : ℝ) / (SCALE : ℝ)) * ((bx.survivalLo : ℝ) / (SCALE : ℝ)) := by push_cast; ring
        have hvol_step : (vol : ℝ) / (SCALE : ℝ) ≤
            (Vhead * binSieveVol totientInv (gridBinsSpec g.step k N)) *
            (∏ p ∈ gridBinPrimes g.step (k + 1) N, (1 - totientInv p)) := by
          rw [← hvol_eq]
          refine hed.trans (hrew.le.trans ?_)
          exact mul_le_mul hvol_prev hsurv_le_P
            (div_nonneg (by exact_mod_cast hbx_pos.le) hS.le)
            (mul_nonneg hVhead_pos.le (binSieveVol_pos (fun b hb p hp => by
              have hv := gridBinsSpec_valid hstep_ge2 k N
              exact (totientInv_prime_bounds (validBinSpecs_prime_dp hv.1 b hb p hp) (hv.2.1 b hb p hp).1).2)).le)
        change (vol : ℝ) / (SCALE : ℝ) ≤ Vhead * ((∏ p ∈ gridBinPrimes g.step (k + 1) N, (1 - totientInv p)) * binSieveVol totientInv (gridBinsSpec g.step k N))
        linarith
      · obtain ⟨hv0_pos, hbx_pos⟩ := hvol_signs hvp
        obtain ⟨hp0l, hp1l, hp0n, hp1n, hp0g, hp1g⟩ := hih.2.2 hv0_pos
        have hgs := gridBinsSpec_valid hstep_ge2 (k + 1) N
        have hel := hbin.2.2.2.2.2.2.2.2.2.2
          (if Nat.ble (maxAcc0ForBin (k + 1) + 2) ((sz - 1) / (k + 1) + 1) then maxAcc0ForBin (k + 1) + 2 else (sz - 1) / (k + 1) + 1)
          (gridBinPrimes g.step (k + 1) N) (Finset.filter_subset _ _)
        have hP3_head : ∀ p ∈ gridBinPrimes g.step (k + 1) N, 3 ≤ p := fun p hp =>
          (hgs.2.1 (gridBinPrimes g.step (k + 1) N, k + 1, maxAcc0ForBin (k + 1)) (by simp [gridBinsSpec]) p hp).1
        have hrest3_tail : ∀ b ∈ gridBinsSpec g.step k N, ∀ p ∈ b.1, 3 ≤ p := fun b hb p hp =>
          (hgs.2.1 b (List.mem_cons_of_mem _ hb) p hp).1
        have hstep_gap := addGapBinList_sound (sz := sz) (cost := k + 1) (ma0 := maxAcc0ForBin (k + 1))
          (P := gridBinPrimes g.step (k + 1) N) (rest := gridBinsSpec g.step k N)
          (states := (p0, p1)) (survLo := bx.survivalLo)
          hgs.1 hP3_head hrest3_tail
          (maxAcc0ForBin_even_ge2 _).2 hbx_pos hsurv_le_P hp0l hp1l hp0n hp1n hp0g hp1g
          (fun i => by rw [getListIntD_drop]; exact hel.1 (1 + i))
          (fun r hr1 hrm => by
            rw [getListIntD_drop, show 1 + (r - 1) = r by omega]
            refine hel.2 r ?_
            split_ifs with hc
            · exact hrm.trans (min_le_left _ _)
            · exact hrm.trans (min_le_right _ _))
        dsimp only at hstep_gap
        rw [hg_eq] at hstep_gap
        exact hstep_gap

theorem runCntBins_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    {sz : ℕ} (N : ℕ) :
    ∀ (m : ℕ) (c0 c1 : List SciHi),
      m ≤ g.maxBin → m * g.step ≤ 60000 →
      runCntBins g sz m 1 (initCntState sz) = some (c0, c1) →
      c0.length = sz ∧ c1.length = sz ∧
      (∀ k < sz, SciHi.MemUpper (binRosserSupportCount false k (gridBinsSpec g.step m N) : ℝ) (getListSciD c0 k)) ∧
      (∀ k < sz, (∀ b ∈ gridBinsSpec g.step m N, b.2.1 ≤ k) →
        SciHi.MemUpper (binRosserSupportCount true k (gridBinsSpec g.step m N) : ℝ) (getListSciD c1 k)) := by
  have hstep_ge2 : 2 ≤ g.step := by
    unfold checkSingleCoarseGrid at hg; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg; omega
  intro m
  induction m with
  | zero =>
    intro c0 c1 _ _ hrun
    simp only [runCntBins, initCntState, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    have h1S : SciHi.MemUpper (1 : ℝ) ⟨SCALE, -10⟩ := sciHi_one_mem
    refine ⟨List.length_replicate, List.length_replicate,
      fun k hk => by simpa [gridBinsSpec, binRosserSupportCount, getListSciD_replicate hk] using h1S,
      fun k hk _ => by simpa [gridBinsSpec, binRosserSupportCount, getListSciD_replicate hk] using h1S⟩
  | succ k ih =>
    intro c0 c1 hk_le hk60 hrun
    have hsplit : ∀ (a : ℕ) (j0 : ℕ) (st st2 : List SciHi × List SciHi),
        runCntBins g sz (a + 1) j0 st = some st2 →
        ∃ st1, runCntBins g sz a j0 st = some st1 ∧ stepCntBin g sz (j0 + a) st1 = some st2 := by
      intro a; induction a with
      | zero =>
        intro j0 st st2 h
        simp only [runCntBins, Nat.add_zero] at h ⊢
        cases hs : stepCntBin g sz j0 st with
        | none => simp [hs] at h
        | some s1 => simp only [hs, Option.some.injEq] at h; subst h; exact ⟨st, rfl, hs⟩
      | succ a' iha =>
        intro j0 st st2 h
        simp only [runCntBins] at h ⊢
        cases hs : stepCntBin g sz j0 st with
        | none => simp [hs] at h
        | some s1 =>
          simp only [hs] at h ⊢
          rcases iha (j0 + 1) s1 st2 h with ⟨st1, hr1, hst⟩
          exact ⟨st1, hr1, by simpa [Nat.add_assoc, Nat.add_comm 1] using hst⟩
    rcases hsplit k 1 (initCntState sz) (c0, c1) hrun with ⟨⟨p0, p1⟩, hrun0, hstep⟩
    rw [show 1 + k = k + 1 by omega] at hstep
    unfold stepCntBin at hstep
    cases hget : g.bins.get (k + 1) with
    | none => simp [hget] at hstep
    | some bx =>
      simp only [hget, Option.some.injEq] at hstep
      rw [addCountBinSciListFast_eq] at hstep
      have hbin := checkSingleCoarseGrid_bin_sound hGRH hprimes hg (by omega) hk_le hk60 hget
      obtain ⟨hp0l, hp1l, hp0c, hp1c⟩ := ih p0 p1 (by omega) (by nlinarith) hrun0
      have hgs := gridBinsSpec_valid hstep_ge2 (k + 1) N
      have hcard_sub : (gridBinPrimes g.step (k + 1) N).card ≤
          (binPrimes (if k + 1 == 1 then gridHeadCutoff g.step else k * g.step) ((k + 1) * g.step)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hcard_subR : ((gridBinPrimes g.step (k + 1) N).card : ℝ) ≤
          ((binPrimes (if k + 1 == 1 then gridHeadCutoff g.step else k * g.step) ((k + 1) * g.step)).card : ℝ) := by
        exact_mod_cast hcard_sub
      have hstep_cnt := addCountBinSciList_sound (sz := sz) (cost := k + 1) (ma0 := maxAcc0ForBin (k + 1))
        (P := gridBinPrimes g.step (k + 1) N) (rest := gridBinsSpec g.step k N)
        (states := (p0, p1)) (bx := bx)
        hgs.1
        (fun h8 => hcard_sub.trans (hbin.2.2.2.1 (hbin.2.1 ▸ h8)))
        ⟨hbin.2.2.2.2.1.1, hcard_subR.trans hbin.2.2.2.2.1.2⟩
        hp0l hp1l hp0c hp1c
      dsimp only at hstep_cnt
      rw [hstep] at hstep_cnt
      exact hstep_cnt

end BuchstabSwitchingK2.FiniteSlabs
