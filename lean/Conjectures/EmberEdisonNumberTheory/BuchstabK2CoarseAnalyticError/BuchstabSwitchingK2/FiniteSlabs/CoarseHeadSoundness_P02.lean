import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseDpSoundness_P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget_P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.GapSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.CntSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseHeadSoundness_P01

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.CoarseHeadSoundness (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

private lemma computeOctaveLoop_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    (N lb0 : ℕ) (hlb48 : lb0 ≤ 48) :
    ∀ (fuel curO : ℕ) (acc : OctaveHeadData),
      3 ≤ curO → (∃ k ≤ fuel, lb0 = curO * 2 ^ k) →
      0 ≤ acc.survLo → 0 ≤ acc.gapUpHi → 0 ≤ acc.gapLoHi →
      let P_cur := allOddSievePrimes N (Real.exp (curO : ℝ))
      let V_cur := ∏ p ∈ P_cur, (1 - totientInv p)
      (0 < acc.survLo → (acc.survLo : ℝ) / (SCALE : ℝ) ≤ V_cur ∧
        ∃ A_up A_lo A_diff : FinDivSieve N,
          A_up.primesIn P_cur ∧ A_lo.primesIn P_cur ∧ A_diff.primesIn P_cur ∧
          (∀ m, A_lo.eval m ≤ (if ∀ p ∈ P_cur, ¬ p ∣ m then 1 else 0) ∧
            (if ∀ p ∈ P_cur, ¬ p ∣ m then 1 else 0) ≤ A_up.eval m ∧
            A_diff.eval m = A_up.eval m - A_lo.eval m) ∧
          A_diff.main = A_up.main - A_lo.main ∧
          V_cur ≤ A_up.main ∧ (A_up.main - V_cur) / V_cur ≤ (acc.gapUpHi : ℝ) / (SCALE : ℝ) ∧
          A_lo.main ≤ V_cur ∧ (V_cur - A_lo.main) / V_cur ≤ (acc.gapLoHi : ℝ) / (SCALE : ℝ) ∧
          SciHi.MemUpper A_up.l1 acc.cntUpSci ∧
          SciHi.MemUpper A_lo.l1 acc.cntLoSci ∧
          SciHi.MemUpper A_diff.l1 acc.cntLoSci ∧
          A_up.maxLog (acc.thetaCap : ℝ) ∧ A_lo.maxLog (acc.thetaCap : ℝ) ∧ A_diff.maxLog (acc.thetaCap : ℝ) ∧
          A_up.sqfreeSupp ∧ A_up.wtAbsLeOne) →
      let res := computeOctaveLoop primes lb0 fuel curO acc
      let P_end := allOddSievePrimes N (Real.exp (lb0 : ℝ))
      let V_end := ∏ p ∈ P_end, (1 - totientInv p)
      0 ≤ res.survLo ∧ 0 ≤ res.gapUpHi ∧ 0 ≤ res.gapLoHi ∧
      (0 < res.survLo → (res.survLo : ℝ) / (SCALE : ℝ) ≤ V_end ∧
        ∃ H_up H_lo H_diff : FinDivSieve N,
          H_up.primesIn P_end ∧ H_lo.primesIn P_end ∧ H_diff.primesIn P_end ∧
          (∀ m, H_lo.eval m ≤ (if ∀ p ∈ P_end, ¬ p ∣ m then 1 else 0) ∧
            (if ∀ p ∈ P_end, ¬ p ∣ m then 1 else 0) ≤ H_up.eval m ∧
            H_diff.eval m = H_up.eval m - H_lo.eval m) ∧
          H_diff.main = H_up.main - H_lo.main ∧
          V_end ≤ H_up.main ∧ (H_up.main - V_end) / V_end ≤ (res.gapUpHi : ℝ) / (SCALE : ℝ) ∧
          H_lo.main ≤ V_end ∧ (V_end - H_lo.main) / V_end ≤ (res.gapLoHi : ℝ) / (SCALE : ℝ) ∧
          SciHi.MemUpper H_up.l1 res.cntUpSci ∧
          SciHi.MemUpper H_lo.l1 res.cntLoSci ∧
          SciHi.MemUpper H_diff.l1 res.cntLoSci ∧
          H_up.maxLog (res.thetaCap : ℝ) ∧ H_lo.maxLog (res.thetaCap : ℝ) ∧ H_diff.maxLog (res.thetaCap : ℝ) ∧
          H_up.sqfreeSupp ∧ H_up.wtAbsLeOne)
  | 0, curO, acc, _, ⟨k, hk, hlb⟩, hs0, hgu0, hgl0, hacc => by
    have hk0 : k = 0 := by omega
    subst hk0; simp only [pow_zero, mul_one] at hlb; subst hlb
    exact ⟨hs0, hgu0, hgl0, hacc⟩
  | fuel + 1, curO, acc, hcur3, ⟨k, hk, hlb⟩, hs0, hgu0, hgl0, hacc => by
    cases k with
    | zero =>
      simp only [pow_zero, mul_one] at hlb; subst lb0
      have hnot : Nat.ble (curO + 1) curO = false := by
        cases h : Nat.ble (curO + 1) curO with
        | false => rfl
        | true => have := Nat.ble_eq.mp h; omega
      simpa [computeOctaveLoop, hnot] using And.intro hs0 (And.intro hgu0 (And.intro hgl0 hacc))
    | succ k' =>
      have hnxt_le : curO * 2 ≤ lb0 := by
        rw [hlb, pow_succ']; have : 1 ≤ 2 ^ k' := Nat.one_le_pow _ _ (by decide); nlinarith
      have hble_t : Nat.ble (curO + 1) lb0 = true := Nat.ble_eq.mpr (by omega)
      have hnxt48 : curO * 2 ≤ 48 := by omega
      have hS := SCALE_real_pos
      set nxtO := curO * 2
      set r2 : ℕ := if Nat.ble nxtO 6 then 8 else 6
      have hbo_orig := computeCoarseBin_sound hGRH hprimes (by omega : curO < nxtO) hnxt48

      have hloop_eq : computeOctaveLoop primes lb0 (fuel + 1) curO acc =
          let bo := computeCoarseBin primes curO nxtO
          let el := elem10 primes bo (r2 + 2)
          let gu := if r2 + 1 < el.length then ceilDiv (getListIntD el (r2 + 1) * SCALE) bo.survivalLo else 0
          let gl := if r2 + 2 < el.length then ceilDiv (getListIntD el (r2 + 2) * SCALE) bo.survivalLo else 0
          let newUp := acc.gapUpHi + gu + ceilDiv (acc.gapUpHi * gu) SCALE
          let newLo := ceilDiv (acc.gapLoHi * (SCALE + gu)) SCALE +
                       ceilDiv (gl * (SCALE + acc.gapUpHi)) SCALE +
                       ceilDiv (acc.gapUpHi * gu) SCALE
          let newSurv := (acc.survLo * bo.survivalLo) / SCALE
          let oneS : SciHi := ⟨SCALE, -10⟩
          let (cpR2, cu) := octaveCountSum r2 1 bo.countSci oneS oneS
          let cpOdd := (cpR2.mul bo.countSci).divPosLo (((r2 + 1 : ℕ) : ℤ) * SCALE)
          let newCntLo := (acc.cntUpSci.mul (cu.add cpOdd)).add (acc.cntLoSci.mul cu)
          let newCntUp := acc.cntUpSci.mul cu
          let newTheta := acc.thetaCap + (r2 + 1) * nxtO
          computeOctaveLoop primes lb0 fuel nxtO ⟨newSurv, newUp, newLo, newTheta, newCntUp, newCntLo⟩ := by
        conv_lhs => unfold computeOctaveLoop
        simp only [hble_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, nxtO, r2]
      dsimp only
      rw [hloop_eq]
      generalize computeCoarseBin primes curO nxtO = bo at hbo_orig ⊢
      have hbo := hbo_orig
      have hbo_nn : 0 ≤ bo.survivalLo := hbo.1
      set el := elem10 primes bo (r2 + 2)
      set gu := if r2 + 1 < el.length then ceilDiv (getListIntD el (r2 + 1) * SCALE) bo.survivalLo else 0
      set gl := if r2 + 2 < el.length then ceilDiv (getListIntD el (r2 + 2) * SCALE) bo.survivalLo else 0
      set newUp := acc.gapUpHi + gu + ceilDiv (acc.gapUpHi * gu) SCALE
      set newLo := ceilDiv (acc.gapLoHi * (SCALE + gu)) SCALE +
                   ceilDiv (gl * (SCALE + acc.gapUpHi)) SCALE +
                   ceilDiv (acc.gapUpHi * gu) SCALE
      set newSurv := (acc.survLo * bo.survivalLo) / SCALE
      set oneS : SciHi := ⟨SCALE, -10⟩
      generalize hocs : octaveCountSum r2 1 bo.countSci oneS oneS = ocs
      set cpR2 := ocs.1
      set cu := ocs.2
      set cpOdd := (cpR2.mul bo.countSci).divPosLo (((r2 + 1 : ℕ) : ℤ) * SCALE)
      set newCntLo := (acc.cntUpSci.mul (cu.add cpOdd)).add (acc.cntLoSci.mul cu)
      set newCntUp := acc.cntUpSci.mul cu
      set newTheta := acc.thetaCap + (r2 + 1) * nxtO
      have hnewSurv_nn : 0 ≤ newSurv := Int.ediv_nonneg (mul_nonneg hs0 hbo_nn) SCALE_nonneg
      have hP_oct_sub : (binPrimes curO nxtO).filter (fun p => ¬ p ∣ N) ⊆ binPrimes curO nxtO :=
        Finset.filter_subset _ _
      set P_cur := allOddSievePrimes N (Real.exp (curO : ℝ))
      set P_oct := (binPrimes curO nxtO).filter (fun p => ¬ p ∣ N)
      set P_nxt := allOddSievePrimes N (Real.exp (nxtO : ℝ))
      have hgu_nn : 0 ≤ gu := by
        dsimp [gu]; split_ifs
        · by_cases hbp : 0 < bo.survivalLo
          · have hel := (hbo.2.2.2.2 (r2 + 2) P_oct hP_oct_sub).1 (r2 + 1)
            have h := self_le_ceilDiv_mul (getListIntD el (r2 + 1) * SCALE) hbp
            nlinarith [mul_nonneg hel SCALE_nonneg]
          · have hb0 : bo.survivalLo = 0 := by omega
            have hcd0 : ∀ x : ℤ, ceilDiv x 0 = 0 := fun x => by cases x <;> simp [ceilDiv]
            rw [hb0, hcd0]
        · exact le_rfl
      have hgl_nn : 0 ≤ gl := by
        dsimp [gl]; split_ifs
        · by_cases hbp : 0 < bo.survivalLo
          · have hel := (hbo.2.2.2.2 (r2 + 2) P_oct hP_oct_sub).1 (r2 + 2)
            have h := self_le_ceilDiv_mul (getListIntD el (r2 + 2) * SCALE) hbp
            nlinarith [mul_nonneg hel SCALE_nonneg]
          · have hb0 : bo.survivalLo = 0 := by omega
            have hcd0 : ∀ x : ℤ, ceilDiv x 0 = 0 := fun x => by cases x <;> simp [ceilDiv]
            rw [hb0, hcd0]
        · exact le_rfl
      have hcd_nn : ∀ x : ℤ, 0 ≤ x → 0 ≤ ceilDiv x SCALE := fun x hx => by
        have hSp := SCALE_pos
        have h := self_le_ceilDiv_mul x hSp; nlinarith
      have hnewUp_nn : 0 ≤ newUp := add_nonneg (add_nonneg hgu0 hgu_nn) (hcd_nn _ (mul_nonneg hgu0 hgu_nn))
      have hnewLo_nn : 0 ≤ newLo := by
        have h1 := hcd_nn _ (mul_nonneg hgl0 (add_nonneg SCALE_nonneg hgu_nn))
        have h2 := hcd_nn _ (mul_nonneg hgl_nn (add_nonneg SCALE_nonneg hgu0))
        have h3 := hcd_nn _ (mul_nonneg hgu0 hgu_nn)
        exact add_nonneg (add_nonneg h1 h2) h3
      have hstep_ok : 0 < newSurv → (newSurv : ℝ) / (SCALE : ℝ) ≤ ∏ p ∈ P_nxt, (1 - totientInv p) ∧
          ∃ H_up H_lo H_diff : FinDivSieve N,
            H_up.primesIn P_nxt ∧ H_lo.primesIn P_nxt ∧ H_diff.primesIn P_nxt ∧
            (∀ m, H_lo.eval m ≤ (if ∀ p ∈ P_nxt, ¬ p ∣ m then 1 else 0) ∧
              (if ∀ p ∈ P_nxt, ¬ p ∣ m then 1 else 0) ≤ H_up.eval m ∧
              H_diff.eval m = H_up.eval m - H_lo.eval m) ∧
            H_diff.main = H_up.main - H_lo.main ∧
            (∏ p ∈ P_nxt, (1 - totientInv p)) ≤ H_up.main ∧
            (H_up.main - ∏ p ∈ P_nxt, (1 - totientInv p)) / (∏ p ∈ P_nxt, (1 - totientInv p)) ≤ (newUp : ℝ) / (SCALE : ℝ) ∧
            H_lo.main ≤ ∏ p ∈ P_nxt, (1 - totientInv p) ∧
            ((∏ p ∈ P_nxt, (1 - totientInv p)) - H_lo.main) / (∏ p ∈ P_nxt, (1 - totientInv p)) ≤ (newLo : ℝ) / (SCALE : ℝ) ∧
            SciHi.MemUpper H_up.l1 newCntUp ∧
            SciHi.MemUpper H_lo.l1 newCntLo ∧
            SciHi.MemUpper H_diff.l1 newCntLo ∧
            H_up.maxLog (newTheta : ℝ) ∧ H_lo.maxLog (newTheta : ℝ) ∧ H_diff.maxLog (newTheta : ℝ) ∧
            H_up.sqfreeSupp ∧ H_up.wtAbsLeOne := by
        intro hns_pos
        have hmul_pos : 0 < acc.survLo * bo.survivalLo := by
          have := ediv_real_le (acc.survLo * bo.survivalLo) SCALE_pos
          have hvR : (0 : ℝ) < (newSurv : ℝ) := by exact_mod_cast hns_pos
          have hmR : (0 : ℝ) < ((acc.survLo * bo.survivalLo : ℤ) : ℝ) / (SCALE : ℝ) := lt_of_lt_of_le hvR this
          exact_mod_cast (div_pos_iff_of_pos_right hS).mp hmR
        have ha_pos : 0 < acc.survLo := by nlinarith [hbo.1]
        have hb_pos : 0 < bo.survivalLo := by nlinarith [hs0]
        obtain ⟨hA_surv, A_up, A_lo, A_diff, hA_pr1, hA_pr2, hA_pr3, hA_ev, hA_dm,
          hA_m1, hA_m2, hA_m3, hA_m4, hA_cu, hA_cl, hA_cd, hA_ml1, hA_ml2, hA_ml3, hA_sqf, hA_wt⟩ := hacc ha_pos
        have hP_nxt_eq : P_nxt = P_cur ∪ P_oct := by
          ext p
          simp only [P_nxt, P_cur, P_oct, allOddSievePrimes, binPrimes, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
          have hfl_le : Nat.floor (Real.exp (curO : ℝ)) ≤ Nat.floor (Real.exp (nxtO : ℝ)) :=
            Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast (by omega : curO ≤ nxtO)))
          have hfl_ge2 : 2 ≤ Nat.floor (Real.exp (curO : ℝ)) := by
            have h2 : Nat.floor (Real.exp (1 : ℝ)) = 2 := by
              have := floorExpLe8_eq 1 (by decide); simpa [floorExpLe8] using this
            have h3 := Nat.floor_mono (Real.exp_le_exp.mpr (show (1 : ℝ) ≤ (curO : ℝ) by exact_mod_cast (by omega : 1 ≤ curO)))
            omega
          constructor
          · rintro ⟨⟨hp2, hple⟩, hp, hnd⟩
            by_cases hle : p ≤ Nat.floor (Real.exp (curO : ℝ))
            · exact Or.inl ⟨⟨hp2, hle⟩, hp, hnd⟩
            · exact Or.inr ⟨⟨⟨by omega, hple⟩, hp, by omega⟩, hnd⟩
          · rintro (⟨⟨hp2, hle⟩, hp, hnd⟩ | ⟨⟨⟨hgt, hple⟩, hp, _⟩, hnd⟩)
            · exact ⟨⟨hp2, hle.trans hfl_le⟩, hp, hnd⟩
            · exact ⟨⟨by omega, hple⟩, hp, hnd⟩
        have hdisj : Disjoint P_cur P_oct := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [P_cur, P_oct, allOddSievePrimes, binPrimes, Finset.mem_filter, Finset.mem_Ioc] at h1 h2
          omega
        have hP_cur_info : ∀ p ∈ P_cur, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N := fun p hp => by
          simp only [P_cur, allOddSievePrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
          exact ⟨hp.2.1, by omega, hp.2.2⟩
        have hP_oct_info : ∀ p ∈ P_oct, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N := fun p hp => by
          simp only [P_oct, binPrimes, Finset.mem_filter] at hp
          exact ⟨hp.1.2.1, hp.1.2.2, hp.2⟩
        have hsurv_oct : (bo.survivalLo : ℝ) / (SCALE : ℝ) ≤ ∏ p ∈ P_oct, (1 - totientInv p) :=
          hbo.2.2.2.1.trans (prod_one_sub_mono hP_oct_sub fun p hp => by
            simp only [binPrimes, Finset.mem_filter] at hp
            have hb := totientInv_prime_bounds hp.2.1 hp.2.2; exact ⟨hb.1, hb.2.le⟩)
        have hV_cur_pos : 0 < ∏ p ∈ P_cur, (1 - totientInv p) := Finset.prod_pos fun p hp =>
          sub_pos.mpr (totientInv_prime_bounds (hP_cur_info p hp).1 (hP_cur_info p hp).2.1).2
        have hV_oct_pos : 0 < ∏ p ∈ P_oct, (1 - totientInv p) := Finset.prod_pos fun p hp =>
          sub_pos.mpr (totientInv_prime_bounds (hP_oct_info p hp).1 (hP_oct_info p hp).2.1).2

        have hr2_even : Even r2 := by dsimp [r2]; split_ifs <;> decide
        have hr2_odd : Odd (r2 + 1) := Even.add_one hr2_even
        set B_up := FinDivSieve.ofBonferroni N P_oct r2 hP_oct_info
        set B_lo := FinDivSieve.ofBonferroni N P_oct (r2 + 1) hP_oct_info
        set B_diff := B_up.sub B_lo
        have hB_ev : ∀ m, B_lo.eval m ≤ (if ∀ p ∈ P_oct, ¬ p ∣ m then 1 else 0) ∧
            (if ∀ p ∈ P_oct, ¬ p ∣ m then 1 else 0) ≤ B_up.eval m ∧
            B_diff.eval m = B_up.eval m - B_lo.eval m := fun m =>
          ⟨FinDivSieve.ofBonferroni_eval_odd N P_oct (r2 + 1) hP_oct_info hr2_odd m,
           FinDivSieve.ofBonferroni_eval_even N P_oct r2 hP_oct_info hr2_even m,
           FinDivSieve.eval_sub B_up B_lo m⟩
        have hbonf_up := bonferroni_elemSymm_bounds r2 (g := totientInv) (P := P_oct)
          (fun p hp => let hb := totientInv_prime_bounds (hP_oct_info p hp).1 (hP_oct_info p hp).2.1; ⟨hb.1, hb.2.le⟩)
        have hbonf_lo := bonferroni_elemSymm_bounds (r2 + 1) (g := totientInv) (P := P_oct)
          (fun p hp => let hb := totientInv_prime_bounds (hP_oct_info p hp).1 (hP_oct_info p hp).2.1; ⟨hb.1, hb.2.le⟩)
        simp only [Even.neg_one_pow hr2_even, one_mul] at hbonf_up
        simp only [Odd.neg_one_pow hr2_odd] at hbonf_lo
        have hBup_m := FinDivSieve.ofBonferroni_main N P_oct r2 hP_oct_info
        have hBlo_m := FinDivSieve.ofBonferroni_main N P_oct (r2 + 1) hP_oct_info
        have hhel := hbo.2.2.2.2 (r2 + 2) P_oct hP_oct_sub
        have hB_main : let V := ∏ p ∈ P_oct, (1 - totientInv p)
            V ≤ B_up.main ∧ (B_up.main - V) / V ≤ (gu : ℝ) / (SCALE : ℝ) ∧
            B_lo.main ≤ V ∧ (V - B_lo.main) / V ≤ (gl : ℝ) / (SCALE : ℝ) := by
          dsimp only
          have hup_ge : ∏ p ∈ P_oct, (1 - totientInv p) ≤ B_up.main := by
            rw [hBup_m]; linarith [hbonf_up.1]
          have hup_gap : (B_up.main - ∏ p ∈ P_oct, (1 - totientInv p)) / ∏ p ∈ P_oct, (1 - totientInv p) ≤ (gu : ℝ) / (SCALE : ℝ) := by
            have hnum : B_up.main - ∏ p ∈ P_oct, (1 - totientInv p) ≤ coarseElemSymm (r2 + 1) totientInv P_oct := by
              rw [hBup_m]; exact hbonf_up.2
            dsimp [gu]
            by_cases hlt : r2 + 1 < el.length
            · simp only [hlt, ↓reduceIte]
              have he1 := hhel.2.1 (r2 + 1) (by omega)
              have hdiv1 := div_le_div_of_nonneg_right (hnum.trans he1) hV_oct_pos.le
              have hel0 : (0 : ℝ) ≤ (getListIntD el (r2 + 1) : ℝ) := by exact_mod_cast hhel.1 (r2 + 1)
              have hdiv2 := div_le_div_of_nonneg_left (div_nonneg hel0 hS.le)
                (div_pos (by exact_mod_cast hb_pos) hS) hsurv_oct
              have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (getListIntD el (r2 + 1) * SCALE) hb_pos) hS.le
              have hrew : ((getListIntD el (r2 + 1) : ℝ) / (SCALE : ℝ)) / ((bo.survivalLo : ℝ) / (SCALE : ℝ)) =
                  ((getListIntD el (r2 + 1) * SCALE : ℤ) : ℝ) / (bo.survivalLo : ℝ) / (SCALE : ℝ) := by
                have hbne : (bo.survivalLo : ℝ) ≠ 0 := by exact_mod_cast hb_pos.ne'
                push_cast; field_simp [hS.ne', hbne]
              exact (hdiv1.trans hdiv2).trans (hrew.le.trans hcd)
            · simp only [hlt, ↓reduceIte, Int.cast_zero, zero_div]
              have hle_el : el.length ≤ r2 + 1 := Nat.le_of_not_lt hlt
              have h0 := hhel.2.2 (r2 + 1) (by omega) hle_el
              rw [h0] at hnum
              exact div_nonpos_of_nonpos_of_nonneg hnum hV_oct_pos.le
          have hlo_le : B_lo.main ≤ ∏ p ∈ P_oct, (1 - totientInv p) := by
            rw [hBlo_m]; linarith [hbonf_lo.1]
          have hlo_gap : (∏ p ∈ P_oct, (1 - totientInv p) - B_lo.main) / ∏ p ∈ P_oct, (1 - totientInv p) ≤ (gl : ℝ) / (SCALE : ℝ) := by
            have hnum : ∏ p ∈ P_oct, (1 - totientInv p) - B_lo.main ≤ coarseElemSymm (r2 + 2) totientInv P_oct := by
              rw [hBlo_m]; linarith [hbonf_lo.2]
            dsimp [gl]
            by_cases hlt : r2 + 2 < el.length
            · simp only [hlt, ↓reduceIte]
              have he1 := hhel.2.1 (r2 + 2) le_rfl
              have hdiv1 := div_le_div_of_nonneg_right (hnum.trans he1) hV_oct_pos.le
              have hel0 : (0 : ℝ) ≤ (getListIntD el (r2 + 2) : ℝ) := by exact_mod_cast hhel.1 (r2 + 2)
              have hdiv2 := div_le_div_of_nonneg_left (div_nonneg hel0 hS.le)
                (div_pos (by exact_mod_cast hb_pos) hS) hsurv_oct
              have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (getListIntD el (r2 + 2) * SCALE) hb_pos) hS.le
              have hrew : ((getListIntD el (r2 + 2) : ℝ) / (SCALE : ℝ)) / ((bo.survivalLo : ℝ) / (SCALE : ℝ)) =
                  ((getListIntD el (r2 + 2) * SCALE : ℤ) : ℝ) / (bo.survivalLo : ℝ) / (SCALE : ℝ) := by
                have hbne : (bo.survivalLo : ℝ) ≠ 0 := by exact_mod_cast hb_pos.ne'
                push_cast; field_simp [hS.ne', hbne]
              exact (hdiv1.trans hdiv2).trans (hrew.le.trans hcd)
            · simp only [hlt, ↓reduceIte, Int.cast_zero, zero_div]
              have hle_el : el.length ≤ r2 + 2 := Nat.le_of_not_lt hlt
              have h0 := hhel.2.2 (r2 + 2) le_rfl hle_el
              rw [h0] at hnum
              exact div_nonpos_of_nonpos_of_nonneg hnum hV_oct_pos.le
          exact ⟨hup_ge, hup_gap, hlo_le, hlo_gap⟩
        have hB_log : ∀ p ∈ P_oct, Real.log (p : ℝ) ≤ (nxtO : ℝ) := fun p hp => by
          simp only [P_oct, binPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
          rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr hp.1.2.1.pos)]
          exact (Nat.cast_le.mpr hp.1.1.2).trans (Nat.floor_le (Real.exp_pos _).le)
        have hB_ml1 : B_up.maxLog (((r2 + 1) * nxtO : ℕ) : ℝ) :=
          FinDivSieve.maxLog_mono (FinDivSieve.ofBonferroni_maxLog N P_oct r2 hP_oct_info (Nat.cast_nonneg nxtO) hB_log)
            (by exact_mod_cast Nat.mul_le_mul_right nxtO (Nat.le_succ r2))
        have hB_ml2 : B_lo.maxLog (((r2 + 1) * nxtO : ℕ) : ℝ) :=
          FinDivSieve.maxLog_mono (FinDivSieve.ofBonferroni_maxLog N P_oct (r2 + 1) hP_oct_info (Nat.cast_nonneg nxtO) hB_log)
            (by push_cast; rfl)
        have hB_ml3 : B_diff.maxLog (((r2 + 1) * nxtO : ℕ) : ℝ) :=
          FinDivSieve.maxLog_mono (FinDivSieve.maxLog_sub hB_ml1 hB_ml2) (by simp)
        have hcomb := product_combine_triples hP_cur_info hP_oct_info hdisj
          ⟨hA_pr1, hA_pr2, hA_pr3⟩
          ⟨FinDivSieve.ofBonferroni_primesIn N P_oct r2 hP_oct_info,
           FinDivSieve.ofBonferroni_primesIn N P_oct (r2 + 1) hP_oct_info,
           FinDivSieve.primesIn_mono (FinDivSieve.primesIn_sub
             (FinDivSieve.ofBonferroni_primesIn N P_oct r2 hP_oct_info)
             (FinDivSieve.ofBonferroni_primesIn N P_oct (r2 + 1) hP_oct_info)) (by simp)⟩
          hA_ev hB_ev hA_dm (FinDivSieve.main_sub B_up B_lo)
          hgu0 hgl0 hgu_nn hgl_nn
          ⟨hA_m1, hA_m2, hA_m3, hA_m4⟩ hB_main
          ⟨hA_ml1, hA_ml2, hA_ml3⟩ ⟨hB_ml1, hB_ml2, hB_ml3⟩
          ⟨hA_sqf, hA_wt⟩ ⟨FinDivSieve.ofBonferroni_sqfreeSupp N P_oct r2 hP_oct_info,
            FinDivSieve.ofBonferroni_wtAbsLeOne N P_oct r2 hP_oct_info⟩

        have hcard_le : (P_oct.card : ℝ) ≤ ((binPrimes curO nxtO).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hP_oct_sub
        have hcard_sci : SciHi.MemUpper (P_oct.card : ℝ) bo.countSci :=
          ⟨hbo.2.2.1.1, hcard_le.trans hbo.2.2.1.2⟩
        have hoct_cnt := octaveCountSum_sound hcard_sci r2 1 oneS oneS le_rfl
          (by simpa using sciHi_one_mem) (by simpa using sciHi_one_mem)
        dsimp only at hoct_cnt
        rw [hocs] at hoct_cnt
        have hBup_l1 : SciHi.MemUpper B_up.l1 cu := by
          have h1 := FinDivSieve.ofBonferroni_l1_le N P_oct r2 hP_oct_info
          have h2 : ∑ j ∈ Finset.range (r2 + 1), (Nat.choose P_oct.card j : ℝ) ≤
              ∑ j ∈ Finset.range (1 + r2), (P_oct.card : ℝ) ^ j / (j.factorial : ℝ) := by
            rw [Nat.add_comm 1 r2]; exact Finset.sum_le_sum fun j _ => choose_le_pow_div_fact P_oct.card j
          exact ⟨hoct_cnt.2.1, (h1.trans h2).trans hoct_cnt.2.2⟩
        have hcpOdd_mem : SciHi.MemUpper ((P_oct.card : ℝ) ^ (r2 + 1) / ((r2 + 1).factorial : ℝ)) cpOdd := by
          have hrS : (0 : ℤ) < ((r2 + 1 : ℕ) : ℤ) * SCALE := mul_pos (by omega) SCALE_pos
          have hr2_sub : 1 + r2 - 1 = r2 := by omega
          have hcpR2_mem : SciHi.MemUpper ((P_oct.card : ℝ) ^ r2 / (r2.factorial : ℝ)) cpR2 := by
            have h1 := hoct_cnt.1
            rw [hr2_sub] at h1
            exact h1
          have h0 : (0 : ℝ) ≤ (P_oct.card : ℝ) ^ r2 / (r2.factorial : ℝ) :=
            div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
          have hmul := SciHi.mul_mem h0 (Nat.cast_nonneg _) hcpR2_mem hcard_sci
          have hdiv := SciHi.divPosLo_mem (mul_nonneg h0 (Nat.cast_nonneg _))
            (bLo12 := ((r2 + 1 : ℕ) : ℤ) * SCALE) hrS
            (by push_cast; rw [mul_div_cancel_right₀ _ hS.ne']) hmul
          have hpow : ((P_oct.card : ℝ) ^ r2 / (r2.factorial : ℝ) * (P_oct.card : ℝ)) / ((r2 : ℝ) + 1) =
              (P_oct.card : ℝ) ^ (r2 + 1) / ((r2 + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
              pow_succ, div_mul_eq_mul_div, div_div, mul_comm (r2.factorial : ℝ)]
          rwa [hpow] at hdiv
        have hBdiff_l1 : SciHi.MemUpper B_diff.l1 cpOdd := by
          have hsym : B_diff.l1 = (B_lo.sub B_up).l1 := by
            dsimp only [B_diff]
            unfold FinDivSieve.l1 FinDivSieve.sub FinDivSieve.add FinDivSieve.scale
            dsimp only
            rw [Finset.union_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            have : (if d ∈ B_up.supp then B_up.wt d else 0) + (if d ∈ B_lo.supp then (-1 : ℝ) * B_lo.wt d else 0) =
                -((if d ∈ B_lo.supp then B_lo.wt d else 0) + (if d ∈ B_up.supp then (-1 : ℝ) * B_up.wt d else 0)) := by
              split_ifs <;> ring
            rw [this, abs_neg]
          rw [hsym]
          have h1 := FinDivSieve.ofBonferroni_sub_succ_l1_le N P_oct r2 hP_oct_info
          exact ⟨hcpOdd_mem.1, (h1.trans (choose_le_pow_div_fact P_oct.card (r2 + 1))).trans hcpOdd_mem.2⟩
        have hBlo_l1 : SciHi.MemUpper B_lo.l1 (cu.add cpOdd) := by
          have h1 := FinDivSieve.ofBonferroni_l1_le N P_oct (r2 + 1) hP_oct_info
          rw [Finset.sum_range_succ] at h1
          have hsum_le : ∑ j ∈ Finset.range (r2 + 1), (Nat.choose P_oct.card j : ℝ) ≤ cu.val :=
            (Finset.sum_le_sum fun j _ => choose_le_pow_div_fact P_oct.card j).trans (by rw [Nat.add_comm] at hoct_cnt; exact hoct_cnt.2.2)
          have hadd := SciHi.add_mem (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
            ⟨hoct_cnt.2.1, hsum_le⟩ ⟨hcpOdd_mem.1, (choose_le_pow_div_fact P_oct.card (r2 + 1)).trans hcpOdd_mem.2⟩
          exact ⟨hadd.1, h1.trans hadd.2⟩
        have hBdiff_l1_le : SciHi.MemUpper B_diff.l1 (cu.add cpOdd) := by
          have h0 : (0 : ℝ) ≤ cu.val := (FinDivSieve.l1_nonneg B_up).trans hBup_l1.2
          have hadd := SciHi.add_mem (FinDivSieve.l1_nonneg B_up) (FinDivSieve.l1_nonneg B_diff) hBup_l1 hBdiff_l1
          exact ⟨hadd.1, (le_add_of_nonneg_left (FinDivSieve.l1_nonneg B_up)).trans hadd.2⟩

        have hPup_cnt := SciHi.mul_mem (FinDivSieve.l1_nonneg A_up) (FinDivSieve.l1_nonneg B_up) hA_cu hBup_l1
        have hPlo_cnt := SciHi.add_mem (mul_nonneg (FinDivSieve.l1_nonneg A_up) (FinDivSieve.l1_nonneg B_lo))
          (mul_nonneg (FinDivSieve.l1_nonneg A_diff) (FinDivSieve.l1_nonneg B_up))
          (SciHi.mul_mem (FinDivSieve.l1_nonneg A_up) (FinDivSieve.l1_nonneg B_lo) hA_cu hBlo_l1)
          (SciHi.mul_mem (FinDivSieve.l1_nonneg A_diff) (FinDivSieve.l1_nonneg B_up) hA_cd hBup_l1)
        have hPdiff_cnt := SciHi.add_mem (mul_nonneg (FinDivSieve.l1_nonneg A_up) (FinDivSieve.l1_nonneg B_diff))
          (mul_nonneg (FinDivSieve.l1_nonneg A_diff) (FinDivSieve.l1_nonneg B_up))
          (SciHi.mul_mem (FinDivSieve.l1_nonneg A_up) (FinDivSieve.l1_nonneg B_diff) hA_cu hBdiff_l1_le)
          (SciHi.mul_mem (FinDivSieve.l1_nonneg A_diff) (FinDivSieve.l1_nonneg B_up) hA_cd hBup_l1)

        have hsurv_nxt : (newSurv : ℝ) / (SCALE : ℝ) ≤ ∏ p ∈ P_nxt, (1 - totientInv p) := by
          rw [hP_nxt_eq, Finset.prod_union hdisj]
          have hed := div_le_div_of_nonneg_right (ediv_real_le (acc.survLo * bo.survivalLo) SCALE_pos) hS.le
          have hrew : ((acc.survLo * bo.survivalLo : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) =
              ((acc.survLo : ℝ) / (SCALE : ℝ)) * ((bo.survivalLo : ℝ) / (SCALE : ℝ)) := by push_cast; ring
          exact hed.trans (hrew.le.trans (mul_le_mul hA_surv hsurv_oct (div_nonneg (by exact_mod_cast hb_pos.le) hS.le) hV_cur_pos.le))
        rw [hP_nxt_eq]
        refine ⟨hP_nxt_eq ▸ hsurv_nxt, _, _, _, hcomb.1.1, hcomb.1.2.1, hcomb.1.2.2,
          hcomb.2.1, hcomb.2.2.1, hcomb.2.2.2.2.1.1, hcomb.2.2.2.2.1.2.1,
          hcomb.2.2.2.2.1.2.2.1, hcomb.2.2.2.2.1.2.2.2,
          ⟨hPup_cnt.1, hcomb.2.2.2.2.2.1.1.trans hPup_cnt.2⟩,
          ⟨hPlo_cnt.1, hcomb.2.2.2.2.2.1.2.1.trans hPlo_cnt.2⟩,
          ⟨hPdiff_cnt.1, (hcomb.2.2.2.2.2.1.2.2.trans (by rw [add_comm])).trans hPdiff_cnt.2⟩,
          by simpa [newTheta, Nat.cast_add] using hcomb.2.2.2.2.2.2.1.1,
          by simpa [newTheta, Nat.cast_add] using hcomb.2.2.2.2.2.2.1.2.1,
          by simpa [newTheta, Nat.cast_add] using hcomb.2.2.2.2.2.2.1.2.2,
          hcomb.2.2.2.2.2.2.2.1, hcomb.2.2.2.2.2.2.2.2⟩
      have hrec := computeOctaveLoop_sound hGRH hprimes N lb0 hlb48 fuel nxtO
        ⟨newSurv, newUp, newLo, newTheta, newCntUp, newCntLo⟩
        (by omega) ⟨k', by omega, by rw [hlb, pow_succ']; ring⟩
        hnewSurv_nn hnewUp_nn hnewLo_nn hstep_ok
      dsimp only
      rw [hocs]
      cases ocs with
      | mk cp_v cu_v => exact hrec

theorem computeOctaveHead_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {step : ℕ} (hstep : (step == 2 || step == 4 || step == 8 || step == 16 || step == 32 || step == 64) = true)
    (N : ℕ) :
    let hd := computeOctaveHead primes step
    let H := headPrimes step N
    let V := ∏ p ∈ H, (1 - totientInv p)
    0 ≤ hd.survLo ∧ 0 ≤ hd.gapUpHi ∧ 0 ≤ hd.gapLoHi ∧
    (0 < hd.survLo →
      (hd.survLo : ℝ) / (SCALE : ℝ) ≤ V ∧
      ∃ H_up H_lo H_diff : FinDivSieve N,
        H_up.primesIn H ∧ H_lo.primesIn H ∧ H_diff.primesIn H ∧
        (∀ m, H_lo.eval m ≤ (if ∀ p ∈ H, ¬ p ∣ m then 1 else 0) ∧
          (if ∀ p ∈ H, ¬ p ∣ m then 1 else 0) ≤ H_up.eval m ∧
          H_diff.eval m = H_up.eval m - H_lo.eval m) ∧
        H_diff.main = H_up.main - H_lo.main ∧
        V ≤ H_up.main ∧ (H_up.main - V) / V ≤ (hd.gapUpHi : ℝ) / (SCALE : ℝ) ∧
        H_lo.main ≤ V ∧ (V - H_lo.main) / V ≤ (hd.gapLoHi : ℝ) / (SCALE : ℝ) ∧
        SciHi.MemUpper H_up.l1 hd.cntUpSci ∧
        SciHi.MemUpper H_lo.l1 hd.cntLoSci ∧
        SciHi.MemUpper H_diff.l1 hd.cntLoSci ∧
        H_up.maxLog (hd.thetaCap : ℝ) ∧ H_lo.maxLog (hd.thetaCap : ℝ) ∧ H_diff.maxLog (hd.thetaCap : ℝ) ∧
        H_up.sqfreeSupp ∧ H_up.wtAbsLeOne) := by
  intro hd H V
  by_cases hs2 : step = 2
  · subst hs2
    have hH_emp : H = ∅ := by
      dsimp [H, headPrimes, gridHeadCutoff, allOddSievePrimes]
      have hfl : Nat.floor (Real.exp (1 : ℝ)) = 2 := by
        have := floorExpLe8_eq 1 (by decide); simpa [floorExpLe8] using this
      simp [hfl]
    have hhd : hd = ⟨SCALE, 0, 0, 0, ⟨SCALE, -10⟩, ⟨SCALE, -10⟩⟩ := rfl
    dsimp only [V]
    rw [hhd, hH_emp]
    refine ⟨SCALE_nonneg, le_rfl, le_rfl, fun _ => ?_⟩
    refine ⟨by simp [SCALE_real_pos.ne'], FinDivSieve.one N, FinDivSieve.one N, FinDivSieve.zero N,
      FinDivSieve.primesIn_one, FinDivSieve.primesIn_one, FinDivSieve.primesIn_zero ∅,
      fun m => by simp, by simp, by simp, by simp, by simp, by simp,
      by simpa using sciHi_one_mem, by simpa using sciHi_one_mem,
      ⟨sciHi_one_mem.1, by simp; exact le_trans zero_le_one sciHi_one_mem.2⟩,
      by simpa using FinDivSieve.maxLog_one, by simpa using FinDivSieve.maxLog_one,
      FinDivSieve.maxLog_zero _, FinDivSieve.sqfreeSupp_one, FinDivSieve.wtAbsLeOne_one⟩
  · have hs_cases : step = 4 ∨ step = 8 ∨ step = 16 ∨ step = 32 ∨ step = 64 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hstep; omega
    have hlb_eq : gridHeadCutoff step = (3 * step) / 4 := by
      unfold gridHeadCutoff; simp [beq_false_of_ne hs2]
    set lb0 := (3 * step) / 4
    have hlb48 : lb0 ≤ 48 := by dsimp [lb0]; omega
    have hpow2 : ∃ k ≤ 8, lb0 = 3 * 2 ^ k := by
      dsimp [lb0]
      rcases hs_cases with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨3, by decide, by decide⟩
      · exact ⟨4, by decide, by decide⟩
    set b0 := computeCoarseBin primes 0 3
    set c0 := SciHi.ofNat (1 <<< b0.knownCount)
    have hb0 := computeCoarseBin_sound hGRH hprimes (by decide : 0 < 3) (by decide : 3 ≤ 48)
    have hbase : 0 < b0.survivalLo →
        (b0.survivalLo : ℝ) / (SCALE : ℝ) ≤ ∏ p ∈ allOddSievePrimes N (Real.exp (3 : ℝ)), (1 - totientInv p) ∧
        ∃ A_up A_lo A_diff : FinDivSieve N,
          A_up.primesIn (allOddSievePrimes N (Real.exp (3 : ℝ))) ∧
          A_lo.primesIn (allOddSievePrimes N (Real.exp (3 : ℝ))) ∧
          A_diff.primesIn (allOddSievePrimes N (Real.exp (3 : ℝ))) ∧
          (∀ m, A_lo.eval m ≤ (if ∀ p ∈ allOddSievePrimes N (Real.exp (3 : ℝ)), ¬ p ∣ m then 1 else 0) ∧
            (if ∀ p ∈ allOddSievePrimes N (Real.exp (3 : ℝ)), ¬ p ∣ m then 1 else 0) ≤ A_up.eval m ∧
            A_diff.eval m = A_up.eval m - A_lo.eval m) ∧
          A_diff.main = A_up.main - A_lo.main ∧
          (∏ p ∈ allOddSievePrimes N (Real.exp (3 : ℝ)), (1 - totientInv p)) ≤ A_up.main ∧
          (A_up.main - ∏ p ∈ allOddSievePrimes N (Real.exp (3 : ℝ)), (1 - totientInv p)) /
            (∏ p ∈ allOddSievePrimes N (Real.exp (3 : ℝ)), (1 - totientInv p)) ≤ ((0 : ℤ) : ℝ) / (SCALE : ℝ) ∧
          A_lo.main ≤ ∏ p ∈ allOddSievePrimes N (Real.exp (3 : ℝ)), (1 - totientInv p) ∧
          ((∏ p ∈ allOddSievePrimes N (Real.exp (3 : ℝ)), (1 - totientInv p)) - A_lo.main) /
            (∏ p ∈ allOddSievePrimes N (Real.exp (3 : ℝ)), (1 - totientInv p)) ≤ ((0 : ℤ) : ℝ) / (SCALE : ℝ) ∧
          SciHi.MemUpper A_up.l1 c0 ∧ SciHi.MemUpper A_lo.l1 c0 ∧ SciHi.MemUpper A_diff.l1 c0 ∧
          A_up.maxLog ((16 : ℕ) : ℝ) ∧ A_lo.maxLog ((16 : ℕ) : ℝ) ∧ A_diff.maxLog ((16 : ℕ) : ℝ) ∧
          A_up.sqfreeSupp ∧ A_up.wtAbsLeOne := by
      intro _
      set P0 := allOddSievePrimes N (Real.exp (3 : ℝ))
      have hP0_sub : P0 ⊆ binPrimes 0 3 := by
        intro p hp
        simp only [P0, allOddSievePrimes, binPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
        have hfl0 : Nat.floor (Real.exp ((0 : ℕ) : ℝ)) = 1 := by simp
        exact ⟨⟨by rw [hfl0]; omega, hp.1.2⟩, hp.2.1, by omega⟩
      have hP0_info : ∀ p ∈ P0, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N := fun p hp => by
        simp only [P0, allOddSievePrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
        exact ⟨hp.2.1, by omega, hp.2.2⟩
      have hsurv0 : (b0.survivalLo : ℝ) / (SCALE : ℝ) ≤ ∏ p ∈ P0, (1 - totientInv p) :=
        hb0.2.2.2.1.trans (prod_one_sub_mono hP0_sub fun p hp => by
          simp only [binPrimes, Finset.mem_filter] at hp
          have hb := totientInv_prime_bounds hp.2.1 hp.2.2; exact ⟨hb.1, hb.2.le⟩)
      set S0 := FinDivSieve.ofBonferroni N P0 P0.card hP0_info
      have hS0_main : S0.main = ∏ p ∈ P0, (1 - totientInv p) := by
        rw [FinDivSieve.ofBonferroni_main, prod_one_sub_eq_alt_elemSymm]
      have hS0_l1 : SciHi.MemUpper S0.l1 c0 := by
        have h1 := FinDivSieve.ofBonferroni_l1_le N P0 P0.card hP0_info
        have h2 : ∑ r ∈ Finset.range (P0.card + 1), (Nat.choose P0.card r : ℝ) = ((2 ^ P0.card : ℕ) : ℝ) := by
          rw [← Nat.cast_sum, Nat.sum_range_choose]
        have hcard_le : P0.card ≤ b0.knownCount :=
          (Finset.card_le_card hP0_sub).trans (hb0.2.1 (by decide))
        have hpow_le : 2 ^ P0.card ≤ 1 <<< b0.knownCount := by
          rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_le_pow_right (by decide) hcard_le
        have hnat_mem := SciHi.ofNat_mem (1 <<< b0.knownCount)
        exact ⟨hnat_mem.1, (h1.trans (h2.le.trans (by exact_mod_cast hpow_le))).trans hnat_mem.2⟩
      have hS0_ml : S0.maxLog ((16 : ℕ) : ℝ) := by
        refine FinDivSieve.maxLog_mono (FinDivSieve.ofBonferroni_maxLog_sum N P0 P0.card hP0_info) ?_
        have hsum_le : ∑ p ∈ P0, Real.log (p : ℝ) ≤ ∑ p ∈ binPrimes 0 3, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hP0_sub fun p hp _ =>
            Real.log_nonneg (by simp only [binPrimes, Finset.mem_filter] at hp; exact_mod_cast hp.2.1.one_lt.le)
        have hbin03 : binPrimes 0 3 = {3, 5, 7, 11, 13, 17, 19} := by
          have hfl0 : Nat.floor (Real.exp ((0 : ℕ) : ℝ)) = 1 := by simp
          have hfl3 : Nat.floor (Real.exp ((3 : ℕ) : ℝ)) = 20 := by
            have := floorExpLe8_eq 3 (by decide); simpa [floorExpLe8] using this
          unfold binPrimes; rw [hfl0, hfl3]; decide
        have hprod_le : ∑ p ∈ binPrimes 0 3, Real.log (p : ℝ) ≤ (16 : ℝ) := by
          rw [hbin03, ← Real.log_prod (fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)]
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have h20 : (20 : ℝ) ≤ Real.exp 3 := by
            have := floorExpLe8_eq 3 (by decide)
            have hfl := Nat.floor_le (Real.exp_pos (3 : ℝ)).le
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num] at hfl ⊢
            rw [this] at hfl; simpa [floorExpLe8] using hfl
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by
            have := floorExpLe8_eq 1 (by decide)
            have hfl := Nat.floor_le (Real.exp_pos (1 : ℝ)).le
            rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num] at hfl ⊢
            rw [this] at hfl; simpa [floorExpLe8] using hfl
          have h16 : (20 : ℝ) ^ 5 * 2 ≤ Real.exp 16 := by
            calc (20 : ℝ) ^ 5 * 2 ≤ (Real.exp 3) ^ 5 * Real.exp 1 :=
                  mul_le_mul (pow_le_pow_left₀ (by norm_num) h20 5) h2 (by norm_num) (by positivity)
              _ = Real.exp 16 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
          have hnum : (∏ p ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (p : ℝ)) ≤ (20 : ℝ) ^ 5 * 2 := by norm_num
          exact hnum.trans h16
        exact hsum_le.trans (by simpa using hprod_le)
      refine ⟨hsurv0, S0, S0, FinDivSieve.zero N,
        FinDivSieve.ofBonferroni_primesIn N P0 P0.card hP0_info,
        FinDivSieve.ofBonferroni_primesIn N P0 P0.card hP0_info,
        FinDivSieve.primesIn_zero P0,
        fun m => by
          have hf := FinDivSieve.ofBonferroni_eval_full N P0 P0.card hP0_info le_rfl m
          change (FinDivSieve.ofBonferroni N P0 P0.card hP0_info).eval m ≤ _ ∧
            _ ≤ (FinDivSieve.ofBonferroni N P0 P0.card hP0_info).eval m ∧
            (FinDivSieve.zero N).eval m = _
          rw [hf]; exact ⟨le_rfl, le_rfl, by simp⟩,
        by simp, hS0_main.symm.le, by simp [hS0_main], hS0_main.le, by simp [hS0_main],
        hS0_l1, hS0_l1, ⟨hS0_l1.1, by simp; exact (FinDivSieve.l1_nonneg S0).trans hS0_l1.2⟩,
        hS0_ml, hS0_ml, FinDivSieve.maxLog_zero _,
        FinDivSieve.ofBonferroni_sqfreeSupp N P0 P0.card hP0_info,
        FinDivSieve.ofBonferroni_wtAbsLeOne N P0 P0.card hP0_info⟩
    have hloop := computeOctaveLoop_sound hGRH hprimes N lb0 hlb48 8 3 ⟨b0.survivalLo, 0, 0, 16, c0, c0⟩
      le_rfl hpow2 hb0.1 le_rfl le_rfl hbase
    have hH_eq : H = allOddSievePrimes N (Real.exp (lb0 : ℝ)) := by
      dsimp [H, headPrimes]; rw [hlb_eq]
    have hhd_eq : hd = computeOctaveLoop primes lb0 8 3 ⟨b0.survivalLo, 0, 0, 16, c0, c0⟩ := by
      dsimp [hd]; unfold computeOctaveHead; simp [beq_false_of_ne hs2, lb0, b0, c0]
    dsimp only at hloop
    dsimp only [V]
    rw [hH_eq, hhd_eq]
    exact hloop

private lemma binRosserDivisorSum_sandwich_vol :
    ∀ (bins : List CoarseBinSpec), ValidBinSpecs bins →
      (∀ b ∈ bins, ∀ p ∈ b.1, 3 ≤ p) →
      ∀ cap : ℕ,
        binRosserDivisorSum totientInv true cap bins ≤ binSieveVol totientInv bins ∧
        binSieveVol totientInv bins ≤ binRosserDivisorSum totientInv false cap bins
  | [], _, _, _ => by simp [binRosserDivisorSum, binSieveVol, totientInv_one]
  | (P, cost, ma0) :: rest, hvalid, h3, cap => by
    rcases hvalid with ⟨hP_prime, _, _, hrest_lt, hrest_valid⟩
    have hrest3 : ∀ b ∈ rest, ∀ p ∈ b.1, 3 ≤ p := fun b hb => h3 b (List.mem_cons_of_mem _ hb)
    have hih := binRosserDivisorSum_sandwich_vol rest hrest_valid hrest3
    have hP_bds : ∀ p ∈ P, 0 ≤ totientInv p ∧ totientInv p < 1 := fun p hp =>
      totientInv_prime_bounds (hP_prime p hp) (h3 (P, cost, ma0) (by simp) p hp)
    have hVR_pos : 0 < binSieveVol totientInv rest := binSieveVol_pos fun b hb p hp =>
      (totientInv_prime_bounds (FinDivSieve.validBinSpecs_prime_hs hrest_valid hb hp) (hrest3 b hb p hp)).2
    have hexpand : ∀ (side : Bool),
        binRosserDivisorSum totientInv side cap ((P, cost, ma0) :: rest) =
          ∑ r ∈ Finset.range (maxAccAt side cap cost ma0 + 1),
            (-1 : ℝ) ^ r * coarseElemSymm r totientInv P *
              binRosserDivisorSum totientInv (if r % 2 == 1 then !side else side) (cap - r * cost) rest := by
      intro side
      conv_lhs => unfold binRosserDivisorSum
      refine Finset.sum_congr rfl fun r _ => ?_
      have hin : (∑ T ∈ P.powersetCard r,
          binRosserDivisorSum (fun d => totientInv ((∏ p ∈ T, p) * d))
            (if r % 2 == 1 then !side else side) (cap - r * cost) rest) =
          coarseElemSymm r totientInv P *
            binRosserDivisorSum totientInv (if r % 2 == 1 then !side else side) (cap - r * cost) rest := by
        unfold coarseElemSymm; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTP := (Finset.mem_powersetCard.mp hT).1
        have hcop_T : ∀ b' ∈ rest, ∀ q ∈ b'.1, Nat.Coprime (∏ p ∈ T, p) q := fun b' hb' q hq => by
          refine Nat.Coprime.prod_left fun p hp => ?_
          have hne : p ≠ q := fun heq => Finset.disjoint_left.mp (hrest_lt b' hb').2 (hTP hp) (heq ▸ hq)
          exact (Nat.coprime_primes (hP_prime p (hTP hp)) (FinDivSieve.validBinSpecs_prime_hs hrest_valid hb' hq)).mpr hne
        rw [binRosserDivisorSum_mult_mul totientInv_one (fun _ _ h => totientInv_mul h) rest hrest_valid _ _ hcop_T,
          FinDivSieve.totientInv_prod_primes fun p hp => hP_prime p (hTP hp)]
      rw [hin]; ring
    constructor
    · rw [hexpand true]
      have hterm : ∀ r ∈ Finset.range (maxAccAt true cap cost ma0 + 1),
          (-1 : ℝ) ^ r * coarseElemSymm r totientInv P *
            binRosserDivisorSum totientInv (if r % 2 == 1 then !true else true) (cap - r * cost) rest ≤
          (-1 : ℝ) ^ r * coarseElemSymm r totientInv P * binSieveVol totientInv rest := by
        intro r _
        have hel_nn : 0 ≤ coarseElemSymm r totientInv P := coarseElemSymm_nonneg fun p hp => (hP_bds p hp).1
        by_cases hodd : r % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte, Bool.not_true, Odd.neg_one_pow (Nat.odd_iff.mpr hodd)]
          nlinarith [(hih (cap - r * cost)).2]
        · have hev : r % 2 = 0 := by omega
          simp only [show (r % 2 == 1) = false by simp [hev], Bool.false_eq_true, ↓reduceIte,
            Even.neg_one_pow (Nat.even_iff.mpr hev)]
          nlinarith [(hih (cap - r * cost)).1]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have hbonf := (bonferroni_elemSymm_bounds (maxAccAt true cap cost ma0)
        (fun p hp => ⟨(hP_bds p hp).1, (hP_bds p hp).2.le⟩)).1
      rw [Odd.neg_one_pow (maxAccAt_odd_true cap cost ma0)] at hbonf
      exact mul_le_mul_of_nonneg_right (by linarith) hVR_pos.le
    · rw [hexpand false]
      have hterm : ∀ r ∈ Finset.range (maxAccAt false cap cost ma0 + 1),
          (-1 : ℝ) ^ r * coarseElemSymm r totientInv P * binSieveVol totientInv rest ≤
          (-1 : ℝ) ^ r * coarseElemSymm r totientInv P *
            binRosserDivisorSum totientInv (if r % 2 == 1 then !false else false) (cap - r * cost) rest := by
        intro r _
        have hel_nn : 0 ≤ coarseElemSymm r totientInv P := coarseElemSymm_nonneg fun p hp => (hP_bds p hp).1
        by_cases hodd : r % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte, Bool.not_false, Odd.neg_one_pow (Nat.odd_iff.mpr hodd)]
          nlinarith [(hih (cap - r * cost)).1]
        · have hev : r % 2 = 0 := by omega
          simp only [show (r % 2 == 1) = false by simp [hev], Bool.false_eq_true, ↓reduceIte,
            Even.neg_one_pow (Nat.even_iff.mpr hev)]
          nlinarith [(hih (cap - r * cost)).2]
      refine le_trans ?_ (Finset.sum_le_sum hterm)
      rw [← Finset.sum_mul]
      have hbonf := (bonferroni_elemSymm_bounds (maxAccAt false cap cost ma0)
        (fun p hp => ⟨(hP_bds p hp).1, (hP_bds p hp).2.le⟩)).1
      rw [Even.neg_one_pow (maxAccAt_even_false cap cost ma0), one_mul] at hbonf
      exact mul_le_mul_of_nonneg_right (by linarith) hVR_pos.le

theorem coarse_sieve_upper_with_q_of_snap
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    {sz gW gS m kDp : ℕ} {vol : ℤ} {g0 g1 : ℕ} {N : ℕ}
    (heven : Even N) (hgW : 1 ≤ gW) (hgSW : gS ≤ gW)
    (hm1 : 1 ≤ m) (hm_le : m ≤ g.maxBin) (hm60 : m * g.step ≤ 60000)
    (hk : kDp < sz)
    (hgap : PackedCoarse.GapSnapValid primes g sz gW gS m (vol, g0, g1))
    (hvol_pos : 0 < vol) :
    let Z := Real.exp ((m * g.step : ℕ) : ℝ)
    let P_all := allOddSievePrimes N Z
    let gapHi := headCombineUpGap g.head (PackedCoarse.decodeGapSlot gW gS g0 kDp)
    (vol : ℝ) / (SCALE : ℝ) ≤ sieveVolume N Z ∧
    0 ≤ gapHi ∧
    ∃ S_up : FinDivSieve N,
      S_up.primesIn P_all ∧
      S_up.sqfreeSupp ∧
      S_up.wtAbsLeOne ∧
      S_up.maxLog ((kDp * g.step + g.head.thetaCap : ℕ) : ℝ) ∧
      (∀ n, (if ∀ p ∈ P_all, ¬ p ∣ n then (1 : ℝ) else 0) ≤ S_up.eval n) ∧
      S_up.main ≤ sieveVolume N Z * (1 + (gapHi : ℝ) / (SCALE : ℝ)) ∧
      (∃ lH : ℝ, 0 ≤ lH ∧ SciHi.MemUpper lH g.head.cntUpSci ∧
        S_up.l1 ≤ lH * (binRosserSupportCount false kDp (gridBinsSpec g.step m N) : ℝ)) ∧
      (∀ q : ℕ, q.Prime → 3 ≤ q → ¬ q ∣ N → Real.exp ((g.step : ℕ) : ℝ) < (q : ℝ) →
        0 ≤ S_up.mainNotDvd q ∧
        S_up.mainNotDvd q ≤
          sieveVolume N Z * (if (q : ℝ) ≤ Z then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1) *
            (1 + (gapHi : ℝ) / (SCALE : ℝ))) := by
  intro Z P_all gapHi
  have hS := SCALE_real_pos
  have hg_parts := hg
  unfold checkSingleCoarseGrid at hg_parts
  simp only [Bool.and_eq_true, beq_iff_eq] at hg_parts
  rcases hg_parts with ⟨⟨⟨⟨hstep_ok, hhead_eq⟩, _⟩, _⟩, _⟩
  have hstep_ge2 : 2 ≤ g.step := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hstep_ok; omega
  have hhd := computeOctaveHead_sound hGRH hprimes hstep_ok N
  rw [← hhead_eq] at hhd
  have hVH_pos : 0 < ∏ p ∈ headPrimes g.step N, (1 - totientInv p) := Finset.prod_pos fun p hp => by
    simp only [headPrimes, allOddSievePrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact sub_pos.mpr (totientInv_prime_bounds hp.2.1 (by omega)).2
  have hH_surv_all : (g.head.survLo : ℝ) / (SCALE : ℝ) ≤ ∏ p ∈ headPrimes g.step N, (1 - totientInv p) := by
    by_cases hp : 0 < g.head.survLo
    · exact (hhd.2.2.2 hp).1
    · have h0 : g.head.survLo = 0 := by have := hhd.1; omega
      rw [h0, Int.cast_zero, zero_div]; exact hVH_pos.le
  have hrg := PackedCoarse.gapSnapValid_sound hGRH hprimes hg hgW hgSW hVH_pos hhd.1 hH_surv_all N hm_le hm60 hgap
  have hhd_surv_pos : 0 < g.head.survLo := hrg.2.1 hvol_pos
  obtain ⟨hH_surv, H_up, H_lo, H_diff, hH_pr1, hH_pr2, hH_pr3, hH_ev, hH_dm,
    hH_m1, hH_m2, hH_m3, hH_m4, hH_cu, _, _, hH_ml1, _, _, hH_sqf, hH_wt⟩ := hhd.2.2.2 hhd_surv_pos
  have hvol_le : (vol : ℝ) / (SCALE : ℝ) ≤ sieveVolume N Z := by
    rw [sieveVolume_eq_head_mul_gridBins heven hstep_ge2 hm1]
    exact hrg.2.2.1 hvol_pos
  have hg0_nn := hrg.2.2.2.1
  have hg0_gap := hrg.2.2.2.2.2.1
  have hgs := gridBinsSpec_valid hstep_ge2 m N
  set T_up := FinDivSieve.ofBinRosser N (gridBinsSpec g.step m N) hgs.1
    (fun b hb p hp => ⟨(hgs.2.1 b hb p hp).1, (hgs.2.1 b hb p hp).2.1⟩) false kDp
  have hdisj := headPrimes_disjoint_gridBins hstep_ge2 m N
  have hP_eq : P_all = headPrimes g.step N ∪ (gridBinsSpec g.step m N).foldr (fun b acc => b.1 ∪ acc) ∅ :=
    allOddSievePrimes_eq_head_union_gridBins hstep_ge2 hm1 N
  have hVT_pos : 0 < binSieveVol totientInv (gridBinsSpec g.step m N) := binSieveVol_pos fun b hb p hp =>
    (totientInv_prime_bounds (FinDivSieve.validBinSpecs_prime_hs hgs.1 hb hp) (hgs.2.1 b hb p hp).1).2
  have hT_ml : T_up.1.maxLog ((kDp * g.step : ℕ) : ℝ) :=
    T_up.2.2.2.2.2.2.2.1 g.step (Or.inl rfl) fun b hb p hp => by
      have hfl := (hgs.2.1 b hb p hp).2.2.2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        have := (hgs.2.1 b hb p hp).1; exact_mod_cast (by omega : 0 < p)
      rw [Real.log_le_iff_le_exp hp_pos]
      exact (Nat.cast_le.mpr hfl).trans (Nat.floor_le (Real.exp_pos _).le)
  have hgapHi_nn : 0 ≤ gapHi := by
    have h1 := self_le_ceilDiv_mul (g.head.gapUpHi * PackedCoarse.decodeGapSlot gW gS g0 kDp) SCALE_pos
    have h2 := mul_nonneg hhd.2.1 (hg0_nn kDp)
    have h3 : 0 ≤ ceilDiv (g.head.gapUpHi * PackedCoarse.decodeGapSlot gW gS g0 kDp) SCALE := by
      have hS0 := SCALE_pos; nlinarith
    have h4 := hhd.2.1
    have h5 := hg0_nn kDp
    dsimp [gapHi, headCombineUpGap]; omega
  refine ⟨hvol_le, hgapHi_nn, H_up.mulDisjoint T_up.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP_eq]; exact FinDivSieve.primesIn_mulDisjoint hH_pr1 T_up.2.2.2.2.1
  · exact FinDivSieve.sqfreeSupp_mulDisjoint hH_pr1 T_up.2.2.2.2.1 hdisj hH_sqf T_up.2.2.2.2.2.1
  · exact FinDivSieve.wtAbsLeOne_mulDisjoint hH_pr1 T_up.2.2.2.2.1 hdisj hH_wt T_up.2.2.2.2.2.2.1
  · have hml := FinDivSieve.maxLog_mulDisjoint hH_ml1 hT_ml
    refine FinDivSieve.maxLog_mono hml (le_of_eq ?_); push_cast; ring
  · intro n
    rw [FinDivSieve.eval_mulDisjoint hH_pr1 T_up.2.2.2.2.1 hdisj n, T_up.2.1 n]
    have hI_eq : (if ∀ p ∈ P_all, ¬ p ∣ n then (1 : ℝ) else 0) =
        (if ∀ p ∈ headPrimes g.step N, ¬ p ∣ n then (1 : ℝ) else 0) *
        (if ∀ b ∈ gridBinsSpec g.step m N, ∀ p ∈ b.1, ¬ p ∣ n then (1 : ℝ) else 0) := by
      have hiff : (∀ p ∈ P_all, ¬ p ∣ n) ↔
          (∀ p ∈ headPrimes g.step N, ¬ p ∣ n) ∧ (∀ b ∈ gridBinsSpec g.step m N, ∀ p ∈ b.1, ¬ p ∣ n) := by
        rw [hP_eq]; simp only [Finset.mem_union, FinDivSieve.mem_foldr_union_iff]
        exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun b hb p hp => h p (Or.inr ⟨b, hb, hp⟩)⟩,
          fun ⟨h1, h2⟩ p hp => by rcases hp with hp | ⟨b, hb, hp⟩; exact h1 p hp; exact h2 b hb p hp⟩
      have hbool : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
          (if P ∧ Q then (1 : ℝ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
        intro P Q _ _; by_cases h1 : P <;> by_cases h2 : Q <;> simp [h1, h2]
      rw [if_congr hiff rfl rfl, hbool]
    rw [hI_eq]
    have hT_ge := (binRosser_sandwich (gridBinsSpec g.step m N) hgs.1 n).1 kDp
    have hIH_nn : 0 ≤ (if ∀ p ∈ headPrimes g.step N, ¬ p ∣ n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hIT_nn : 0 ≤ (if ∀ b ∈ gridBinsSpec g.step m N, ∀ p ∈ b.1, ¬ p ∣ n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    exact mul_le_mul (hH_ev n).2.1 hT_ge hIT_nn (hIH_nn.trans (hH_ev n).2.1)
  · rw [FinDivSieve.main_mulDisjoint hH_pr1 T_up.2.2.2.2.1 hdisj, T_up.2.2.1,
      sieveVolume_eq_head_mul_gridBins heven hstep_ge2 hm1]
    set VH := ∏ p ∈ headPrimes g.step N, (1 - totientInv p)
    set VT := binSieveVol totientInv (gridBinsSpec g.step m N)
    have hH_le : H_up.main ≤ VH * (1 + (g.head.gapUpHi : ℝ) / (SCALE : ℝ)) := by
      have h1 := (div_le_iff₀ hVH_pos).mp hH_m2; linarith
    have hT_le : binRosserDivisorSum totientInv false kDp (gridBinsSpec g.step m N) ≤
        VT * (1 + (PackedCoarse.decodeGapSlot gW gS g0 kDp : ℝ) / (SCALE : ℝ)) := by
      have h1 := (div_le_iff₀ hVT_pos).mp (hg0_gap kDp hk); linarith
    have hT_nn : 0 ≤ binRosserDivisorSum totientInv false kDp (gridBinsSpec g.step m N) :=
      hVT_pos.le.trans (binRosserDivisorSum_sandwich_vol (gridBinsSpec g.step m N) hgs.1
        (fun b hb p hp => (hgs.2.1 b hb p hp).1) kDp).2
    have hmul := mul_le_mul hH_le hT_le hT_nn (mul_nonneg hVH_pos.le (by
      have := div_nonneg (by exact_mod_cast hhd.2.1 : (0 : ℝ) ≤ (g.head.gapUpHi : ℝ)) hS.le; linarith))
    have hprod_le : ((g.head.gapUpHi : ℝ) / (SCALE : ℝ)) * ((PackedCoarse.decodeGapSlot gW gS g0 kDp : ℝ) / (SCALE : ℝ)) ≤
        (ceilDiv (g.head.gapUpHi * PackedCoarse.decodeGapSlot gW gS g0 kDp) SCALE : ℝ) / (SCALE : ℝ) := by
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (g.head.gapUpHi * PackedCoarse.decodeGapSlot gW gS g0 kDp) SCALE_pos) hS.le
      have hrew : ((g.head.gapUpHi : ℝ) / (SCALE : ℝ)) * ((PackedCoarse.decodeGapSlot gW gS g0 kDp : ℝ) / (SCALE : ℝ)) =
          ((g.head.gapUpHi * PackedCoarse.decodeGapSlot gW gS g0 kDp : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
      exact hrew.le.trans hcd
    have hgap_cast : 1 + (gapHi : ℝ) / (SCALE : ℝ) =
        1 + (g.head.gapUpHi : ℝ) / (SCALE : ℝ) + (PackedCoarse.decodeGapSlot gW gS g0 kDp : ℝ) / (SCALE : ℝ) +
        (ceilDiv (g.head.gapUpHi * PackedCoarse.decodeGapSlot gW gS g0 kDp) SCALE : ℝ) / (SCALE : ℝ) := by
      dsimp [gapHi, headCombineUpGap]; push_cast; ring
    have hfac : (1 + (g.head.gapUpHi : ℝ) / (SCALE : ℝ)) * (1 + (PackedCoarse.decodeGapSlot gW gS g0 kDp : ℝ) / (SCALE : ℝ)) ≤
        1 + (gapHi : ℝ) / (SCALE : ℝ) := by rw [hgap_cast]; linarith
    calc H_up.main * binRosserDivisorSum totientInv false kDp (gridBinsSpec g.step m N)
        ≤ (VH * (1 + (g.head.gapUpHi : ℝ) / (SCALE : ℝ))) * (VT * (1 + (PackedCoarse.decodeGapSlot gW gS g0 kDp : ℝ) / (SCALE : ℝ))) := hmul
      _ = (VH * VT) * ((1 + (g.head.gapUpHi : ℝ) / (SCALE : ℝ)) * (1 + (PackedCoarse.decodeGapSlot gW gS g0 kDp : ℝ) / (SCALE : ℝ))) := by ring
      _ ≤ (VH * VT) * (1 + (gapHi : ℝ) / (SCALE : ℝ)) :=
          mul_le_mul_of_nonneg_left hfac (mul_nonneg hVH_pos.le hVT_pos.le)
  · exact ⟨H_up.l1, FinDivSieve.l1_nonneg H_up, hH_cu,
      (FinDivSieve.l1_mulDisjoint_le H_up T_up.1).trans
        (mul_le_mul_of_nonneg_left T_up.2.2.2.1 (FinDivSieve.l1_nonneg H_up))⟩
  · intro q hq hq3 hq_nd hq_gt
    rw [FinDivSieve.mainNotDvd_mulDisjoint hH_pr1 T_up.2.2.2.2.1 hdisj hq, T_up.2.2.2.2.2.2.2.2 q hq]
    have hcut_le_step : gridHeadCutoff g.step ≤ g.step := by unfold gridHeadCutoff; split_ifs <;> omega
    have hq_not_head : q ∉ headPrimes g.step N := by
      intro hmem
      simp only [headPrimes, allOddSievePrimes, Finset.mem_filter, Finset.mem_Ioc] at hmem
      have h1 : (q : ℝ) ≤ Real.exp ((gridHeadCutoff g.step : ℕ) : ℝ) :=
        (Nat.cast_le.mpr hmem.1.2).trans (Nat.floor_le (Real.exp_pos _).le)
      have h2 : Real.exp ((gridHeadCutoff g.step : ℕ) : ℝ) ≤ Real.exp ((g.step : ℕ) : ℝ) :=
        Real.exp_le_exp.mpr (by exact_mod_cast hcut_le_step)
      linarith
    rw [FinDivSieve.mainNotDvd_eq_main_of_not_mem hH_pr1 hq hq_not_head]
    have hbins_map : (gridBinsSpec g.step m N).map (fun b => (b.1.erase q, b.2)) = gridBinsSpec g.step m (N * q) := by
      have haux : ∀ k : ℕ, (gridBinsSpec g.step k N).map (fun b => (b.1.erase q, b.2)) = gridBinsSpec g.step k (N * q) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [gridBinsSpec, List.map_cons, List.cons.injEq, Prod.mk.injEq, and_true]
          refine ⟨?_, ihk⟩
          ext p
          simp only [gridBinPrimes, Finset.mem_erase, Finset.mem_filter]
          constructor
          · rintro ⟨hpq, hpB, hpN⟩
            refine ⟨hpB, fun hdvd => ?_⟩
            rcases (Finset.mem_filter.mp hpB).2.1.dvd_mul.mp hdvd with h1 | h2
            · exact hpN h1
            · exact hpq ((Nat.prime_dvd_prime_iff_eq (Finset.mem_filter.mp hpB).2.1 hq).mp h2)
          · rintro ⟨hpB, hpNq⟩
            refine ⟨fun hpq => hpNq (hpq ▸ dvd_mul_left q N), hpB, fun h1 => hpNq (dvd_mul_of_dvd_left h1 q)⟩
      exact haux m
    rw [hbins_map]
    have hhead_eq_q : headPrimes g.step (N * q) = headPrimes g.step N := by
      ext p
      simp only [headPrimes, allOddSievePrimes, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨hI, hpr, hnd⟩; exact ⟨hI, hpr, fun h => hnd (dvd_mul_of_dvd_left h q)⟩
      · rintro ⟨hI, hpr, hnd⟩
        refine ⟨hI, hpr, fun hd => ?_⟩
        rcases hpr.dvd_mul.mp hd with h1 | h2
        · exact hnd h1
        · have hpq := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h2
          subst hpq
          exact hq_not_head (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hI, hpr, hnd⟩)
    have hgs_q := gridBinsSpec_valid hstep_ge2 m (N * q)
    have hVTq_pos : 0 < binSieveVol totientInv (gridBinsSpec g.step m (N * q)) := binSieveVol_pos fun b hb p hp =>
      (totientInv_prime_bounds (FinDivSieve.validBinSpecs_prime_hs hgs_q.1 hb hp) (hgs_q.2.1 b hb p hp).1).2
    have hTq_nn : 0 ≤ binRosserDivisorSum totientInv false kDp (gridBinsSpec g.step m (N * q)) :=
      hVTq_pos.le.trans (binRosserDivisorSum_sandwich_vol (gridBinsSpec g.step m (N * q)) hgs_q.1
        (fun b hb p hp => (hgs_q.2.1 b hb p hp).1) kDp).2
    have hH_nn : 0 ≤ H_up.main := hVH_pos.le.trans hH_m1
    refine ⟨mul_nonneg hH_nn hTq_nn, ?_⟩
    have hrg_q := PackedCoarse.gapSnapValid_sound hGRH hprimes hg hgW hgSW hVH_pos hhd.1 hH_surv (N * q) hm_le hm60 hgap
    have hg0_gap_q := hrg_q.2.2.2.2.2.1
    set VH := ∏ p ∈ headPrimes g.step N, (1 - totientInv p)
    set VTq := binSieveVol totientInv (gridBinsSpec g.step m (N * q))
    have hH_le : H_up.main ≤ VH * (1 + (g.head.gapUpHi : ℝ) / (SCALE : ℝ)) := by
      have h1 := (div_le_iff₀ hVH_pos).mp hH_m2; linarith
    have hTq_le : binRosserDivisorSum totientInv false kDp (gridBinsSpec g.step m (N * q)) ≤
        VTq * (1 + (PackedCoarse.decodeGapSlot gW gS g0 kDp : ℝ) / (SCALE : ℝ)) := by
      have h1 := (div_le_iff₀ hVTq_pos).mp (hg0_gap_q kDp hk); linarith
    have hmul := mul_le_mul hH_le hTq_le hTq_nn (mul_nonneg hVH_pos.le (by
      have := div_nonneg (by exact_mod_cast hhd.2.1 : (0 : ℝ) ≤ (g.head.gapUpHi : ℝ)) hS.le; linarith))
    have hprod_le : ((g.head.gapUpHi : ℝ) / (SCALE : ℝ)) * ((PackedCoarse.decodeGapSlot gW gS g0 kDp : ℝ) / (SCALE : ℝ)) ≤
        (ceilDiv (g.head.gapUpHi * PackedCoarse.decodeGapSlot gW gS g0 kDp) SCALE : ℝ) / (SCALE : ℝ) := by
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (g.head.gapUpHi * PackedCoarse.decodeGapSlot gW gS g0 kDp) SCALE_pos) hS.le
      have hrew : ((g.head.gapUpHi : ℝ) / (SCALE : ℝ)) * ((PackedCoarse.decodeGapSlot gW gS g0 kDp : ℝ) / (SCALE : ℝ)) =
          ((g.head.gapUpHi * PackedCoarse.decodeGapSlot gW gS g0 kDp : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
      exact hrew.le.trans hcd
    have hgap_cast : 1 + (gapHi : ℝ) / (SCALE : ℝ) =
        1 + (g.head.gapUpHi : ℝ) / (SCALE : ℝ) + (PackedCoarse.decodeGapSlot gW gS g0 kDp : ℝ) / (SCALE : ℝ) +
        (ceilDiv (g.head.gapUpHi * PackedCoarse.decodeGapSlot gW gS g0 kDp) SCALE : ℝ) / (SCALE : ℝ) := by
      dsimp [gapHi, headCombineUpGap]; push_cast; ring
    have hfac : (1 + (g.head.gapUpHi : ℝ) / (SCALE : ℝ)) * (1 + (PackedCoarse.decodeGapSlot gW gS g0 kDp : ℝ) / (SCALE : ℝ)) ≤
        1 + (gapHi : ℝ) / (SCALE : ℝ) := by rw [hgap_cast]; linarith
    have hvolNq : VH * VTq = sieveVolume (N * q) Z := by
      rw [sieveVolume_eq_head_mul_gridBins (heven.mul_right q) hstep_ge2 hm1, hhead_eq_q]
    have hvol_rel : sieveVolume (N * q) Z =
        sieveVolume N Z * (if (q : ℝ) ≤ Z then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1) := by
      rw [sieveVolume_eq_prod_allOddSievePrimes (heven.mul_right q) Z,
        sieveVolume_eq_prod_allOddSievePrimes heven Z]
      have hset_er : allOddSievePrimes (N * q) Z = (allOddSievePrimes N Z).erase q := by
        ext p
        simp only [allOddSievePrimes, Finset.mem_erase, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨hI, hpr, hnd⟩
          exact ⟨fun hpq => hnd (hpq ▸ dvd_mul_left q N), hI, hpr, fun h => hnd (dvd_mul_of_dvd_left h q)⟩
        · rintro ⟨hpq, hI, hpr, hnd⟩
          refine ⟨hI, hpr, fun hd => ?_⟩
          rcases hpr.dvd_mul.mp hd with h1 | h2
          · exact hnd h1
          · exact hpq ((Nat.prime_dvd_prime_iff_eq hpr hq).mp h2)
      rw [hset_er]
      by_cases hqZ : (q : ℝ) ≤ Z
      · simp only [hqZ, ↓reduceIte]
        have hq_mem : q ∈ allOddSievePrimes N Z := by
          simp only [allOddSievePrimes, Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨by omega, Nat.le_floor hqZ⟩, hq, hq_nd⟩
        rw [← Finset.mul_prod_erase _ _ hq_mem]
        have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
        have h1m : 1 - totientInv q = ((q : ℝ) - 2) / ((q : ℝ) - 1) := by
          unfold totientInv; rw [Nat.totient_prime hq, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
          field_simp [(by linarith : (q : ℝ) - 1 ≠ 0)]; ring
        rw [h1m]; field_simp [(by linarith : (q : ℝ) - 1 ≠ 0), (by linarith : (q : ℝ) - 2 ≠ 0)]
      · simp only [hqZ, ↓reduceIte, mul_one]
        have hq_nmem : q ∉ allOddSievePrimes N Z := fun h => by
          simp only [allOddSievePrimes, Finset.mem_filter, Finset.mem_Ioc] at h
          exact hqZ ((Nat.cast_le.mpr h.1.2).trans (Nat.floor_le (Real.exp_pos _).le))
        rw [Finset.erase_eq_of_notMem hq_nmem]
    calc H_up.main * binRosserDivisorSum totientInv false kDp (gridBinsSpec g.step m (N * q))
        ≤ (VH * (1 + (g.head.gapUpHi : ℝ) / (SCALE : ℝ))) * (VTq * (1 + (PackedCoarse.decodeGapSlot gW gS g0 kDp : ℝ) / (SCALE : ℝ))) := hmul
      _ = (VH * VTq) * ((1 + (g.head.gapUpHi : ℝ) / (SCALE : ℝ)) * (1 + (PackedCoarse.decodeGapSlot gW gS g0 kDp : ℝ) / (SCALE : ℝ))) := by ring
      _ ≤ (VH * VTq) * (1 + (gapHi : ℝ) / (SCALE : ℝ)) :=
          mul_le_mul_of_nonneg_left hfac (mul_nonneg hVH_pos.le hVTq_pos.le)
      _ = sieveVolume N Z * (if (q : ℝ) ≤ Z then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1) * (1 + (gapHi : ℝ) / (SCALE : ℝ)) := by
          rw [hvolNq, hvol_rel]

theorem coarse_sieve_upper_of_snap
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    {sz gW gS cW cS cNum cDen m kDp : ℕ} {vol : ℤ} {g0 g1 c0 c1 : ℕ} {N : ℕ}
    (heven : Even N)
    (hgW : 1 ≤ gW) (hgSW : gS ≤ gW)
    (hcW : 1 ≤ cW) (hcSW : cS ≤ cW) (hcNum : 0 < cNum) (hcDen : 0 < cDen) (hsz65 : sz ≤ 65536)
    (hm1 : 1 ≤ m) (hm_le : m ≤ g.maxBin) (hm60 : m * g.step ≤ 60000)
    (hk : kDp < sz)
    (hgap : PackedCoarse.GapSnapValid primes g sz gW gS m (vol, g0, g1))
    (hvol_pos : 0 < vol)
    (hcnt : PackedCoarse.CntSnapValid g sz cW cS cNum cDen m (c0, c1)) :
    let Z := Real.exp ((m * g.step : ℕ) : ℝ)
    let P_all := allOddSievePrimes N Z
    let gapHi := headCombineUpGap g.head (PackedCoarse.decodeGapSlot gW gS g0 kDp)
    let cntSci := headCombineUpCnt g.head (PackedCoarse.decodeCntSlot cW cS cNum cDen c0 kDp)
    (vol : ℝ) / (SCALE : ℝ) ≤ sieveVolume N Z ∧
    0 ≤ gapHi ∧
    ∃ S_up : FinDivSieve N,
      S_up.primesIn P_all ∧
      S_up.sqfreeSupp ∧
      S_up.wtAbsLeOne ∧
      S_up.maxLog ((kDp * g.step + g.head.thetaCap : ℕ) : ℝ) ∧
      (∀ n, (if ∀ p ∈ P_all, ¬ p ∣ n then (1 : ℝ) else 0) ≤ S_up.eval n) ∧
      S_up.main ≤ sieveVolume N Z * (1 + (gapHi : ℝ) / (SCALE : ℝ)) ∧
      SciHi.MemUpper S_up.l1 cntSci := by
  obtain ⟨h1, h2, S, h3, h4, h5, h6, h7, h8, ⟨lH, hlH0, hlH_mem, hSl1⟩, _⟩ :=
    coarse_sieve_upper_with_q_of_snap hGRH hprimes hg heven hgW hgSW hm1 hm_le hm60 hk hgap hvol_pos
  have hrc := PackedCoarse.cntSnapValid_sound hGRH hprimes hg hcW hcSW hcNum hcDen hsz65 N hm_le hm60 hcnt
  have hmul := SciHi.mul_mem hlH0 (Nat.cast_nonneg _) hlH_mem (hrc.1 kDp hk)
  exact ⟨h1, h2, S, h3, h4, h5, h6, h7, h8, ⟨hmul.1, hSl1.trans hmul.2⟩⟩

theorem coarse_sieve_lower_of_snap
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    {sz gW gS cW cS cNum cDen m kDp : ℕ} {vol : ℤ} {g0 g1 c0 c1 : ℕ} {N : ℕ}
    (heven : Even N)
    (hgW : 1 ≤ gW) (hgSW : gS ≤ gW)
    (hcW : 1 ≤ cW) (hcSW : cS ≤ cW) (hcNum : 0 < cNum) (hcDen : 0 < cDen) (hsz65 : sz ≤ 65536)
    (hm1 : 1 ≤ m) (hm_le : m ≤ g.maxBin) (hm60 : m * g.step ≤ 60000)
    (hmk : m ≤ kDp) (hk : kDp < sz)
    (hgap : PackedCoarse.GapSnapValid primes g sz gW gS m (vol, g0, g1))
    (hvol_pos : 0 < vol)
    (hcnt : PackedCoarse.CntSnapValid g sz cW cS cNum cDen m (c0, c1)) :
    let Z := Real.exp ((m * g.step : ℕ) : ℝ)
    let P_all := allOddSievePrimes N Z
    let gapHi := headCombineLoGap g.head
      (PackedCoarse.decodeGapSlot gW gS g0 kDp) (PackedCoarse.decodeGapSlot gW gS g1 kDp)
    let cntSci := headCombineLoCnt g.head
      (PackedCoarse.decodeCntSlot cW cS cNum cDen c0 kDp)
      (PackedCoarse.decodeCntSlot cW cS cNum cDen c1 kDp)
    (vol : ℝ) / (SCALE : ℝ) ≤ sieveVolume N Z ∧
    ∃ S_lo : FinDivSieve N,
      S_lo.primesIn P_all ∧
      S_lo.maxLog ((kDp * g.step + g.head.thetaCap : ℕ) : ℝ) ∧
      (∀ n, S_lo.eval n ≤ (if ∀ p ∈ P_all, ¬ p ∣ n then (1 : ℝ) else 0)) ∧
      sieveVolume N Z * (1 - (gapHi : ℝ) / (SCALE : ℝ)) ≤ S_lo.main ∧
      SciHi.MemUpper S_lo.l1 cntSci := by
  intro Z P_all gapHi cntSci
  have hS := SCALE_real_pos
  have hg_parts := hg
  unfold checkSingleCoarseGrid at hg_parts
  simp only [Bool.and_eq_true, beq_iff_eq] at hg_parts
  rcases hg_parts with ⟨⟨⟨⟨hstep_ok, hhead_eq⟩, _⟩, _⟩, _⟩
  have hstep_ge2 : 2 ≤ g.step := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hstep_ok; omega
  have hhd := computeOctaveHead_sound hGRH hprimes hstep_ok N
  rw [← hhead_eq] at hhd
  have hVH_pos : 0 < ∏ p ∈ headPrimes g.step N, (1 - totientInv p) := Finset.prod_pos fun p hp => by
    simp only [headPrimes, allOddSievePrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact sub_pos.mpr (totientInv_prime_bounds hp.2.1 (by omega)).2
  have hH_surv_all : (g.head.survLo : ℝ) / (SCALE : ℝ) ≤ ∏ p ∈ headPrimes g.step N, (1 - totientInv p) := by
    by_cases hp : 0 < g.head.survLo
    · exact (hhd.2.2.2 hp).1
    · have h0 : g.head.survLo = 0 := by have := hhd.1; omega
      rw [h0, Int.cast_zero, zero_div]; exact hVH_pos.le
  have hrg := PackedCoarse.gapSnapValid_sound hGRH hprimes hg hgW hgSW hVH_pos hhd.1 hH_surv_all N hm_le hm60 hgap
  have hhd_surv_pos : 0 < g.head.survLo := hrg.2.1 hvol_pos
  obtain ⟨_, H_up, H_lo, H_diff, hH_pr1, hH_pr2, hH_pr3, hH_ev, hH_dm,
    hH_m1, hH_m2, hH_m3, hH_m4, hH_cu, _, hH_cd, hH_ml1, hH_ml2, hH_ml3, hH_sqf, hH_wt⟩ := hhd.2.2.2 hhd_surv_pos
  have hrc := PackedCoarse.cntSnapValid_sound hGRH hprimes hg hcW hcSW hcNum hcDen hsz65 N hm_le hm60 hcnt
  have hvol_le : (vol : ℝ) / (SCALE : ℝ) ≤ sieveVolume N Z := by
    rw [sieveVolume_eq_head_mul_gridBins heven hstep_ge2 hm1]
    exact hrg.2.2.1 hvol_pos
  have hg0_nn := hrg.2.2.2.1
  have hg1_nn := hrg.2.2.2.2.1
  have hg0_gap := hrg.2.2.2.2.2.1
  have hg1_gap := hrg.2.2.2.2.2.2
  have hgs := gridBinsSpec_valid hstep_ge2 m N
  have hall_le_k : ∀ b ∈ gridBinsSpec g.step m N, b.2.1 ≤ kDp := fun b hb =>
    (hgs.2.2 b hb).trans hmk
  set T_up := FinDivSieve.ofBinRosser N (gridBinsSpec g.step m N) hgs.1
    (fun b hb p hp => ⟨(hgs.2.1 b hb p hp).1, (hgs.2.1 b hb p hp).2.1⟩) false kDp
  set T_lo := FinDivSieve.ofBinRosser N (gridBinsSpec g.step m N) hgs.1
    (fun b hb p hp => ⟨(hgs.2.1 b hb p hp).1, (hgs.2.1 b hb p hp).2.1⟩) true kDp
  set P_T := (gridBinsSpec g.step m N).foldr (fun b acc => b.1 ∪ acc) ∅
  have hdisj := headPrimes_disjoint_gridBins hstep_ge2 m N
  have hP_eq : P_all = headPrimes g.step N ∪ P_T :=
    allOddSievePrimes_eq_head_union_gridBins hstep_ge2 hm1 N
  have hP_H_info : ∀ p ∈ headPrimes g.step N, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N := fun p hp => by
    simp only [headPrimes, allOddSievePrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact ⟨hp.2.1, by omega, hp.2.2⟩
  have hP_T_info : ∀ p ∈ P_T, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N := fun p hp => by
    rcases FinDivSieve.mem_foldr_union_iff.mp hp with ⟨b, hb, hpb⟩
    exact ⟨FinDivSieve.validBinSpecs_prime_hs hgs.1 hb hpb, (hgs.2.1 b hb p hpb).1, (hgs.2.1 b hb p hpb).2.1⟩
  have hVT_eq : ∏ p ∈ P_T, (1 - totientInv p) = binSieveVol totientInv (gridBinsSpec g.step m N) :=
    prod_foldr_eq_binSieveVol hgs.1
  have hT_log : ∀ b ∈ gridBinsSpec g.step m N, ∀ p ∈ b.1, Real.log (p : ℝ) ≤ ((b.2.1 * g.step : ℕ) : ℝ) := by
    intro b hb p hp
    have hfl := (hgs.2.1 b hb p hp).2.2.2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      have := (hgs.2.1 b hb p hp).1; exact_mod_cast (by omega : 0 < p)
    rw [Real.log_le_iff_le_exp hp_pos]
    exact (Nat.cast_le.mpr hfl).trans (Nat.floor_le (Real.exp_pos _).le)
  have hT_ml1 : T_up.1.maxLog ((kDp * g.step : ℕ) : ℝ) := T_up.2.2.2.2.2.2.2.1 g.step (Or.inl rfl) hT_log
  have hT_ml2 : T_lo.1.maxLog ((kDp * g.step : ℕ) : ℝ) := T_lo.2.2.2.2.2.2.2.1 g.step (Or.inr hall_le_k) hT_log
  have hT_ev : ∀ n, T_lo.1.eval n ≤ (if ∀ p ∈ P_T, ¬ p ∣ n then 1 else 0) ∧
      (if ∀ p ∈ P_T, ¬ p ∣ n then 1 else 0) ≤ T_up.1.eval n ∧
      (T_up.1.sub T_lo.1).eval n = T_up.1.eval n - T_lo.1.eval n := fun n => by
    have hiff : (∀ p ∈ P_T, ¬ p ∣ n) ↔ ∀ b ∈ gridBinsSpec g.step m N, ∀ p ∈ b.1, ¬ p ∣ n := by
      simp only [P_T, FinDivSieve.mem_foldr_union_iff]
      exact ⟨fun h b hb p hp => h p ⟨b, hb, hp⟩, fun h p ⟨b, hb, hp⟩ => h b hb p hp⟩
    refine ⟨?_, ?_, FinDivSieve.eval_sub T_up.1 T_lo.1 n⟩
    · rw [T_lo.2.1 n, if_congr hiff rfl rfl]
      exact (binRosser_sandwich (gridBinsSpec g.step m N) hgs.1 n).2 kDp hall_le_k
    · rw [T_up.2.1 n, if_congr hiff rfl rfl]
      exact (binRosser_sandwich (gridBinsSpec g.step m N) hgs.1 n).1 kDp
  have hT_main_sign : binSieveVol totientInv (gridBinsSpec g.step m N) ≤ T_up.1.main ∧
      T_lo.1.main ≤ binSieveVol totientInv (gridBinsSpec g.step m N) := by
    rw [T_up.2.2.1, T_lo.2.2.1]
    have hs := binRosserDivisorSum_sandwich_vol (gridBinsSpec g.step m N) hgs.1
      (fun b hb p hp => (hgs.2.1 b hb p hp).1) kDp
    exact ⟨hs.2, hs.1⟩
  have hcomb := product_combine_triples hP_H_info hP_T_info hdisj
    ⟨hH_pr1, hH_pr2, hH_pr3⟩
    ⟨T_up.2.2.2.2.1, T_lo.2.2.2.2.1, FinDivSieve.primesIn_mono (FinDivSieve.primesIn_sub T_up.2.2.2.2.1 T_lo.2.2.2.2.1) (by simp)⟩
    hH_ev hT_ev hH_dm (FinDivSieve.main_sub T_up.1 T_lo.1)
    hhd.2.1 hhd.2.2.1 (hg0_nn kDp) (hg1_nn kDp)
    ⟨hH_m1, hH_m2, hH_m3, hH_m4⟩
    ⟨hVT_eq.symm ▸ hT_main_sign.1, by rw [hVT_eq, T_up.2.2.1]; exact hg0_gap kDp hk,
     hVT_eq.symm ▸ hT_main_sign.2, by rw [hVT_eq, T_lo.2.2.1]; exact hg1_gap kDp hk hall_le_k⟩
    ⟨hH_ml1, hH_ml2, hH_ml3⟩ ⟨hT_ml1, hT_ml2, by simpa using FinDivSieve.maxLog_sub hT_ml1 hT_ml2⟩
    ⟨hH_sqf, hH_wt⟩ ⟨T_up.2.2.2.2.2.1, T_up.2.2.2.2.2.2.1⟩
  set S_lo := (H_up.mulDisjoint T_lo.1).sub (H_diff.mulDisjoint T_up.1)
  have hV_eq : ∏ p ∈ headPrimes g.step N ∪ P_T, (1 - totientInv p) = sieveVolume N Z := by
    rw [Finset.prod_union hdisj, hVT_eq, sieveVolume_eq_head_mul_gridBins heven hstep_ge2 hm1]
  have hV_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hT_cnt_u := hrc.1 kDp hk
  have hT_cnt_l := hrc.2 kDp hk hall_le_k
  have hSl1 := SciHi.add_mem (mul_nonneg (FinDivSieve.l1_nonneg H_diff) (FinDivSieve.l1_nonneg T_up.1))
    (mul_nonneg (FinDivSieve.l1_nonneg H_up) (FinDivSieve.l1_nonneg T_lo.1))
    (SciHi.mul_mem (FinDivSieve.l1_nonneg H_diff) (FinDivSieve.l1_nonneg T_up.1) hH_cd ⟨hT_cnt_u.1, T_up.2.2.2.1.trans hT_cnt_u.2⟩)
    (SciHi.mul_mem (FinDivSieve.l1_nonneg H_up) (FinDivSieve.l1_nonneg T_lo.1) hH_cu ⟨hT_cnt_l.1, T_lo.2.2.2.1.trans hT_cnt_l.2⟩)
  refine ⟨hvol_le, S_lo, hP_eq ▸ hcomb.1.2.1, ?_, fun n => hP_eq ▸ (hcomb.2.1 n).1, ?_, ?_⟩
  · refine FinDivSieve.maxLog_mono hcomb.2.2.2.2.2.2.1.2.1 (le_of_eq ?_); push_cast; ring
  · have hgap_bd := hcomb.2.2.2.2.1.2.2.2
    rw [hV_eq] at hgap_bd
    have h1 := (div_le_iff₀ hV_pos).mp hgap_bd
    dsimp [gapHi, headCombineLoGap]
    linarith
  · exact ⟨hSl1.1, (hcomb.2.2.2.2.2.1.2.1.trans (by rw [add_comm])).trans hSl1.2⟩

theorem coarse_sieve_switched_of_snap
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    {sz gW gS cutDp swDp : ℕ} {volCut : ℤ} {gCut0 gCut1 : ℕ} {N : ℕ}
    (heven : Even N) (hgW : 1 ≤ gW) (hgSW : gS ≤ gW)
    (hcut1 : 1 ≤ cutDp) (hcut_le : cutDp ≤ g.maxBin) (hcut60 : cutDp * g.step ≤ 60000)
    (hsw : swDp < sz)
    (hgap : PackedCoarse.GapSnapValid primes g sz gW gS cutDp (volCut, gCut0, gCut1))
    (hvol_pos : 0 < volCut)
    (hmaxLog_le : swDp * g.step + g.head.thetaCap ≤ 65536) :
    let Zc := Real.exp ((cutDp * g.step : ℕ) : ℝ)
    let P_cut := allOddSievePrimes N Zc
    let gapHi := headCombineUpGap g.head (PackedCoarse.decodeGapSlot gW gS gCut0 swDp)
    let maxLogD := swDp * g.step + g.head.thetaCap
    let maxLogS := SciHi.ofNat maxLogD
    let oneS : SciHi := ⟨SCALE, -10⟩
    let c0Exp := expSciHiRat (maxLogD : ℤ) 1
    let l0Exp := c0Exp.mul maxLogS
    let c1Exp := oneS.divPosLo volCut
    let l1Exp := c1Exp.mul maxLogS
    let chExp := c1Exp.mul (expSciHiRat (maxLogD : ℤ) 2)
    let lhExp := chExp.mul maxLogS
    (volCut : ℝ) / (SCALE : ℝ) ≤ sieveVolume N Zc ∧
    0 ≤ gapHi ∧
    ∃ S_sw : FinDivSieve N,
      S_sw.primesIn P_cut ∧
      S_sw.sqfreeSupp ∧
      S_sw.wtAbsLeOne ∧
      S_sw.maxLog (maxLogD : ℝ) ∧
      (∀ n, (if ∀ p ∈ P_cut, ¬ p ∣ n then (1 : ℝ) else 0) ≤ S_sw.eval n) ∧
      S_sw.main ≤ sieveVolume N Zc * (1 + (gapHi : ℝ) / (SCALE : ℝ)) ∧
      SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d|) c0Exp ∧
      SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| * Real.log (d : ℝ)) l0Exp ∧
      SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ)) chExp ∧
      SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ) * Real.log (d : ℝ)) lhExp ∧
      SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ)) c1Exp ∧
      SciHi.MemUpper (∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ) * Real.log (d : ℝ)) l1Exp ∧
      (∀ q : ℕ, q.Prime → 3 ≤ q → ¬ q ∣ N → Real.exp ((g.step : ℕ) : ℝ) < (q : ℝ) →
        0 ≤ S_sw.mainNotDvd q ∧
        S_sw.mainNotDvd q ≤
          sieveVolume N Zc * (if (q : ℝ) ≤ Zc then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1) *
            (1 + (gapHi : ℝ) / (SCALE : ℝ))) := by
  intro Zc P_cut gapHi maxLogD maxLogS oneS c0Exp l0Exp c1Exp l1Exp chExp lhExp
  obtain ⟨hvol_le, hgap_nn, S_sw, hpr, hsqf, hwt, hml, hev, hmain, _, hq_mnd⟩ :=
    coarse_sieve_upper_with_q_of_snap hGRH hprimes hg heven hgW hgSW hcut1 hcut_le hcut60 hsw hgap hvol_pos
  have hS := SCALE_real_pos
  have hc0_mem : SciHi.MemUpper (Real.exp (maxLogD : ℝ)) c0Exp := by
    have h := expSciHiRat_mem (num := (maxLogD : ℤ)) (den := 1) (by decide)
      (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega)
    simpa [c0Exp] using h
  have hexpHalf_mem : SciHi.MemUpper (Real.exp ((maxLogD : ℝ) / 2)) (expSciHiRat (maxLogD : ℤ) 2) := by
    have h := expSciHiRat_mem (num := (maxLogD : ℤ)) (den := 2) (by decide)
      (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega)
    simpa using h
  have hml_mem : SciHi.MemUpper (maxLogD : ℝ) maxLogS := SciHi.ofNat_mem maxLogD
  have hc1_mem : SciHi.MemUpper ((sieveVolume N Zc)⁻¹) c1Exp := by
    have hdiv := SciHi.divPosLo_mem zero_le_one hvol_pos hvol_le sciHi_one_mem
    simpa only [c1Exp, one_div] using hdiv

  have hsum0_le : ∑ d ∈ S_sw.supp, |S_sw.wt d| ≤ Real.exp (maxLogD : ℝ) := by
    have hsub : S_sw.supp ⊆ Finset.Icc 1 (Nat.floor (Real.exp (maxLogD : ℝ))) := fun d hd => by
      rw [Finset.mem_Icc]
      refine ⟨S_sw.hpos d hd, Nat.le_floor ?_⟩
      exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (S_sw.hpos d hd))).mp (hml d hd)
    calc ∑ d ∈ S_sw.supp, |S_sw.wt d|
        ≤ ∑ _d ∈ S_sw.supp, (1 : ℝ) := Finset.sum_le_sum fun d hd => hwt d hd
      _ = (S_sw.supp.card : ℝ) := by simp
      _ ≤ ((Finset.Icc 1 (Nat.floor (Real.exp (maxLogD : ℝ)))).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (Nat.floor (Real.exp (maxLogD : ℝ)) : ℝ) := by simp
      _ ≤ Real.exp (maxLogD : ℝ) := Nat.floor_le (Real.exp_pos _).le

  have hsum1_le : ∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ) ≤ (sieveVolume N Zc)⁻¹ := by
    rw [sieveVolume_eq_prod_allOddSievePrimes heven Zc]
    exact sum_abs_wt_div_le_inv_vol (fun p hp => by
      simp only [allOddSievePrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
      exact ⟨hp.2.1, by omega⟩) hpr hsqf hwt

  have hsumh_le : ∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ) ≤
      (sieveVolume N Zc)⁻¹ * Real.exp ((maxLogD : ℝ) / 2) := by
    have hpt : ∀ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ) ≤
        (|S_sw.wt d| / (d : ℝ)) * Real.exp ((maxLogD : ℝ) / 2) := fun d hd => by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (S_sw.hpos d hd)
      have hsq_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
      have hd_le : (d : ℝ) ≤ Real.exp (maxLogD : ℝ) :=
        (Real.log_le_iff_le_exp hd_pos).mp (hml d hd)
      have hsq_le : Real.sqrt (d : ℝ) ≤ Real.exp ((maxLogD : ℝ) / 2) := by
        calc Real.sqrt (d : ℝ) ≤ Real.sqrt (Real.exp (maxLogD : ℝ)) := Real.sqrt_le_sqrt hd_le
          _ = Real.exp ((maxLogD : ℝ) / 2) := by rw [← Real.exp_half]
      have hid : |S_sw.wt d| / Real.sqrt (d : ℝ) = (|S_sw.wt d| / (d : ℝ)) * Real.sqrt (d : ℝ) := by
        field_simp [hd_pos.ne', hsq_pos.ne']; rw [Real.sq_sqrt hd_pos.le]
      rw [hid]
      exact mul_le_mul_of_nonneg_left hsq_le (div_nonneg (abs_nonneg _) hd_pos.le)
    calc ∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ)
        ≤ ∑ d ∈ S_sw.supp, (|S_sw.wt d| / (d : ℝ)) * Real.exp ((maxLogD : ℝ) / 2) := Finset.sum_le_sum hpt
      _ = (∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ)) * Real.exp ((maxLogD : ℝ) / 2) := by rw [← Finset.sum_mul]
      _ ≤ (sieveVolume N Zc)⁻¹ * Real.exp ((maxLogD : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hsum1_le (Real.exp_pos _).le

  have hlog_mul : ∀ (w : ℕ → ℝ), (∀ d ∈ S_sw.supp, 0 ≤ w d) →
      ∑ d ∈ S_sw.supp, w d * Real.log (d : ℝ) ≤ (∑ d ∈ S_sw.supp, w d) * (maxLogD : ℝ) := fun w hw => by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hml d hd) (hw d hd)
  have hch_mem : SciHi.MemUpper ((sieveVolume N Zc)⁻¹ * Real.exp ((maxLogD : ℝ) / 2)) chExp :=
    SciHi.mul_mem (inv_nonneg.mpr (sieveVolume_pos_of_even heven Zc).le) (Real.exp_pos _).le hc1_mem hexpHalf_mem
  have hl0_mem := SciHi.mul_mem (Real.exp_pos _).le (Nat.cast_nonneg _) hc0_mem hml_mem
  have hlh_mem := SciHi.mul_mem (mul_nonneg (inv_nonneg.mpr (sieveVolume_pos_of_even heven Zc).le) (Real.exp_pos _).le)
    (Nat.cast_nonneg _) hch_mem hml_mem
  have hl1_mem := SciHi.mul_mem (inv_nonneg.mpr (sieveVolume_pos_of_even heven Zc).le) (Nat.cast_nonneg _) hc1_mem hml_mem
  refine ⟨hvol_le, hgap_nn, S_sw, hpr, hsqf, hwt, hml, hev, hmain,
    ⟨hc0_mem.1, hsum0_le.trans hc0_mem.2⟩,
    ⟨hl0_mem.1, ((hlog_mul _ (fun _ _ => abs_nonneg _)).trans (mul_le_mul_of_nonneg_right hsum0_le (Nat.cast_nonneg _))).trans hl0_mem.2⟩,
    ⟨hch_mem.1, hsumh_le.trans hch_mem.2⟩,
    ⟨hlh_mem.1, ((hlog_mul _ (fun _ _ => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).trans
      (mul_le_mul_of_nonneg_right hsumh_le (Nat.cast_nonneg _))).trans hlh_mem.2⟩,
    ⟨hc1_mem.1, hsum1_le.trans hc1_mem.2⟩,
    ⟨hl1_mem.1, ((hlog_mul _ (fun d _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg d))).trans
      (mul_le_mul_of_nonneg_right hsum1_le (Nat.cast_nonneg _))).trans hl1_mem.2⟩,
    hq_mnd⟩

end BuchstabSwitchingK2.FiniteSlabs
