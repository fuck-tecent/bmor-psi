import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore_P05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedCertCheck
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge_P01

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical Topology

open Complex MeasureTheory Set Filter ArithmeticFunction

noncomputable section

theorem checkEndFeeCert_sound {c : FiniteCellCert} {g : SwitchGroupCert} {N : ℕ}
    {Z Y Qlo Qhi : ℝ} (incZero : Bool)
    (hchk : checkEndFeeCert c g = true)
    (heven : Even N) (hN_pos : 0 < N)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hv : (c.volumeLo : ℝ) / (SCALE : ℝ) ≤ sieveVolume N Z) :
    let zs := Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))
    groupEndpointSum c.mode N Z Y Qlo Qhi zs incZero ≤
      ((g.endHi : ℝ) / (SCALE : ℝ)) * (weightNormalizer c.mode (N : ℝ) * sieveVolume N Z) := by
  intro zs
  unfold checkEndFeeCert at hchk
  by_cases hbad : c.aDen = 0 ∨ c.bDen = 0 ∨ c.stepInv = 0 ∨ c.volumeLo ≤ 0 ∨ g.endHi < 0 ∨ SCI_HI ≤ g.endHi
  · have hb : (c.aDen == 0 || c.bDen == 0 || c.stepInv == 0 || bleInt c.volumeLo 0 ||
        bltInt g.endHi 0 || !bltInt g.endHi SCI_HI) = true := by
      rcases hbad with h1 | h2 | h3 | h4 | h5 | h6
      · simp [h1]
      · simp [h2]
      · simp [h3]
      · simp [h4]
      · simp [h5]
      · simp [bltInt_eq, decide_eq_false (by lia : ¬ g.endHi < SCI_HI)]
    simp only [hb, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true
  · push Not at hbad
    rcases hbad with ⟨haDen_ne, hbDen_ne, hsi_ne, hv_pos_z, hend_nn, hend_lt⟩
    have haDen_pos : 0 < c.aDen := Nat.pos_of_ne_zero haDen_ne
    have hbDen_pos : 0 < c.bDen := Nat.pos_of_ne_zero hbDen_ne
    have hsi_pos : 0 < c.stepInv := Nat.pos_of_ne_zero hsi_ne
    have hb_fl : (c.aDen == 0 || c.bDen == 0 || c.stepInv == 0 || bleInt c.volumeLo 0 ||
        bltInt g.endHi 0 || !bltInt g.endHi SCI_HI) = false := by
      simp [beq_false_of_ne haDen_ne, beq_false_of_ne hbDen_ne, beq_false_of_ne hsi_ne,
        decide_eq_false (by lia : ¬ c.volumeLo ≤ 0), decide_eq_false (by lia : ¬ g.endHi < 0),
        decide_eq_true hend_lt]
    simp only [hb_fl, Bool.false_eq_true, ↓reduceIte] at hchk
    set cutoff := (g.cap - 1) / 3
    set aQ : RatQ := ⟨c.aNum, c.aDen⟩
    set bQ : RatQ := ⟨c.bNum, c.bDen⟩
    set vQ : RatQ := ⟨c.volumeLo, SCALE.toNat⟩
    set diffQ := aQ.sub ⟨cutoff, c.stepInv⟩
    by_cases hdn : diffQ.isNonneg = false
    · simp only [hdn, Bool.not_false, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true
    · have hdn_t : diffQ.isNonneg = true := Bool.eq_true_of_not_eq_false hdn
      simp only [hdn_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      have hsci := checkSwRatExpNegLeSci_sound hchk
      have hv_pos : 0 < (c.volumeLo : ℝ) / (SCALE : ℝ) := div_pos (by exact_mod_cast hv_pos_z) SCALE_real_pos
      have hvQ_wf : vQ.WF := show 0 < SCALE.toNat by unfold SCALE; decide
      have hvQ_val : vQ.val = (c.volumeLo : ℝ) / (SCALE : ℝ) := by
        unfold vQ RatQ.val; rw [show (SCALE.toNat : ℝ) = (SCALE : ℝ) by unfold SCALE; norm_num]
      have hdiff_val : diffQ.val = (c.aNum : ℝ) / (c.aDen : ℝ) - (cutoff : ℝ) / (c.stepInv : ℝ) := by
        dsimp [diffQ]
        rw [RatQ.sub_val (show aQ.WF from haDen_pos) (show (⟨cutoff, c.stepInv⟩ : RatQ).WF from hsi_pos)]
        simp [aQ, RatQ.val]
      obtain ⟨hdiff_num_nn, hdiff_wf⟩ := RatQ.isNonneg_iff.mp hdn_t
      have hdiff_cast : ((diffQ.num.toNat : ℕ) : ℝ) = (diffQ.num : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hdiff_num_nn
      have hge := groupEndpointSum_le c.mode heven hN_pos (Z := Z) (Y := Y) (Qlo := Qlo) (Qhi := Qhi)
        (logZs := (cutoff : ℝ) / (c.stepInv : ℝ)) (a := (c.aNum : ℝ) / (c.aDen : ℝ))
        (b := (c.bNum : ℝ) / (c.bDen : ℝ)) (v := (c.volumeLo : ℝ) / (SCALE : ℝ)) incZero hlo hhi hv_pos hv
      have hXV_nn : 0 ≤ weightNormalizer c.mode (N : ℝ) * sieveVolume N Z :=
        mul_nonneg (weightNormalizer_pos c.mode (Nat.cast_pos.mpr hN_pos)).le
          (sieveVolume_pos_of_even heven Z).le
      have htarget_val : (SciHi.ofScaled12 g.endHi).val = (g.endHi : ℝ) / (SCALE : ℝ) :=
        sciHi_ofScaled12_val_eq_of_lt hend_nn hend_lt
      have hb_nn : (0 : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ) :=
        (Real.log_nonneg (by exact_mod_cast hN_pos)).trans hhi
      have hcoeff_le :
          (match c.mode with
            | .quad => (6 * ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.volumeLo : ℝ) / (SCALE : ℝ))) *
                Real.exp (2 * ((cutoff : ℝ) / (c.stepInv : ℝ) - (c.aNum : ℝ) / (c.aDen : ℝ)))
            | .linear => (2 * ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.volumeLo : ℝ) / (SCALE : ℝ))) *
                Real.exp ((cutoff : ℝ) / (c.stepInv : ℝ) - (c.aNum : ℝ) / (c.aDen : ℝ))) ≤
          (g.endHi : ℝ) / (SCALE : ℝ) := by
        have hsci_val := hsci.2
        rw [htarget_val] at hsci_val
        cases hmode : c.mode with
        | quad =>
          simp only [hmode] at hsci_val ⊢
          set coeffQ := ((RatQ.ofNat 6).mul bQ).div vQ
          have hc_val : coeffQ.val = 6 * ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.volumeLo : ℝ) / (SCALE : ℝ)) := by
            dsimp [coeffQ]
            rw [RatQ.div_val (RatQ.mul_wf _ _) hvQ_wf (by dsimp [vQ]; lia),
              RatQ.mul_val (RatQ.ofNat_wf 6) (show bQ.WF from hbDen_pos), RatQ.ofNat_val, Nat.cast_ofNat, hvQ_val]
            simp [bQ, RatQ.val]
          have hc_nn : 0 ≤ coeffQ.num := by
            have hnn : 0 ≤ coeffQ.val := by rw [hc_val]; positivity
            have : (0 : ℝ) ≤ (coeffQ.num : ℝ) := (div_nonneg_iff.mp hnn).elim And.left
              (fun ⟨_, h⟩ => absurd (Nat.cast_pos.mpr (RatQ.div_wf _ _ : coeffQ.WF)) (not_lt.mpr h))
            exact_mod_cast this
          have hcc : ((coeffQ.num.toNat : ℕ) : ℝ) = (coeffQ.num : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hc_nn
          have hexp : -(((2 * diffQ.num.toNat : ℕ) : ℝ) / (diffQ.den : ℝ)) =
              2 * ((cutoff : ℝ) / (c.stepInv : ℝ) - (c.aNum : ℝ) / (c.aDen : ℝ)) := by
            push_cast
            rw [hdiff_cast, mul_div_assoc, show (diffQ.num : ℝ) / (diffQ.den : ℝ) = diffQ.val from rfl, hdiff_val]
            ring
          have hrew : ((coeffQ.num.toNat : ℝ) / (coeffQ.den : ℝ)) *
              Real.exp (-(((2 * diffQ.num.toNat : ℕ) : ℝ) / (diffQ.den : ℝ))) =
              6 * ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.volumeLo : ℝ) / (SCALE : ℝ)) *
                Real.exp (2 * ((cutoff : ℝ) / (c.stepInv : ℝ) - (c.aNum : ℝ) / (c.aDen : ℝ))) := by
            rw [hcc, show (coeffQ.num : ℝ) / (coeffQ.den : ℝ) = coeffQ.val from rfl, hc_val, hexp]
          linarith
        | linear =>
          simp only [hmode] at hsci_val ⊢
          set coeffQ := ((RatQ.ofNat 2).mul bQ).div vQ
          have hc_val : coeffQ.val = 2 * ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.volumeLo : ℝ) / (SCALE : ℝ)) := by
            dsimp [coeffQ]
            rw [RatQ.div_val (RatQ.mul_wf _ _) hvQ_wf (by dsimp [vQ]; lia),
              RatQ.mul_val (RatQ.ofNat_wf 2) (show bQ.WF from hbDen_pos), RatQ.ofNat_val, Nat.cast_ofNat, hvQ_val]
            simp [bQ, RatQ.val]
          have hc_nn : 0 ≤ coeffQ.num := by
            have hnn : 0 ≤ coeffQ.val := by rw [hc_val]; positivity
            have : (0 : ℝ) ≤ (coeffQ.num : ℝ) := (div_nonneg_iff.mp hnn).elim And.left
              (fun ⟨_, h⟩ => absurd (Nat.cast_pos.mpr (RatQ.div_wf _ _ : coeffQ.WF)) (not_lt.mpr h))
            exact_mod_cast this
          have hcc : ((coeffQ.num.toNat : ℕ) : ℝ) = (coeffQ.num : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hc_nn
          have hexp : -(((1 * diffQ.num.toNat : ℕ) : ℝ) / (diffQ.den : ℝ)) =
              (cutoff : ℝ) / (c.stepInv : ℝ) - (c.aNum : ℝ) / (c.aDen : ℝ) := by
            simp only [one_mul]; rw [hdiff_cast, show (diffQ.num : ℝ) / (diffQ.den : ℝ) = diffQ.val from rfl, hdiff_val]; ring
          have hrew : ((coeffQ.num.toNat : ℝ) / (coeffQ.den : ℝ)) *
              Real.exp (-(((1 * diffQ.num.toNat : ℕ) : ℝ) / (diffQ.den : ℝ))) =
              2 * ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.volumeLo : ℝ) / (SCALE : ℝ)) *
                Real.exp ((cutoff : ℝ) / (c.stepInv : ℝ) - (c.aNum : ℝ) / (c.aDen : ℝ)) := by
            rw [hcc, show (coeffQ.num : ℝ) / (coeffQ.den : ℝ) = coeffQ.val from rfl, hc_val, hexp]
          linarith
      exact hge.trans (mul_le_mul_of_nonneg_right hcoeff_le hXV_nn)

def swBinPrimes (stepInv j : ℕ) : Finset ℕ :=
  (Finset.range (Nat.floor (Real.exp ((j : ℝ) / (stepInv : ℝ))) + 1)).filter fun p =>
    p.Prime ∧ 3 ≤ p ∧
    (if j ≤ 1 then (2 : ℝ) else Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ))) < (p : ℝ)

structure SwBin18Valid (stepInv j : ℕ) (b : SwBin18) : Prop where
  survLo_pos : 0 < b.survLo28
  survLo_le  : (b.survLo28 : ℝ) / (SW28 : ℝ) ≤
    ∏ p ∈ swBinPrimes stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1))
  survHi_nn  : 0 ≤ b.survHi28
  survHi_ge  : ∏ p ∈ swBinPrimes stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤
    (b.survHi28 : ℝ) / (SW28 : ℝ)
  small_nodup : b.small.Nodup
  small_sub   : ∀ p ∈ b.small, p ∈ swBinPrimes stepInv j
  restMass_nn : 0 ≤ b.restMassHi28
  restMass_ge : ∑ p ∈ (swBinPrimes stepInv j) \ b.small.toFinset, (1 : ℝ) / ((p : ℝ) - 1) ≤
    (b.restMassHi28 : ℝ) / (SW28 : ℝ)

theorem oddPrimes_Ioc_eq_biUnion_swBinPrimes {stepInv lo hi : ℕ} (hsi : 0 < stepInv) (hle : lo ≤ hi) :
    (Finset.range (Nat.floor (Real.exp ((hi : ℝ) / (stepInv : ℝ))) + 1)).filter
      (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧
        (if lo = 0 then (2 : ℝ) else Real.exp ((lo : ℝ) / (stepInv : ℝ))) < (p : ℝ)) =
    (Finset.Icc (lo + 1) hi).biUnion (swBinPrimes stepInv) := by
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Icc, swBinPrimes]
  constructor
  · rintro ⟨hlt, hpr, hp3, hgt⟩
    have hp_le : (p : ℝ) ≤ Real.exp ((hi : ℝ) / (stepInv : ℝ)) :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt)).trans (Nat.floor_le (Real.exp_pos _).le)

    have hex : ∃ j, lo + 1 ≤ j ∧ j ≤ hi ∧ (p : ℝ) ≤ Real.exp ((j : ℝ) / (stepInv : ℝ)) := by
      by_cases hlo_eq : lo = hi
      · subst hlo_eq
        exfalso
        by_cases h0 : lo = 0
        · subst h0; simp only [Nat.cast_zero, zero_div, Real.exp_zero] at hp_le
          have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          linarith
        · simp only [h0, ↓reduceIte] at hgt; linarith
      · exact ⟨hi, by lia, le_rfl, hp_le⟩
    classical
    let S := (Finset.Icc (lo + 1) hi).filter (fun j : ℕ => (p : ℝ) ≤ Real.exp ((j : ℝ) / (stepInv : ℝ)))
    have hS_ne : S.Nonempty := by
      rcases hex with ⟨j, h1, h2, h3⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩⟩
    let j := S.min' hS_ne
    have hj_mem := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
    obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Icc.mp hj_mem.1
    refine ⟨j, ⟨hj_lo, hj_hi⟩, Nat.lt_succ_iff.mpr (Nat.le_floor hj_mem.2), hpr, hp3, ?_⟩
    by_cases hj1 : j ≤ 1
    · simp only [hj1, ↓reduceIte]; exact_mod_cast (by lia : 2 < p)
    · simp only [hj1, ↓reduceIte]
      by_cases hjm : j - 1 = lo
      · rw [hjm]
        have hlo_ne : lo ≠ 0 := by lia
        simpa [hlo_ne] using hgt
      · have hnot : j - 1 ∉ S := fun hm => by
          have := Finset.min'_le S (j - 1) hm; lia
        simp only [S, Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hnot
        exact hnot ⟨by lia, by lia⟩
  · rintro ⟨j, ⟨hj_lo, hj_hi⟩, hlt, hpr, hp3, hgt⟩
    have hj_le : Real.exp ((j : ℝ) / (stepInv : ℝ)) ≤ Real.exp ((hi : ℝ) / (stepInv : ℝ)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hj_hi) hsiR.le)
    have hp_le : (p : ℝ) ≤ Real.exp ((hi : ℝ) / (stepInv : ℝ)) :=
      ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt)).trans (Nat.floor_le (Real.exp_pos _).le)).trans hj_le
    refine ⟨Nat.lt_succ_iff.mpr (Nat.le_floor hp_le), hpr, hp3, ?_⟩
    by_cases hlo0 : lo = 0
    · simp only [hlo0, ↓reduceIte]; exact_mod_cast (by lia : 2 < p)
    · simp only [hlo0, ↓reduceIte]
      have hj1 : ¬ j ≤ 1 := by lia
      simp only [hj1, ↓reduceIte] at hgt
      have hlo_le : Real.exp ((lo : ℝ) / (stepInv : ℝ)) ≤ Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (by lia : lo ≤ j - 1)) hsiR.le)
      linarith

private theorem binPrimes_disjoint_lt {stepInv a b : ℕ} (hsi : 0 < stepInv) (hlt : a < b) :
    Disjoint (swBinPrimes stepInv a) (swBinPrimes stepInv b) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  simp only [swBinPrimes, Finset.mem_filter, Finset.mem_range] at h1 h2
  by_cases ha0 : a = 0
  · subst ha0
    have hp_le : (p : ℝ) ≤ 1 := by
      have := (Nat.cast_le (α := ℝ)).mpr (Nat.lt_succ_iff.mp h1.1)
      have hfl := Nat.floor_le (Real.exp_pos ((0 : ℕ) / (stepInv : ℝ))).le
      simp only [Nat.cast_zero, zero_div, Real.exp_zero] at hfl this
      exact this.trans hfl
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1.2.2.1
    linarith
  · have hb_gt1 : ¬ b ≤ 1 := by lia
    have hp_le : (p : ℝ) ≤ Real.exp ((a : ℝ) / (stepInv : ℝ)) :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp h1.1)).trans (Nat.floor_le (Real.exp_pos _).le)
    have hp_gt : Real.exp (((b - 1 : ℕ) : ℝ) / (stepInv : ℝ)) < (p : ℝ) := by
      simpa [hb_gt1] using h2.2.2.2
    have hmono : Real.exp ((a : ℝ) / (stepInv : ℝ)) ≤ Real.exp (((b - 1 : ℕ) : ℝ) / (stepInv : ℝ)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (by lia : a ≤ b - 1)) hsiR.le)
    linarith

theorem swBinPrimes_pairwiseDisjoint (stepInv : ℕ) (hsi : 0 < stepInv) :
    ((Finset.Icc 1 1000000000 : Set ℕ)).PairwiseDisjoint (swBinPrimes stepInv) := by
  intro j₁ _ j₂ _ hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact binPrimes_disjoint_lt hsi hlt
  · exact (binPrimes_disjoint_lt hsi hlt).symm

private theorem binPrimes_pairwiseDisjoint_any (stepInv : ℕ) (hsi : 0 < stepInv) (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (swBinPrimes stepInv) := by
  intro j₁ _ j₂ _ hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact binPrimes_disjoint_lt hsi hlt
  · exact (binPrimes_disjoint_lt hsi hlt).symm

theorem computeVolLo28_sound {stepInv zBin N : ℕ} {binOf : ℕ → SwBin18}
    (hsi : 0 < stepInv) (heven : Even N)
    (hvalid : ∀ j ∈ Finset.Icc 1 zBin, SwBin18Valid stepInv j (binOf j)) :
    (computeVolLo28 binOf zBin : ℝ) / (SW28 : ℝ) ≤
      sieveVolume N (Real.exp ((zBin : ℝ) / (stepInv : ℝ))) := by
  have hloop : ∀ (f j : ℕ) (acc : ℤ), 0 ≤ acc →
      (∀ k ∈ Finset.Ico j (j + f), SwBin18Valid stepInv k (binOf k)) →
      (computeVolLo28.loop binOf f j acc : ℝ) / (SW28 : ℝ) ≤
        ((acc : ℝ) / (SW28 : ℝ)) *
          ∏ k ∈ Finset.Ico j (j + f), ∏ p ∈ swBinPrimes stepInv k, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    intro f
    induction f with
    | zero => intro j acc _ _; simp [computeVolLo28.loop]
    | succ f ih =>
      intro j acc hacc hv
      unfold computeVolLo28.loop
      have hjv := hv j (Finset.mem_Ico.mpr ⟨le_rfl, by lia⟩)
      have hnext_nn : 0 ≤ (acc * (binOf j).survLo28) / SW28 :=
        Int.ediv_nonneg (mul_nonneg hacc hjv.survLo_pos.le) SW28_pos.le
      have hrec := ih (j + 1) ((acc * (binOf j).survLo28) / SW28) hnext_nn
        (fun k hk => hv k (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; lia,
          by have := (Finset.mem_Ico.mp hk).2; lia⟩))
      have hstep : (((acc * (binOf j).survLo28) / SW28 : ℤ) : ℝ) / (SW28 : ℝ) ≤
          ((acc : ℝ) / (SW28 : ℝ)) * ∏ p ∈ swBinPrimes stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
        have hed := ediv_real_le (acc * (binOf j).survLo28) SW28_pos
        push_cast at hed
        calc (((acc * (binOf j).survLo28) / SW28 : ℤ) : ℝ) / (SW28 : ℝ)
            ≤ ((acc : ℝ) * ((binOf j).survLo28 : ℝ) / (SW28 : ℝ)) / (SW28 : ℝ) :=
              div_le_div_of_nonneg_right hed SW28_real_pos.le
          _ = ((acc : ℝ) / (SW28 : ℝ)) * (((binOf j).survLo28 : ℝ) / (SW28 : ℝ)) := by ring
          _ ≤ ((acc : ℝ) / (SW28 : ℝ)) * ∏ p ∈ swBinPrimes stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hjv.survLo_le (div_nonneg (by exact_mod_cast hacc) SW28_real_pos.le)
      have hprod_nn : 0 ≤ ∏ k ∈ Finset.Ico (j + 1) (j + 1 + f),
          ∏ p ∈ swBinPrimes stepInv k, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
        Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun p hp => by
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
          have : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith
      refine hrec.trans ((mul_le_mul_of_nonneg_right hstep hprod_nn).trans (le_of_eq ?_))
      rw [mul_assoc]
      congr 1
      rw [show j + 1 + f = j + (f + 1) by lia]
      exact (Finset.prod_eq_prod_Ico_succ_bot (by lia : j < j + (f + 1)) _).symm
  have h1 := hloop zBin 1 SW28 SW28_pos.le (fun k hk => hvalid k (by
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; lia))
  rw [div_self SW28_real_pos.ne', one_mul, show Finset.Ico 1 (1 + zBin) = Finset.Icc 1 zBin by ext k; simp; lia] at h1
  rw [← Finset.prod_biUnion (binPrimes_pairwiseDisjoint_any stepInv hsi (Finset.Icc 1 zBin))] at h1
  rw [← oddPrimes_Ioc_eq_biUnion_swBinPrimes hsi (Nat.zero_le zBin)] at h1
  simp only [↓reduceIte] at h1
  refine h1.trans ?_

  unfold sieveVolume
  set S_all := (Finset.range (Nat.floor (Real.exp ((zBin : ℝ) / (stepInv : ℝ))) + 1)).filter
    (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ (2 : ℝ) < (p : ℝ))
  set S_nd := (Finset.range (Nat.floor (Real.exp ((zBin : ℝ) / (stepInv : ℝ))) + 1)).filter
    (fun p : ℕ => p.Prime ∧ ¬ p ∣ N)
  have hsub : S_nd ⊆ S_all := by
    intro p hp
    simp only [S_nd, S_all, Finset.mem_filter] at hp ⊢
    rcases hp with ⟨hlt, hpr, hnd⟩
    have hp2 : p ≠ 2 := fun h => hnd (h ▸ even_iff_two_dvd.mp heven)
    have hp3 : 3 ≤ p := by have := hpr.two_le; lia
    exact ⟨hlt, hpr, hp3, by exact_mod_cast (by lia : 2 < p)⟩
  rw [← Finset.prod_sdiff hsub]
  have hdiff_le1 : ∏ p ∈ S_all \ S_nd, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ 1 := by
    have hprod_le1 : ∀ (D : Finset ℕ),
        (∀ p ∈ D, 0 ≤ 1 - (1 : ℝ) / ((p : ℝ) - 1) ∧ 1 - (1 : ℝ) / ((p : ℝ) - 1) ≤ 1) →
        ∏ p ∈ D, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ 1 := by
      intro D
      induction D using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hmem
        rw [Finset.prod_insert ha]
        have ha' := hmem a (Finset.mem_insert_self a s)
        have hs' := ih (fun p hp => hmem p (Finset.mem_insert_of_mem hp))
        have hs_nn : 0 ≤ ∏ p ∈ s, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
          Finset.prod_nonneg fun p hp => (hmem p (Finset.mem_insert_of_mem hp)).1
        nlinarith
    exact hprod_le1 (S_all \ S_nd) fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.2.1
      have h1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h2 : (0 : ℝ) ≤ (1 : ℝ) / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      exact ⟨by linarith, by linarith⟩
  have hnd_nn : 0 ≤ ∏ p ∈ S_nd, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
    Finset.prod_nonneg fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (hsub hp)).2.2.1
      have : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
  nlinarith

theorem isSmallPrime_sound {n : ℕ} (h : isSmallPrime n = true) : n.Prime := by
  unfold isSmallPrime at h
  by_cases hlt2 : n < 2
  · simp [hlt2] at h
  · simp only [hlt2, ↓reduceIte] at h
    by_cases h2 : n = 2
    · subst h2; exact Nat.prime_two
    · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hev : n % 2 = 0
      · simp [hev] at h
      · simp only [beq_false_of_ne hev, Bool.false_eq_true, ↓reduceIte] at h
        have hgo : ∀ (f d : ℕ), Odd d → 3 ≤ d →
            isSmallPrime.go n f d = true →
            ∀ k, d ≤ k → k * k ≤ n → Odd k → ¬ k ∣ n := by
          intro f
          induction f with
          | zero => intro d _ _ hg; simp [isSmallPrime.go] at hg
          | succ f ih =>
            intro d hd_odd hd3 hg k hdk hk2 hk_odd hk_dvd
            unfold isSmallPrime.go at hg
            by_cases hd2 : d * d > n
            · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
              lia
            · simp only [hd2, ↓reduceIte] at hg
              by_cases hdiv : n % d = 0
              · simp [hdiv] at hg
              · simp only [beq_false_of_ne hdiv, Bool.false_eq_true, ↓reduceIte] at hg
                by_cases hkd : k = d
                · subst hkd; exact hdiv (Nat.mod_eq_zero_of_dvd hk_dvd)
                · have hge : d + 2 ≤ k := by
                    rcases hd_odd with ⟨a, rfl⟩; rcases hk_odd with ⟨b, rfl⟩; lia
                  exact ih (d + 2) (by rcases hd_odd with ⟨a, rfl⟩; exact ⟨a + 1, by ring⟩) (by lia) hg k hge hk2 hk_odd hk_dvd
        have hno_div : ∀ k, 2 ≤ k → k * k ≤ n → ¬ k ∣ n := by
          intro k hk2 hk2n hkdvd
          by_cases hk_ev : k % 2 = 0
          · have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero hk_ev
            exact hev (Nat.mod_eq_zero_of_dvd (h2k.trans hkdvd))
          · have hk_odd : Odd k := Nat.odd_iff.mpr (by lia)
            exact hgo (Nat.sqrt n + 1) 3 ⟨1, by ring⟩ le_rfl h k (by lia) hk2n hk_odd hkdvd
        rw [Nat.prime_def_lt']
        refine ⟨by lia, fun m hm2 hmn hmd => ?_⟩
        by_cases hms : m * m ≤ n
        · exact hno_div m hm2 hms hmd
        · set q := n / m
          have hqm : q * m = n := Nat.div_mul_cancel hmd
          have hq2 : 2 ≤ q := by
            by_contra hq1
            have : q ≤ 1 := by lia
            have : q * m ≤ 1 * m := Nat.mul_le_mul_right m this
            lia
          have hqs : q * q ≤ n := by
            have hqm_lt : q < m := by nlinarith
            nlinarith
          exact hno_div q hq2 hqs ⟨m, by rw [← hqm, mul_comm]⟩

theorem SwSci18.leNat_sound {a : SwSci18} {n : ℕ} (ha0 : 0 ≤ a.mant) (h : a.leNat n = true) :
    a.val ≤ (n : ℝ) := by
  unfold SwSci18.leNat at h
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  by_cases hm0 : a.mant ≤ 0
  · have hm : a.mant = 0 := le_antisymm hm0 ha0
    simp [SwSci18.val, hm]
  · simp only [bleInt_eq, decide_eq_false hm0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases he0 : 0 ≤ a.exp10
    · simp only [decide_eq_true he0, ↓reduceIte] at h
      by_cases h200 : 200 ≤ a.exp10.toNat
      · simp only [Nat.ble_eq.mpr h200, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
      · have hfl : Nat.ble 200 a.exp10.toNat = false := by simp [h200]
        simp only [hfl, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
        have hlt : a.exp10.toNat < 2 ^ 64 := by lia
        have h1 : (a.mant : ℝ) * (10 : ℝ) ^ a.exp10.toNat ≤ (n : ℝ) := by
          have := (Int.cast_le (R := ℝ)).mpr h
          simpa [swPow10Int_real hlt] using this
        unfold SwSci18.val
        rwa [← zpow_natCast, Int.toNat_of_nonneg he0] at h1
    · simp only [decide_eq_false he0, Bool.false_eq_true, ↓reduceIte] at h
      set d := (-a.exp10).toNat
      have hd_eq : (d : ℤ) = -a.exp10 := Int.toNat_of_nonneg (by lia)
      by_cases h200 : 200 ≤ d
      · simp only [Nat.ble_eq.mpr h200, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
        rcases h with ⟨hm_le, hn1⟩
        have h18 : (SWSCI18_HI : ℝ) = (10 : ℝ) ^ (19 : ℕ) := by unfold SWSCI18_HI; norm_num
        have hpow : (10 : ℝ) ^ a.exp10 ≤ ((10 : ℝ) ^ (200 : ℕ))⁻¹ := by
          rw [show a.exp10 = -(d : ℤ) by lia, zpow_neg, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h200)
        unfold SwSci18.val
        calc (a.mant : ℝ) * (10 : ℝ) ^ a.exp10
            ≤ (10 : ℝ) ^ (19 : ℕ) * ((10 : ℝ) ^ (200 : ℕ))⁻¹ := by
              refine mul_le_mul ?_ hpow (zpow_pos h10 _).le (by positivity)
              rw [← h18]; exact_mod_cast hm_le
          _ ≤ 1 := by norm_num
          _ ≤ (n : ℝ) := by exact_mod_cast hn1
      · have hfl : Nat.ble 200 d = false := by simp [h200]
        simp only [hfl, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
        have hlt : d < 2 ^ 64 := by lia
        have h1 : (a.mant : ℝ) ≤ (n : ℝ) * (10 : ℝ) ^ d := by
          have := (Int.cast_le (R := ℝ)).mpr h
          simpa [swPow10Int_real hlt] using this
        unfold SwSci18.val
        rw [show a.exp10 = -(d : ℤ) by lia, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
          div_le_iff₀ (pow_pos h10 d)]
        exact h1

theorem SwSci18.ltNat_sound {a : SwSci18} {n : ℕ} (ha0 : 0 ≤ a.mant) (h : a.ltNat n = true) :
    a.val < (n : ℝ) := by
  unfold SwSci18.ltNat at h
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  by_cases hm0 : a.mant ≤ 0
  · simp only [bleInt_eq, decide_eq_true hm0, ↓reduceIte, decide_eq_true_eq] at h
    have hm : a.mant = 0 := le_antisymm hm0 ha0
    simp only [SwSci18.val, hm, Int.cast_zero, zero_mul]
    exact_mod_cast h
  · simp only [bleInt_eq, decide_eq_false hm0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases he0 : 0 ≤ a.exp10
    · simp only [decide_eq_true he0, ↓reduceIte] at h
      by_cases h200 : 200 ≤ a.exp10.toNat
      · simp only [Nat.ble_eq.mpr h200, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
      · have hfl : Nat.ble 200 a.exp10.toNat = false := by simp [h200]
        simp only [hfl, Bool.false_eq_true, ↓reduceIte, bltInt_eq, decide_eq_true_eq] at h
        have hlt : a.exp10.toNat < 2 ^ 64 := by lia
        have h1 : (a.mant : ℝ) * (10 : ℝ) ^ a.exp10.toNat < (n : ℝ) := by
          have := (Int.cast_lt (R := ℝ)).mpr h
          simpa [swPow10Int_real hlt] using this
        unfold SwSci18.val
        rwa [← zpow_natCast, Int.toNat_of_nonneg he0] at h1
    · simp only [decide_eq_false he0, Bool.false_eq_true, ↓reduceIte] at h
      set d := (-a.exp10).toNat
      have hd_eq : (d : ℤ) = -a.exp10 := Int.toNat_of_nonneg (by lia)
      by_cases h200 : 200 ≤ d
      · simp only [Nat.ble_eq.mpr h200, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
        rcases h with ⟨hm_le, hn1⟩
        have h18 : (SWSCI18_HI : ℝ) = (10 : ℝ) ^ (19 : ℕ) := by unfold SWSCI18_HI; norm_num
        have hpow : (10 : ℝ) ^ a.exp10 ≤ ((10 : ℝ) ^ (200 : ℕ))⁻¹ := by
          rw [show a.exp10 = -(d : ℤ) by lia, zpow_neg, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h200)
        unfold SwSci18.val
        have hlt1 : (a.mant : ℝ) * (10 : ℝ) ^ a.exp10 < 1 := by
          calc (a.mant : ℝ) * (10 : ℝ) ^ a.exp10
              ≤ (10 : ℝ) ^ (19 : ℕ) * ((10 : ℝ) ^ (200 : ℕ))⁻¹ := by
                refine mul_le_mul ?_ hpow (zpow_pos h10 _).le (by positivity)
                rw [← h18]; exact_mod_cast hm_le
            _ < 1 := by norm_num
        exact lt_of_lt_of_le hlt1 (by exact_mod_cast hn1)
      · have hfl : Nat.ble 200 d = false := by simp [h200]
        simp only [hfl, Bool.false_eq_true, ↓reduceIte, bltInt_eq, decide_eq_true_eq] at h
        have hlt : d < 2 ^ 64 := by lia
        have h1 : (a.mant : ℝ) < (n : ℝ) * (10 : ℝ) ^ d := by
          have := (Int.cast_lt (R := ℝ)).mpr h
          simpa [swPow10Int_real hlt] using this
        unfold SwSci18.val
        rw [show a.exp10 = -(d : ℤ) by lia, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
          div_lt_iff₀ (pow_pos h10 d)]
        exact h1

private theorem swDownCeil_exp_bound : ∀ (f : ℕ) (m e : ℤ),
    e ≤ (swDownCeil f m e).2 ∧ (swDownCeil f m e).2 ≤ e + (f : ℤ)
  | 0, _, _ => ⟨le_rfl, by simp [swDownCeil]⟩
  | f + 1, m, e => by
    unfold swDownCeil
    split_ifs
    · have ih := swDownCeil_exp_bound f (ceilDiv m 10) (e + 1)
      exact ⟨by lia, by push_cast; lia⟩
    · exact ⟨le_rfl, by lia⟩

private theorem swSquareHi_exp_bound : ∀ (k : ℕ) (m e : ℤ) (B : ℤ),
    0 ≤ B → -B ≤ e → e ≤ B →
    -(2 ^ k : ℤ) * (B + 64) ≤ (swSquareHi k m e).2 ∧ (swSquareHi k m e).2 ≤ (2 ^ k : ℤ) * (B + 64)
  | 0, _, e, B, hB, hlo, hhi => by simp only [swSquareHi, pow_zero, one_mul]; constructor <;> lia
  | k + 1, m, e, B, hB, hlo, hhi => by
    unfold swSquareHi; rw [swDownCeilF_eq]
    have hd := swDownCeil_exp_bound 64 (m * m) (2 * e)
    generalize swDownCeil 64 (m * m) (2 * e) = p at hd ⊢
    rcases p with ⟨m', e'⟩
    have hrec := swSquareHi_exp_bound k m' e' (2 * B + 64) (by lia) (by lia) (by lia)
    have h2 : (2 ^ (k + 1) : ℤ) = 2 * (2 ^ k : ℤ) := by ring
    rw [h2]; constructor <;> nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) k]

theorem expNegHi18_sound (num : ℕ) {den : ℕ} (hden : 0 < den) :
    Real.exp (-((num : ℝ) / (den : ℝ))) ≤ (expNegHi18 num den : ℝ) / (SW18 : ℝ) := by
  unfold expNegHi18
  have hexp := swExpPosLo20_sound num hden
  generalize swExpPosLo20 num den = pair at hexp ⊢
  rcases pair with ⟨mLo, eLo⟩
  rcases hexp with ⟨hm_pos, hexp_le⟩
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  have hmn : bleInt mLo 0 = false := by rw [bleInt_eq]; exact decide_eq_false (by lia)
  simp only [hmn, Bool.false_eq_true, ↓reduceIte]
  have hinv_le : Real.exp (-((num : ℝ) / (den : ℝ))) ≤ ((mLo : ℝ) * (10 : ℝ) ^ eLo)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (mul_pos (by exact_mod_cast hm_pos) (zpow_pos h10 eLo)) hexp_le
  have hexp_le1 : Real.exp (-((num : ℝ) / (den : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  by_cases he0 : eLo ≤ 0
  · simp only [bleInt_eq, decide_eq_true he0, ↓reduceIte]
    set p := (-eLo).toNat
    have hp_eq : eLo = -(p : ℤ) := by lia
    by_cases h80 : 80 ≤ p
    · simp only [Nat.ble_eq.mpr h80, ↓reduceIte, div_self SW18_real_pos.ne']; exact hexp_le1
    · have hfl : Nat.ble 80 p = false := by simp [h80]
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      have hcd := le_ceilDiv_real (SW18 * swPow10Int p) hm_pos
      push_cast at hcd
      rw [swPow10Int_real (by lia : p < 2 ^ 64)] at hcd
      refine hinv_le.trans ?_
      rw [hp_eq, zpow_neg, zpow_natCast, mul_inv, inv_inv, le_div_iff₀ SW18_real_pos]
      have : ((mLo : ℝ)⁻¹ * (10 : ℝ) ^ p) * (SW18 : ℝ) = (SW18 : ℝ) * (10 : ℝ) ^ p / (mLo : ℝ) := by ring
      linarith
  · simp only [bleInt_eq, decide_eq_false he0, Bool.false_eq_true, ↓reduceIte]
    set p := eLo.toNat
    have hp_eq : eLo = (p : ℤ) := by lia
    by_cases h40 : 40 ≤ p
    · simp only [Nat.ble_eq.mpr h40, ↓reduceIte, Int.cast_one]
      refine hinv_le.trans ?_
      rw [hp_eq, zpow_natCast, one_div]
      apply inv_anti₀ SW18_real_pos
      have hm1 : (1 : ℝ) ≤ (mLo : ℝ) := by exact_mod_cast hm_pos
      have hp18 : (SW18 : ℝ) ≤ (10 : ℝ) ^ p := by
        rw [SW18_real_eq_pow]; exact pow_le_pow_right₀ (by norm_num) (by lia)
      nlinarith [pow_nonneg h10.le p]
    · have hfl : Nat.ble 40 p = false := by simp [h40]
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      have hden_pos : (0 : ℤ) < mLo * swPow10Int p := mul_pos hm_pos (swPow10Int_pos (by lia))
      have hcd := le_ceilDiv_real SW18 hden_pos
      push_cast at hcd
      rw [swPow10Int_real (by lia : p < 2 ^ 64)] at hcd
      refine hinv_le.trans ?_
      rw [hp_eq, zpow_natCast, le_div_iff₀ SW18_real_pos]
      have : ((mLo : ℝ) * (10 : ℝ) ^ p)⁻¹ * (SW18 : ℝ) = (SW18 : ℝ) / ((mLo : ℝ) * (10 : ℝ) ^ p) := by
        rw [div_eq_mul_inv, mul_comm]
      linarith

theorem expNegHi22_sound (num : ℕ) {den : ℕ} (hden : 0 < den) :
    Real.exp (-((num : ℝ) / (den : ℝ))) ≤ (expNegHi22 num den : ℝ) / (SW22 : ℝ) := by
  unfold expNegHi22
  have hexp := swExpPosLo20_sound num hden
  generalize swExpPosLo20 num den = pair at hexp ⊢
  rcases pair with ⟨mLo, eLo⟩
  rcases hexp with ⟨hm_pos, hexp_le⟩
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  have hmn : bleInt mLo 0 = false := by rw [bleInt_eq]; exact decide_eq_false (by lia)
  simp only [hmn, Bool.false_eq_true, ↓reduceIte]
  have hinv_le : Real.exp (-((num : ℝ) / (den : ℝ))) ≤ ((mLo : ℝ) * (10 : ℝ) ^ eLo)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (mul_pos (by exact_mod_cast hm_pos) (zpow_pos h10 eLo)) hexp_le
  have hexp_le1 : Real.exp (-((num : ℝ) / (den : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  by_cases he0 : eLo ≤ 0
  · simp only [bleInt_eq, decide_eq_true he0, ↓reduceIte]
    set p := (-eLo).toNat
    have hp_eq : eLo = -(p : ℤ) := by lia
    by_cases h80 : 80 ≤ p
    · simp only [Nat.ble_eq.mpr h80, ↓reduceIte, div_self SW22_real_pos.ne']; exact hexp_le1
    · have hfl : Nat.ble 80 p = false := by simp [h80]
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      have hcd := le_ceilDiv_real (SW22 * swPow10Int p) hm_pos
      push_cast at hcd
      rw [swPow10Int_real (by lia : p < 2 ^ 64)] at hcd
      refine hinv_le.trans ?_
      rw [hp_eq, zpow_neg, zpow_natCast, mul_inv, inv_inv, le_div_iff₀ SW22_real_pos]
      have : ((mLo : ℝ)⁻¹ * (10 : ℝ) ^ p) * (SW22 : ℝ) = (SW22 : ℝ) * (10 : ℝ) ^ p / (mLo : ℝ) := by ring
      linarith
  · simp only [bleInt_eq, decide_eq_false he0, Bool.false_eq_true, ↓reduceIte]
    set p := eLo.toNat
    have hp_eq : eLo = (p : ℤ) := by lia
    by_cases h44 : 44 ≤ p
    · simp only [Nat.ble_eq.mpr h44, ↓reduceIte, Int.cast_one]
      refine hinv_le.trans ?_
      rw [hp_eq, zpow_natCast, one_div]
      apply inv_anti₀ SW22_real_pos
      have hm1 : (1 : ℝ) ≤ (mLo : ℝ) := by exact_mod_cast hm_pos
      have hp22 : (SW22 : ℝ) ≤ (10 : ℝ) ^ p := by
        rw [SW22_real_eq_pow]; exact pow_le_pow_right₀ (by norm_num) (by lia)
      nlinarith [pow_nonneg h10.le p]
    · have hfl : Nat.ble 44 p = false := by simp [h44]
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      have hden_pos : (0 : ℤ) < mLo * swPow10Int p := mul_pos hm_pos (swPow10Int_pos (by lia))
      have hcd := le_ceilDiv_real SW22 hden_pos
      push_cast at hcd
      rw [swPow10Int_real (by lia : p < 2 ^ 64)] at hcd
      refine hinv_le.trans ?_
      rw [hp_eq, zpow_natCast, le_div_iff₀ SW22_real_pos]
      have : ((mLo : ℝ) * (10 : ℝ) ^ p)⁻¹ * (SW22 : ℝ) = (SW22 : ℝ) / ((mLo : ℝ) * (10 : ℝ) ^ p) := by
        rw [div_eq_mul_inv, mul_comm]
      linarith

theorem expPosHi28_sound {num den : ℕ} (hden : 0 < den) (hmod : 16 * num ≤ den * 2 ^ 16) :
    Real.exp ((num : ℝ) / (den : ℝ)) ≤ (expPosHi28 num den : ℝ) / (SW28 : ℝ) := by
  have hsmall : 16 * num ≤ den * 2 ^ 64 := hmod.trans (Nat.mul_le_mul_left den (by norm_num))
  have hexp := expPosHi20_sound hden hsmall
  have he_bd : -(2 ^ 16 : ℤ) * (22 + 64) ≤ (expPosHi20 num den).2 ∧
      (expPosHi20 num den).2 ≤ (2 ^ 16 : ℤ) * (22 + 64) := by
    unfold expPosHi20
    simp only [beq_false_of_ne hden.ne', Bool.false_eq_true, ↓reduceIte]
    by_cases hnum : num = 0
    · simp [hnum]
    · simp only [beq_false_of_ne hnum, Bool.false_eq_true, ↓reduceIte]
      have hk_le : swExpHalvings 64 num den 0 ≤ 16 := by
        have hdir : ∀ (m f j : ℕ), m ≤ f → 16 * num ≤ den * 2 ^ (j + m) →
            swExpHalvings f num (den * 2 ^ j) j ≤ j + m := by
          intro m
          induction m with
          | zero =>
            intro f j _ hle
            cases f with
            | zero => simp [swExpHalvings]
            | succ f =>
              dsimp only [swExpHalvings]
              simp only [Nat.add_zero] at hle
              split_ifs with h16
              · exact Nat.le_add_right j 0
              · exfalso; exact h16 (Nat.ble_eq.mpr hle)
          | succ m ih =>
            intro f j hmf hle
            cases f with
            | zero => lia
            | succ f =>
              dsimp only [swExpHalvings]
              split_ifs with h16
              · lia
              · have h2d : 2 * (den * 2 ^ j) = den * 2 ^ (j + 1) := by ring
                rw [h2d]
                have hle' : 16 * num ≤ den * 2 ^ (j + 1 + m) := by
                  rwa [show j + 1 + m = j + (m + 1) by lia]
                have := ih f (j + 1) (by lia) hle'
                lia
        simpa using hdir 16 64 0 (by norm_num) (by simpa using hmod)
      have hb := swSquareHi_exp_bound (swExpHalvings 64 num den 0)
        (((swExpTaylorHi 16 1 num (den * 2 ^ swExpHalvings 64 num den 0) SW_PREC SW_PREC).2 +
          swCeilDivN ((swExpTaylorHi 16 1 num (den * 2 ^ swExpHalvings 64 num den 0) SW_PREC SW_PREC).1 * num * 18)
            (den * 2 ^ swExpHalvings 64 num den 0 * 17 * 17) : ℕ) : ℤ)
        (-22) 22 (by norm_num) (by norm_num) (by norm_num)
      have hpow_le : (2 ^ swExpHalvings 64 num den 0 : ℤ) ≤ (2 ^ 16 : ℤ) :=
        pow_le_pow_right₀ (by norm_num) hk_le
      constructor <;> nlinarith
  unfold expPosHi28
  generalize expPosHi20 num den = pair at hexp he_bd ⊢
  rcases pair with ⟨m, e⟩
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  have h28 : (SW28 : ℝ) = (10 : ℝ) ^ (28 : ℤ) := by rw [SW28_real_eq_pow]; norm_num
  by_cases hs : 0 ≤ e + 28
  · simp only [bleInt_eq, decide_eq_true hs, ↓reduceIte]
    have hlt : (e + 28).toNat < 2 ^ 64 := by lia
    push_cast; rw [swPow10Int_real hlt, h28, ← zpow_natCast, Int.toNat_of_nonneg hs,
      mul_div_assoc, ← zpow_sub₀ h10.ne', show e + 28 - 28 = e by ring]
    exact hexp.2
  · simp only [bleInt_eq, decide_eq_false hs, Bool.false_eq_true, ↓reduceIte]
    have hlt : (-(e + 28)).toNat < 2 ^ 64 := by lia
    have hcd := le_ceilDiv_real m (swPow10Int_pos hlt)
    rw [swPow10Int_real hlt] at hcd
    refine hexp.2.trans ?_
    rw [le_div_iff₀ SW28_real_pos, h28, mul_assoc, ← zpow_add₀ h10.ne']
    have hneg_eq : (((-(e + 28)).toNat : ℕ) : ℤ) = -(e + 28) := Int.toNat_of_nonneg (by lia)
    have heq : (10 : ℝ) ^ (e + 28) = ((10 : ℝ) ^ (-(e + 28)).toNat)⁻¹ := by
      conv_lhs => rw [show e + 28 = -(((-(e + 28)).toNat : ℕ) : ℤ) by linarith [hneg_eq], zpow_neg, zpow_natCast]
    rw [heq, ← div_eq_mul_inv]
    exact hcd

private theorem missing_factor_list_bound {N : ℕ} (heven : Even N) (hN_pos : 0 < N)
    {Z zs b : ℝ} (_hZ2 : 2 ≤ Z) (hlogN : Real.log (N : ℝ) ≤ b)
    (ps : List ℕ) (pLast : ℕ)
    (hps_pr : ∀ p ∈ ps, 3 ≤ p ∧ Z < (p : ℝ))
    (_hpLast_pr : 3 ≤ pLast ∧ Z < (pLast : ℝ))
    (hsorted : (ps ++ [pLast]).Pairwise (· < ·))
    (hconsec : ∀ q : ℕ, q.Prime → 3 ≤ q → Z < (q : ℝ) → q < pLast → q ∈ ps)
    (hstop : Real.exp b ≤ (((ps.prod * pLast : ℕ) : ℝ)) ∨ zs < (pLast : ℝ)) :
    ∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ)),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
    (ps.map (fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - 2))).prod := by
  set S := (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ))
  have hdec : ∀ x y : ℕ, 3 ≤ x → x ≤ y → ((y : ℝ) - 1) / ((y : ℝ) - 2) ≤ ((x : ℝ) - 1) / ((x : ℝ) - 2) := by
    intro x y hx hxy
    have hxR : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hxyR : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hge1 : ∀ p : ℕ, 3 ≤ p → (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := fun p hp => by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    rw [one_le_div (by linarith)]; linarith
  have hps_nodup : ps.Nodup := (hsorted.sublist (List.sublist_append_left ps [pLast])).imp (fun h => h.ne)

  let qs : List ℕ := S.sort (· ≤ ·)
  have hqs_mem : ∀ q, q ∈ qs ↔ q ∈ S := fun q => Finset.mem_sort (· ≤ ·)
  have hqs_nodup : qs.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hqs_sorted : qs.Pairwise (· < ·) := by
    have hp := Finset.pairwise_sort S (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp hp i j hi hj hij
      have hne : qs[i] ≠ qs[j] := fun heq =>
        Nat.ne_of_lt hij (Fin.mk.inj (List.nodup_iff_injective_getElem.mp hqs_nodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
      exact lt_of_le_of_ne hle hne

  have hqs_len : qs.length ≤ ps.length := by
    by_contra hgt
    push Not at hgt
    rcases hstop with hprod | hcut
    ·
      have hle_i : ∀ i (hi : i < (ps ++ [pLast]).length), (ps ++ [pLast])[i] ≤ qs[i]'(by simp at hi; lia) := by
        intro i hi
        induction i using Nat.strong_induction_on with
        | ind i ih =>
          by_contra hlt
          push Not at hlt
          have hq_mem : qs[i]'(by simp at hi; lia) ∈ S := (hqs_mem _).mp (List.getElem_mem _)
          have hq_filt := Finset.mem_filter.mp hq_mem
          have hpLast_ge : (ps ++ [pLast])[i] ≤ pLast := by
            by_cases hlast : i = ps.length
            · subst hlast; simp
            · have hi_lt : i < ps.length := by simp at hi; lia
              have hrel := List.pairwise_iff_getElem.mp hsorted i ps.length (by simp; lia) (by simp) hi_lt
              simpa [List.getElem_append_left hi_lt] using hrel.le
          have hq_in_ps : qs[i]'(by simp at hi; lia) ∈ ps :=
            hconsec _ hq_filt.2.1 hq_filt.2.2.1 hq_filt.2.2.2.2 (lt_of_lt_of_le hlt hpLast_ge)

          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hq_in_ps
          have hj_lt_i : j < i := by
            by_contra hge
            have hle_ji : i ≤ j := by lia
            have : (ps ++ [pLast])[i] ≤ (ps ++ [pLast])[j]'(by simp; lia) := by
              by_cases he : i = j
              · subst he; exact le_rfl
              · exact (List.pairwise_iff_getElem.mp hsorted i j hi (by simp; lia) (by lia)).le
            rw [List.getElem_append_left hj] at this
            lia
          have hqi_gt_qj : qs[j]'(by simp at hi; lia) < qs[i]'(by simp at hi; lia) :=
            List.pairwise_iff_getElem.mp hqs_sorted j i (by simp at hi; lia) (by simp at hi; lia) hj_lt_i
          have hj_bound := ih j hj_lt_i (by simp; lia)
          rw [List.getElem_append_left hj] at hj_bound
          lia

      have hprod_le : (ps ++ [pLast]).prod ≤ (qs.take (ps.length + 1)).prod := by
        have hlen1 : (ps ++ [pLast]).length = ps.length + 1 := by simp
        have hlen2 : (qs.take (ps.length + 1)).length = ps.length + 1 := by rw [List.length_take]; lia
        have haux : ∀ (l₁ l₂ : List ℕ) (hl : l₁.length = l₂.length),
            (∀ i (hi : i < l₁.length), l₁[i] ≤ l₂[i]'(hl ▸ hi)) → l₁.prod ≤ l₂.prod := by
          intro l₁
          induction l₁ with
          | nil => intro l₂ hl _; cases l₂ with | nil => simp | cons _ _ => simp at hl
          | cons a t₁ ih =>
            intro l₂ hl hall
            cases l₂ with
            | nil => simp at hl
            | cons b t₂ =>
              simp only [List.prod_cons]
              exact Nat.mul_le_mul (hall 0 (by simp))
                (ih t₂ (by simp at hl; lia) fun i hi => hall (i + 1) (by simp; lia))
        exact haux _ _ (by lia) fun i hi => by
          rw [List.getElem_take]; exact hle_i i hi
      have hdvd_prod : 2 * (qs.take (ps.length + 1)).prod ∣ N := by
        have htake_sub : ∀ q ∈ qs.take (ps.length + 1), q ∈ S := fun q hq =>
          (hqs_mem q).mp (List.mem_of_mem_take hq)
        have htake_nd : (qs.take (ps.length + 1)).Nodup := hqs_nodup.sublist (List.take_sublist _ _)
        have hcop_list : ∀ (q : ℕ) (l : List ℕ), q.Prime → q ∉ l → (∀ r ∈ l, r.Prime) → Nat.Coprime q l.prod := by
          intro q l hqp
          induction l with
          | nil => intro _ _; simp
          | cons r tl ihr =>
            intro hnotin hprl
            rw [List.prod_cons]
            refine Nat.Coprime.mul_right
              ((Nat.coprime_primes hqp (hprl r (by simp))).mpr (fun heq => hnotin (heq ▸ by simp)))
              (ihr (fun h => hnotin (List.mem_cons_of_mem r h)) (fun x hx => hprl x (List.mem_cons_of_mem r hx)))
        have hdvd_q : ∀ l : List ℕ, l.Nodup → (∀ q ∈ l, q.Prime ∧ 3 ≤ q ∧ q ∣ N) → 2 * l.prod ∣ N := by
          intro l
          induction l with
          | nil => intro _ _; simpa using even_iff_two_dvd.mp heven
          | cons q rest ih =>
            intro hnd hall
            rw [List.nodup_cons] at hnd
            have hq := hall q (by simp)
            have hrest := ih hnd.2 (fun r hr => hall r (List.mem_cons_of_mem q hr))
            have hcop : Nat.Coprime q (2 * rest.prod) :=
              Nat.Coprime.mul_right ((Nat.coprime_primes hq.1 Nat.prime_two).mpr (by lia))
                (hcop_list q rest hq.1 hnd.1 (fun r hr => (hall r (List.mem_cons_of_mem q hr)).1))
            have hmul := hcop.mul_dvd_of_dvd_of_dvd hq.2.2 hrest
            rw [List.prod_cons]; convert hmul using 1; ring
        exact hdvd_q _ htake_nd fun q hq => by
          have hm := Finset.mem_filter.mp (htake_sub q hq)
          exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
      have h2prod_le_N : 2 * (ps.prod * pLast) ≤ N := by
        have h1 : (ps ++ [pLast]).prod = ps.prod * pLast := by simp
        exact le_trans (Nat.mul_le_mul_left 2 (h1 ▸ hprod_le)) (Nat.le_of_dvd hN_pos hdvd_prod)
      have hN_le_eb : (N : ℝ) ≤ Real.exp b := by
        have := Real.exp_le_exp.mpr hlogN
        rwa [Real.exp_log (Nat.cast_pos.mpr hN_pos)] at this
      have hpos : (0 : ℝ) < Real.exp b := Real.exp_pos b
      have h2R : 2 * ((ps.prod * pLast : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2prod_le_N
      linarith
    ·
      have hsub : ∀ q ∈ qs, q ∈ ps := fun q hq => by
        have hf := Finset.mem_filter.mp ((hqs_mem q).mp hq)
        have hzs0 : 0 ≤ zs := by
          by_contra hneg
          have hfl0 : Nat.floor zs = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
          have hqlt := Finset.mem_range.mp hf.1
          rw [hfl0] at hqlt; have := hf.2.2.1; lia
        have hq_le_zs : (q : ℝ) ≤ zs :=
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hf.1))).trans (Nat.floor_le hzs0)
        exact hconsec q hf.2.1 hf.2.2.1 hf.2.2.2.2 (by exact_mod_cast lt_of_le_of_lt hq_le_zs hcut)
      have hcard : qs.toFinset.card ≤ ps.toFinset.card := Finset.card_le_card fun q hq =>
        List.mem_toFinset.mpr (hsub q (List.mem_toFinset.mp hq))
      rw [List.toFinset_card_of_nodup hqs_nodup, List.toFinset_card_of_nodup hps_nodup] at hcard
      lia

  have hle_i : ∀ i (hi : i < qs.length), ps[i]'(by lia) ≤ qs[i] := by
    intro i hi
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_contra hlt
      push Not at hlt
      have hq_filt := Finset.mem_filter.mp ((hqs_mem _).mp (List.getElem_mem hi))
      have hps_lt_last : ps[i]'(by lia) < pLast := by
        have hrel := List.pairwise_iff_getElem.mp hsorted i ps.length (by simp; lia) (by simp) (by lia)
        simpa [List.getElem_append_left (by lia : i < ps.length)] using hrel
      have hq_in_ps : qs[i] ∈ ps :=
        hconsec _ hq_filt.2.1 hq_filt.2.2.1 hq_filt.2.2.2.2 (lt_trans hlt hps_lt_last)
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hq_in_ps
      have hj_lt_i : j < i := by
        by_contra hge
        have hle_ji : ps[i]'(by lia) ≤ ps[j] := by
          by_cases he : i = j
          · subst he; exact le_rfl
          · have hrel := List.pairwise_iff_getElem.mp hsorted i j (by simp; lia) (by simp; lia) (by lia)
            simpa [List.getElem_append_left (by lia : i < ps.length), List.getElem_append_left hj] using hrel.le
        lia
      have hqi_gt_qj : qs[j]'(by lia) < qs[i] :=
        List.pairwise_iff_getElem.mp hqs_sorted j i (by lia) hi hj_lt_i
      have hj_bound := ih j hj_lt_i (by lia)
      lia

  let f : ℕ → ℝ := fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hprod_S : ∏ p ∈ S, f p = (qs.map f).prod := by
    have hto : qs.toFinset = S := by ext q; simp [hqs_mem]
    rw [← hto, List.prod_toFinset _ hqs_nodup]
  rw [hprod_S]
  have hprod_ge1 : ∀ l : List ℕ, (∀ p ∈ l, 3 ≤ p) → (1 : ℝ) ≤ (l.map f).prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons b t ih2 =>
      intro h3
      simp only [List.map_cons, List.prod_cons]
      have hb := hge1 b (h3 b (by simp))
      have ht := ih2 (fun p hp => h3 p (List.mem_cons_of_mem b hp))
      nlinarith
  have haux_prod : ∀ (l₁ l₂ : List ℕ) (hlen : l₁.length ≤ l₂.length),
      (∀ i (hi : i < l₁.length), 3 ≤ l₂[i]'(lt_of_lt_of_le hi hlen) ∧ l₂[i]'(lt_of_lt_of_le hi hlen) ≤ l₁[i]) →
      (∀ p ∈ l₂, 3 ≤ p) →
      (l₁.map f).prod ≤ (l₂.map f).prod := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ h3
      simpa using hprod_ge1 l₂ h3
    | cons a t₁ ih =>
      intro l₂ hlen hall h3
      cases l₂ with
      | nil => simp at hlen
      | cons b t₂ =>
        simp only [List.map_cons, List.prod_cons]
        have h0 := hall 0 (by simp)
        have hf0 : f a ≤ f b := hdec b a h0.1 h0.2
        have hf_nn : 0 ≤ f a := le_trans zero_le_one (hge1 a (h0.1.trans h0.2))
        have htail := ih t₂ (by simp at hlen; lia) (fun i hi => hall (i + 1) (by simp; lia))
          (fun p hp => h3 p (List.mem_cons_of_mem b hp))
        have ht1_nn : 0 ≤ (t₁.map f).prod := List.prod_nonneg fun x hx => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          have hi' := hall (i + 1) (by simp; lia)
          exact le_trans zero_le_one (hge1 _ (hi'.1.trans hi'.2))
        exact mul_le_mul hf0 htail ht1_nn (hf_nn.trans hf0)
  exact haux_prod qs ps hqs_len
    (fun i hi => ⟨(hps_pr _ (List.getElem_mem (by lia : i < ps.length))).1, hle_i i hi⟩)
    (fun p hp => (hps_pr p hp).1)

theorem checkVolumeRatioCert28_sound {c : FiniteCellCert} {binOf : ℕ → SwBin18} {g : SwitchGroupCert}
    {missPrimes : List ℕ} {N : ℕ}
    (hchk : checkVolumeRatioCert28 c binOf g missPrimes = true)
    (heven : Even N) (hN_pos : 0 < N)
    (hz2 : 2 ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))
    (hlogN : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hb_mod : 16 * c.bNum ≤ c.bDen * 2 ^ 64)
    (hcut_mod : 16 * ((g.cap - 1) / 3) ≤ c.stepInv * 2 ^ 64)
    (hz_mod : 16 * c.zBin ≤ c.stepInv * 2 ^ 64)
    (hvalid : ∀ j ∈ Finset.Icc (c.zBin + 1) ((g.cap - 1) / 3), SwBin18Valid c.stepInv j (binOf j))
    (hMissConsec : missPrimes ≠ [] →
      ∀ q : ℕ, q.Prime → 3 ≤ q → Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) < (q : ℝ) →
        q < missPrimes.getLast! → q ∈ missPrimes.dropLast) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    let zs := Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))
    sieveVolume N zs / sieveVolume N Z ≤ (g.volumeRatioHi : ℝ) / (SCALE : ℝ) := by
  intro Z zs
  unfold checkVolumeRatioCert28 at hchk
  by_cases hbad : c.stepInv = 0 ∨ g.volumeRatioHi < 0
  · have hb : (c.stepInv == 0 || bltInt g.volumeRatioHi 0) = true := by
      rcases hbad with h1 | h2
      · simp [h1]
      · simp [h2]
    simp only [hb, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true
  · push Not at hbad
    rcases hbad with ⟨hsi_ne, hvr_nn⟩
    have hsi : 0 < c.stepInv := Nat.pos_of_ne_zero hsi_ne
    have hsiR : (0 : ℝ) < (c.stepInv : ℝ) := Nat.cast_pos.mpr hsi
    have hb_fl : (c.stepInv == 0 || bltInt g.volumeRatioHi 0) = false := by
      simp [beq_false_of_ne hsi_ne, decide_eq_false (by lia : ¬ g.volumeRatioHi < 0)]
    simp only [hb_fl, Bool.false_eq_true, ↓reduceIte] at hchk
    set cutoff := (g.cap - 1) / 3
    by_cases hlt : cutoff < c.zBin
    · simp only [hlt, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true
    · simp only [hlt, ↓reduceIte] at hchk
      have hzc : c.zBin ≤ cutoff := by lia
      have hZzs : Z ≤ zs := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hzc) hsiR.le)

      have hsurv_loop : ∀ (f j : ℕ) (acc : ℤ) (s : ℝ), 0 ≤ s → s ≤ (acc : ℝ) / (SW28 : ℝ) →
          (∀ k ∈ Finset.Ico j (j + f), SwBin18Valid c.stepInv k (binOf k)) →
          s * (∏ k ∈ Finset.Ico j (j + f), ∏ p ∈ swBinPrimes c.stepInv k, (1 - (1 : ℝ) / ((p : ℝ) - 1))) ≤
            (checkVolumeRatioCert28.prodSurv binOf f j acc : ℝ) / (SW28 : ℝ) := by
        intro f
        induction f with
        | zero => intro j acc s _ hs _; simpa [checkVolumeRatioCert28.prodSurv] using hs
        | succ f ih =>
          intro j acc s hs0 hs hv
          unfold checkVolumeRatioCert28.prodSurv
          have hjv := hv j (Finset.mem_Ico.mpr ⟨le_rfl, by lia⟩)
          have hp_nn : 0 ≤ ∏ p ∈ swBinPrimes c.stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
            Finset.prod_nonneg fun p hp => by
              have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
              have : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
              linarith
          have hstep := ih (j + 1) (mulHi28 acc (binOf j).survHi28)
            (s * ∏ p ∈ swBinPrimes c.stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1)))
            (mul_nonneg hs0 hp_nn) (mulHi28_sound hs0 hp_nn hs hjv.survHi_ge)
            (fun k hk => hv k (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; lia,
              by have := (Finset.mem_Ico.mp hk).2; lia⟩))
          rw [mul_assoc] at hstep
          have hIco : (∏ p ∈ swBinPrimes c.stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
              ∏ k ∈ Finset.Ico (j + 1) (j + 1 + f), ∏ p ∈ swBinPrimes c.stepInv k, (1 - (1 : ℝ) / ((p : ℝ) - 1)) =
              ∏ k ∈ Finset.Ico j (j + (f + 1)), ∏ p ∈ swBinPrimes c.stepInv k, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
            rw [show j + 1 + f = j + (f + 1) by lia]
            exact (Finset.prod_eq_prod_Ico_succ_bot (by lia : j < j + (f + 1)) _).symm
          rwa [hIco] at hstep
      set surv28 := checkVolumeRatioCert28.prodSurv binOf (cutoff - c.zBin) (c.zBin + 1) SW28
      have hsurv_le :
          ∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ Z < (p : ℝ)),
            (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ (surv28 : ℝ) / (SW28 : ℝ) := by
        have h0 := hsurv_loop (cutoff - c.zBin) (c.zBin + 1) SW28 1 zero_le_one
          (by rw [div_self SW28_real_pos.ne'])
          (fun k hk => hvalid k (by simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; lia))
        rw [one_mul, show Finset.Ico (c.zBin + 1) (c.zBin + 1 + (cutoff - c.zBin)) =
          Finset.Icc (c.zBin + 1) cutoff by ext k; simp; lia] at h0
        rw [← Finset.prod_biUnion (binPrimes_pairwiseDisjoint_any c.stepInv hsi _)] at h0
        rw [← oddPrimes_Ioc_eq_biUnion_swBinPrimes hsi hzc] at h0
        by_cases hz0 : c.zBin = 0
        · have hZ1 : Z = 1 := by simp [Z, hz0]
          linarith
        · simpa [hz0, Z, zs] using h0

      cases hmf : missingFactorHi28 c cutoff missPrimes with
      | none => simp [hmf] at hchk
      | some mf28 =>
        simp only [hmf, bleInt_eq, decide_eq_true_eq] at hchk
        have hmf_le :
            ∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ)),
              ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (mf28 : ℝ) / (SW28 : ℝ) := by
          unfold missingFactorHi28 at hmf
          by_cases hcz : cutoff = c.zBin
          · simp only [hcz, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hmf
            subst hmf
            rw [div_self SW28_real_pos.ne']
            have hempty : (Finset.range (Nat.floor zs + 1)).filter
                (fun p => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ)) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro p hp
              have hf := Finset.mem_filter.mp hp
              have hp_le : (p : ℝ) ≤ zs :=
                (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hf.1))).trans
                  (Nat.floor_le (Real.exp_pos _).le)
              have hZeq : Z = zs := by dsimp only [Z, zs]; rw [show (g.cap - 1) / 3 = c.zBin from hcz]
              linarith [hf.2.2.2.2]
            simp [hempty]
          · simp only [beq_false_of_ne hcz, Bool.false_eq_true, ↓reduceIte] at hmf
            by_cases hbad2 : c.stepInv = 0 ∨ c.bDen = 0 ∨ c.zBin = 0
            · have hb2 : (c.stepInv == 0 || c.bDen == 0 || c.zBin == 0) = true := by
                rcases hbad2 with h1 | h2 | h3
                · simp [h1]
                · simp [h2]
                · simp [h3]
              simp only [hb2, ↓reduceIte] at hmf; exact absurd hmf (by simp)
            · push Not at hbad2
              rcases hbad2 with ⟨_, hbDen_ne, hzBin_ne⟩
              have hbDen_pos : 0 < c.bDen := Nat.pos_of_ne_zero hbDen_ne
              have hzBin_pos : 0 < c.zBin := Nat.pos_of_ne_zero hzBin_ne
              have hb2_fl : (c.stepInv == 0 || c.bDen == 0 || c.zBin == 0) = false := by
                simp [beq_false_of_ne hsi_ne, beq_false_of_ne hbDen_ne, beq_false_of_ne hzBin_ne]
              simp only [hb2_fl, Bool.false_eq_true, ↓reduceIte] at hmf
              by_cases hmp : missPrimes.isEmpty = false
              · simp only [hmp, Bool.not_false, ↓reduceIte] at hmf
                have hmp_ne : missPrimes ≠ [] := by intro h; simp [h] at hmp

                have hcp_spec : ∀ (ps : List ℕ) (prev prodAcc : ℕ) (massAcc : ℤ) (pLast prodStop : ℕ) (mass28 : ℤ),
                    0 ≤ massAcc →
                    (prev > 0 → Z < (prev : ℝ)) →
                    missingFactorHi28.checkPrimes (fun p => (SwSci18.normPos (expPosHi20 c.zBin c.stepInv).1 (expPosHi20 c.zBin c.stepInv).2).ltNat p)
                      prev ps prodAcc massAcc = some (pLast, prodStop, mass28) →
                    ps ≠ [] ∧
                    ps.getLast! = pLast ∧
                    prodStop = prodAcc * ps.prod ∧
                    (∀ p ∈ ps, 3 ≤ p ∧ Z < (p : ℝ)) ∧
                    (prev :: ps).Pairwise (· < ·) ∧
                    ((massAcc : ℝ) / (SW28 : ℝ)) * (ps.dropLast.map (fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - 2))).prod ≤
                      (mass28 : ℝ) / (SW28 : ℝ) := by
                  intro ps
                  induction ps with
                  | nil => intro _ _ _ _ _ _ _ _ hc; simp [missingFactorHi28.checkPrimes] at hc
                  | cons p rest ih =>
                    intro prev prodAcc massAcc pLast prodStop mass28 hma0 hprevZ hc
                    have hgtZ : ∀ x, (SwSci18.normPos (expPosHi20 c.zBin c.stepInv).1 (expPosHi20 c.zBin c.stepInv).2).ltNat x = true →
                        Z < (x : ℝ) := fun x hx => by
                      have hez := expPosHi20_sound hsi hz_mod
                      have hnorm := SwSci18.normPos_mem (expPosHi20 c.zBin c.stepInv).1 (expPosHi20 c.zBin c.stepInv).2 hez.2
                      exact lt_of_le_of_lt hnorm.2 (SwSci18.ltNat_sound hnorm.1 hx)
                    cases rest with
                    | nil =>
                      simp only [missingFactorHi28.checkPrimes] at hc
                      split_ifs at hc with hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hc
                      rcases hc with ⟨rfl, rfl, rfl⟩
                      simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, Bool.or_eq_true] at hcond
                      rcases hcond with ⟨⟨hp3, hltp⟩, hgz⟩
                      have hpZ : Z < (p : ℝ) := by
                        rcases hgz with hpr0 | hgx
                        · exact lt_trans (hprevZ hpr0) (by exact_mod_cast hltp)
                        · exact hgtZ p hgx
                      refine ⟨by simp, by simp, by simp, ?_, ?_, by simp⟩
                      · intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact ⟨hp3, hpZ⟩
                      · simp [hltp]
                    | cons p2 rest2 =>
                      simp only [missingFactorHi28.checkPrimes] at hc
                      split_ifs at hc with hcond
                      simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, Bool.or_eq_true] at hcond
                      rcases hcond with ⟨⟨hp3, hltp⟩, hgz⟩
                      have hpZ : Z < (p : ℝ) := by
                        rcases hgz with hpr0 | hgx
                        · exact lt_trans (hprevZ hpr0) (by exact_mod_cast hltp)
                        · exact hgtZ p hgx
                      have hp2_pos : (0 : ℤ) < ((p - 2 : ℕ) : ℤ) := by lia
                      have hm'_nn : 0 ≤ ceilDiv (massAcc * ((p - 1 : ℕ) : ℤ)) ((p - 2 : ℕ) : ℤ) := by
                        have hcd := le_ceilDiv_real (massAcc * ((p - 1 : ℕ) : ℤ)) hp2_pos
                        have hnn : (0 : ℝ) ≤ ((massAcc * ((p - 1 : ℕ) : ℤ) : ℤ) : ℝ) / (((p - 2 : ℕ) : ℤ) : ℝ) :=
                          div_nonneg (by exact_mod_cast mul_nonneg hma0 (Nat.cast_nonneg _)) (by exact_mod_cast hp2_pos.le)
                        exact_mod_cast hnn.trans hcd
                      have hrec := ih p (prodAcc * p) _ pLast prodStop mass28 hm'_nn (fun _ => hpZ) hc
                      rcases hrec with ⟨hne, hlast, hprod, hall, hpw, hbd⟩
                      refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
                      · simpa [List.getLast!] using hlast
                      · rw [hprod]; simp only [List.prod_cons]; ring
                      · intro q hq
                        rcases List.mem_cons.mp hq with rfl | hr
                        · exact ⟨hp3, hpZ⟩
                        · exact hall q hr
                      · rw [List.pairwise_cons] at hpw ⊢
                        refine ⟨fun x hx => ?_, List.pairwise_cons.mpr hpw⟩
                        rcases List.mem_cons.mp hx with rfl | hr
                        · exact hltp
                        · exact lt_trans hltp (hpw.1 x hr)
                      · simp only [List.dropLast_cons_of_ne_nil (by simp : p2 :: rest2 ≠ []), List.map_cons, List.prod_cons]
                        have hstep_m : ((massAcc : ℝ) / (SW28 : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
                            ((ceilDiv (massAcc * ((p - 1 : ℕ) : ℤ)) ((p - 2 : ℕ) : ℤ) : ℤ) : ℝ) / (SW28 : ℝ) := by
                          have hcd := le_ceilDiv_real (massAcc * ((p - 1 : ℕ) : ℤ)) hp2_pos
                          push_cast at hcd
                          have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by lia)
                          have hp2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := Nat.cast_sub (by lia)
                          rw [hp1, hp2] at hcd
                          rw [le_div_iff₀ SW28_real_pos]
                          calc ((massAcc : ℝ) / (SW28 : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) * (SW28 : ℝ)
                              = (massAcc : ℝ) * ((p : ℝ) - 1) / ((p : ℝ) - 2) := by field_simp [SW28_real_pos.ne']
                            _ ≤ _ := hcd
                        have htail_nn : 0 ≤ ((p2 :: rest2).dropLast.map (fun x : ℕ => ((x : ℝ) - 1) / ((x : ℝ) - 2))).prod :=
                          List.prod_nonneg fun y hy => by
                            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
                            have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hall q (List.dropLast_subset _ hq)).1
                            exact div_nonneg (by linarith) (by linarith)
                        calc ((massAcc : ℝ) / (SW28 : ℝ)) * ((((p : ℝ) - 1) / ((p : ℝ) - 2)) * _)
                            = (((massAcc : ℝ) / (SW28 : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) * _ := by ring
                          _ ≤ (((ceilDiv (massAcc * ((p - 1 : ℕ) : ℤ)) ((p - 2 : ℕ) : ℤ) : ℤ) : ℝ) / (SW28 : ℝ)) * _ :=
                              mul_le_mul_of_nonneg_right hstep_m htail_nn
                          _ ≤ (mass28 : ℝ) / (SW28 : ℝ) := hbd
                cases hcp : missingFactorHi28.checkPrimes
                    (fun p => (SwSci18.normPos (expPosHi20 c.zBin c.stepInv).1 (expPosHi20 c.zBin c.stepInv).2).ltNat p)
                    0 missPrimes 1 SW28 with
                | none => simp [hcp] at hmf
                | some res =>
                  rcases res with ⟨pLast, prodStop, mass28⟩
                  simp only [hcp] at hmf
                  split_ifs at hmf with hok
                  simp only [Option.some.injEq] at hmf
                  subst hmf
                  obtain ⟨_, hlast_eq, hprod_eq, hall, hpw, hbd⟩ := hcp_spec missPrimes 0 1 SW28 pLast prodStop mass28
                    SW28_pos.le (by intro h; lia) hcp
                  rw [div_self SW28_real_pos.ne', one_mul] at hbd
                  have hsplit : missPrimes = missPrimes.dropLast ++ [pLast] := by
                    rw [← hlast_eq]
                    have hgl : missPrimes.getLast! = missPrimes.getLast hmp_ne := by
                      cases missPrimes with | nil => contradiction | cons _ _ => rfl
                    rw [hgl, List.dropLast_append_getLast hmp_ne]
                  have hstop : Real.exp ((c.bNum : ℝ) / (c.bDen : ℝ)) ≤ (((missPrimes.dropLast.prod * pLast : ℕ) : ℝ)) ∨
                      zs < (pLast : ℝ) := by
                    simp only [Bool.or_eq_true] at hok
                    rcases hok with h1 | h2
                    · left
                      have heb := expPosHi20_sound hbDen_pos hb_mod
                      have hnorm := SwSci18.normPos_mem (expPosHi20 c.bNum c.bDen).1 (expPosHi20 c.bNum c.bDen).2 heb.2
                      have hle := hnorm.2.trans (SwSci18.leNat_sound hnorm.1 h1)
                      have hpeq : prodStop = missPrimes.dropLast.prod * pLast := by
                        rw [hprod_eq, one_mul]; conv_lhs => rw [hsplit]; simp
                      rwa [← hpeq]
                    · right
                      have hec := expPosHi20_sound hsi hcut_mod
                      have hnorm := SwSci18.normPos_mem (expPosHi20 cutoff c.stepInv).1 (expPosHi20 cutoff c.stepInv).2 hec.2
                      exact lt_of_le_of_lt hnorm.2 (SwSci18.ltNat_sound hnorm.1 h2)
                  have hmb := missing_factor_list_bound heven hN_pos hz2 hlogN missPrimes.dropLast pLast
                    (fun p hp => hall p (List.dropLast_subset _ hp))
                    (hall pLast (by rw [hsplit]; simp))
                    (hsplit ▸ (List.pairwise_cons.mp hpw).2)
                    (fun q hq h3 hqZ hql => hMissConsec hmp_ne q hq h3 hqZ (hlast_eq.symm ▸ hql))
                    hstop
                  exact hmb.trans hbd
              ·
                simp only [hmp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmf
                set szHi := expNegHi22 c.zBin c.stepInv
                by_cases hsz : SW22 ≤ 2 * szHi
                · simp only [bleInt_eq, decide_eq_true hsz, ↓reduceIte] at hmf; exact absurd hmf (by simp)
                · simp only [bleInt_eq, decide_eq_false hsz, Bool.false_eq_true, ↓reduceIte] at hmf
                  set ratio := ceilDiv (szHi * SW22) (SW22 - 2 * szHi)
                  set bQ : RatQ := ⟨c.bNum, c.bDen⟩
                  set zQ : RatQ := ⟨c.zBin, c.stepInv⟩
                  set bz22 := ceilDiv ((bQ.div zQ).num * SW22) ((bQ.div zQ).den : ℤ)
                  set expo := mulHi22 bz22 ratio
                  by_cases hbig : SW22 * 4000 ≤ expo
                  · simp only [decide_eq_true hbig, ↓reduceIte] at hmf; exact absurd hmf (by simp)
                  · simp only [decide_eq_false hbig, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hmf
                    subst hmf
                    have hzlog_gt : Real.log 2 < (c.zBin : ℝ) / (c.stepInv : ℝ) := by
                      have h2lt : (2 : ℝ) < Z := by
                        have hsz_le := expNegHi22_sound c.zBin hsi
                        have hhalf : Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))) < 1 / 2 := by
                          have hlt22 : (2 * szHi : ℝ) < (SW22 : ℝ) := by exact_mod_cast (by lia : 2 * szHi < SW22)
                          have : (szHi : ℝ) / (SW22 : ℝ) < 1 / 2 := by rw [div_lt_div_iff₀ SW22_real_pos (by norm_num)]; linarith
                          exact lt_of_le_of_lt hsz_le this
                        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)] at hhalf
                        simpa [Z] using hhalf
                      rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact h2lt
                    have hana := missing_factor_analytic_bound hN_pos (zs := zs) hzlog_gt hlogN
                    refine hana.trans ?_
                    have hsz_le := expNegHi22_sound c.zBin hsi
                    have hden_pos : (0 : ℤ) < SW22 - 2 * szHi := by lia
                    have hden_le : (SW22 - 2 * szHi : ℝ) / (SW22 : ℝ) ≤ 1 - 2 * Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))) := by
                      have : (SW22 - 2 * szHi : ℝ) / (SW22 : ℝ) = 1 - 2 * ((szHi : ℝ) / (SW22 : ℝ)) := by
                        field_simp [SW22_real_pos.ne']
                      linarith
                    have hratio_le : Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))) /
                        (1 - 2 * Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ)))) ≤ (ratio : ℝ) / (SW22 : ℝ) := by
                      have hcd := le_ceilDiv_real (szHi * SW22) hden_pos
                      push_cast at hcd
                      have h1m_pos : 0 < (SW22 - 2 * szHi : ℝ) / (SW22 : ℝ) :=
                        div_pos (by exact_mod_cast hden_pos) SW22_real_pos
                      calc Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))) / (1 - 2 * Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))))
                          ≤ ((szHi : ℝ) / (SW22 : ℝ)) / ((SW22 - 2 * szHi : ℝ) / (SW22 : ℝ)) :=
                            div_le_div₀ ((Real.exp_pos _).le.trans hsz_le) hsz_le h1m_pos hden_le
                        _ = ((szHi : ℝ) * (SW22 : ℝ) / ((SW22 : ℝ) - 2 * (szHi : ℝ))) / (SW22 : ℝ) := by
                            field_simp [SW22_real_pos.ne', (by exact_mod_cast hden_pos : (0 : ℝ) < (SW22 : ℝ) - 2 * (szHi : ℝ)).ne']
                        _ ≤ (ratio : ℝ) / (SW22 : ℝ) := div_le_div_of_nonneg_right hcd SW22_real_pos.le
                    have hbz_val : (bQ.div zQ).val = ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.zBin : ℝ) / (c.stepInv : ℝ)) := by
                      rw [RatQ.div_val (show bQ.WF from hbDen_pos) (show zQ.WF from hsi)
                        (by dsimp [zQ]; exact Int.natCast_ne_zero.mpr hzBin_ne)]
                      simp [bQ, zQ, RatQ.val]
                    have hbz_wf : (bQ.div zQ).WF := RatQ.div_wf _ _
                    have hbz_le : ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.zBin : ℝ) / (c.stepInv : ℝ)) ≤
                        (bz22 : ℝ) / (SW22 : ℝ) := by
                      rw [← hbz_val]
                      have hcd := le_ceilDiv_real ((bQ.div zQ).num * SW22) (Int.natCast_pos.mpr hbz_wf)
                      push_cast at hcd
                      rw [le_div_iff₀ SW22_real_pos]
                      calc (bQ.div zQ).val * (SW22 : ℝ)
                          = ((bQ.div zQ).num : ℝ) * (SW22 : ℝ) / ((bQ.div zQ).den : ℝ) := by unfold RatQ.val; ring
                        _ ≤ (bz22 : ℝ) := hcd
                    have hbz_nn : 0 ≤ ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.zBin : ℝ) / (c.stepInv : ℝ)) := by
                      have hb_nn : 0 ≤ (c.bNum : ℝ) / (c.bDen : ℝ) := (Real.log_nonneg (by exact_mod_cast hN_pos)).trans hlogN
                      positivity
                    have hrat_nn : 0 ≤ Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))) /
                        (1 - 2 * Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ)))) := by
                      have : 0 < 1 - 2 * Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))) :=
                        lt_of_lt_of_le (div_pos (by exact_mod_cast hden_pos) SW22_real_pos) hden_le
                      positivity
                    have hexpo_le : (((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.zBin : ℝ) / (c.stepInv : ℝ))) *
                        (Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))) /
                          (1 - 2 * Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))))) ≤
                        (expo : ℝ) / (SW22 : ℝ) := by
                      unfold expo mulHi22
                      have hcd := le_ceilDiv_real (bz22 * ratio) SW22_pos
                      push_cast at hcd
                      calc _ ≤ ((bz22 : ℝ) / (SW22 : ℝ)) * ((ratio : ℝ) / (SW22 : ℝ)) :=
                            mul_le_mul hbz_le hratio_le hrat_nn (hbz_nn.trans hbz_le)
                        _ = ((bz22 : ℝ) * (ratio : ℝ) / (SW22 : ℝ)) / (SW22 : ℝ) := by ring
                        _ ≤ _ := div_le_div_of_nonneg_right hcd SW22_real_pos.le
                    have hexpo_nn : 0 ≤ expo := by
                      have : (0 : ℝ) ≤ (expo : ℝ) / (SW22 : ℝ) := (mul_nonneg hbz_nn hrat_nn).trans hexpo_le
                      have : (0 : ℝ) ≤ (expo : ℝ) := (div_nonneg_iff.mp this).elim And.left
                        (fun ⟨_, h⟩ => absurd SW22_real_pos (not_lt.mpr h))
                      exact_mod_cast this
                    have hexpo_cast : ((expo.toNat : ℕ) : ℝ) / (SW_PREC : ℝ) = (expo : ℝ) / (SW22 : ℝ) := by
                      rw [show (SW_PREC : ℝ) = (SW22 : ℝ) by exact_mod_cast SW_PREC_eq_SW22]
                      exact_mod_cast congrArg (· / (SW22 : ℝ)) (show ((expo.toNat : ℕ) : ℝ) = (expo : ℝ) by
                        exact_mod_cast Int.toNat_of_nonneg hexpo_nn)
                    refine (Real.exp_le_exp.mpr hexpo_le).trans ?_
                    rw [← hexpo_cast]
                    have hmod_expo : 16 * expo.toNat ≤ SW_PREC * 2 ^ 16 := by
                      have h1 : (expo.toNat : ℤ) < (SW_PREC : ℤ) * 4000 := by
                        rw [SW_PREC_eq_SW22, Int.toNat_of_nonneg hexpo_nn]; lia
                      have h2 : expo.toNat < SW_PREC * 4000 := by exact_mod_cast h1
                      lia
                    exact expPosHi28_sound SW_PREC_pos hmod_expo

        rw [sieveVolume_ratio_split heven hz2 hZzs]
        have hs_nn : 0 ≤ ∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ Z < (p : ℝ)),
            (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
          Finset.prod_nonneg fun p hp => by
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
            have : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            linarith
        have hm_nn : 0 ≤ ∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ)),
            ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
          Finset.prod_nonneg fun p hp => by
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
            exact div_nonneg (by linarith) (by linarith)
        have hmul := mulHi28_sound hs_nn hm_nn hsurv_le hmf_le
        have hcd := le_ceilDiv_real (mulHi28 surv28 mf28) SW18_pos
        have hS28 : (SW28 : ℝ) = (SW18 : ℝ) * (SCALE : ℝ) := by
          rw [mul_comm]; exact_mod_cast SW28_eq_SCALE_mul_SW18
        calc _ ≤ (mulHi28 surv28 mf28 : ℝ) / (SW28 : ℝ) := hmul
          _ = ((mulHi28 surv28 mf28 : ℝ) / (SW18 : ℝ)) / (SCALE : ℝ) := by rw [hS28, div_div]
          _ ≤ (ceilDiv (mulHi28 surv28 mf28) SW18 : ℝ) / (SCALE : ℝ) :=
              div_le_div_of_nonneg_right hcd SCALE_real_pos.le
          _ ≤ (g.volumeRatioHi : ℝ) / (SCALE : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hchk) SCALE_real_pos.le

def elemSymReal (g : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | p :: rest, r + 1 => elemSymReal g rest (r + 1) + g p * elemSymReal g rest r

theorem elemSymReal_nonneg {g : ℕ → ℝ} (ps : List ℕ) (hg : ∀ p ∈ ps, 0 ≤ g p) (r : ℕ) :
    0 ≤ elemSymReal g ps r := by
  induction ps generalizing r with
  | nil => cases r <;> simp [elemSymReal]
  | cons p rest ih =>
    cases r with
    | zero => simp [elemSymReal]
    | succ r =>
      unfold elemSymReal
      exact add_nonneg (ih (fun q hq => hg q (List.mem_cons_of_mem p hq)) (r + 1))
        (mul_nonneg (hg p (by simp)) (ih (fun q hq => hg q (List.mem_cons_of_mem p hq)) r))

theorem elemSymReal_eq_zero_of_gt {g : ℕ → ℝ} (ps : List ℕ) {r : ℕ} (hr : ps.length < r) :
    elemSymReal g ps r = 0 := by
  induction ps generalizing r with
  | nil => cases r with | zero => simp at hr | succ r => rfl
  | cons p rest ih =>
    cases r with
    | zero => simp at hr
    | succ r =>
      simp only [List.length_cons] at hr
      unfold elemSymReal
      rw [ih (by lia), ih (by lia), mul_zero, add_zero]

@[simp] theorem elemSymReal_zero (g : ℕ → ℝ) (ps : List ℕ) : elemSymReal g ps 0 = 1 := by
  cases ps <;> rfl

theorem elemSymReal_append (g : ℕ → ℝ) (l₁ l₂ : List ℕ) (r : ℕ) :
    elemSymReal g (l₁ ++ l₂) r =
      ∑ k ∈ Finset.range (r + 1), elemSymReal g l₁ k * elemSymReal g l₂ (r - k) := by
  induction l₁ generalizing r with
  | nil =>
    cases r with
    | zero => simp [elemSymReal]
    | succ r =>
      rw [Finset.sum_range_succ']
      simp [elemSymReal]
  | cons p rest ih =>
    cases r with
    | zero => simp [elemSymReal_zero]
    | succ r =>
      simp only [List.cons_append, elemSymReal, ih (r + 1), ih r]
      have hL1 : ∑ k ∈ Finset.range (r + 2), elemSymReal g rest k * elemSymReal g l₂ (r + 1 - k) =
          (∑ k ∈ Finset.range (r + 1), elemSymReal g rest (k + 1) * elemSymReal g l₂ (r + 1 - (k + 1))) +
          elemSymReal g rest 0 * elemSymReal g l₂ (r + 1 - 0) := Finset.sum_range_succ' _ (r + 1)
      have hR1 : ∑ k ∈ Finset.range (r + 2), elemSymReal g (p :: rest) k * elemSymReal g l₂ (r + 1 - k) =
          (∑ k ∈ Finset.range (r + 1), elemSymReal g (p :: rest) (k + 1) * elemSymReal g l₂ (r + 1 - (k + 1))) +
          elemSymReal g (p :: rest) 0 * elemSymReal g l₂ (r + 1 - 0) := Finset.sum_range_succ' _ (r + 1)
      rw [hL1, hR1]
      simp only [elemSymReal_zero, one_mul, Nat.sub_zero, Finset.mul_sum]
      have hstep : (∑ k ∈ Finset.range (r + 1), elemSymReal g rest (k + 1) * elemSymReal g l₂ (r + 1 - (k + 1))) +
          ∑ k ∈ Finset.range (r + 1), g p * (elemSymReal g rest k * elemSymReal g l₂ (r - k)) =
          ∑ k ∈ Finset.range (r + 1), elemSymReal g (p :: rest) (k + 1) * elemSymReal g l₂ (r + 1 - (k + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Nat.succ_sub_succ_eq_sub, elemSymReal]; ring
      linarith

private lemma pow_add_ge_lin {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (n : ℕ) :
    s ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * x * s ^ n ≤ (s + x) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (s + x) ^ (n + 1) * (s + x) = (s + x) ^ (n + 2) := (pow_succ (s + x) (n + 1)).symm
    rw [← hmul]
    have h1 := mul_le_mul_of_nonneg_right ih (add_nonneg hs hx)
    have h2 : 0 ≤ ((n + 1 : ℕ) : ℝ) * x ^ 2 * s ^ n := by positivity
    push_cast at h1 ⊢
    calc s ^ (n + 2) + ((n : ℝ) + 1 + 1) * x * s ^ (n + 1)
        ≤ (s ^ (n + 1) + ((n : ℝ) + 1) * x * s ^ n) * (s + x) := by
          have : (s ^ (n + 1) + ((n : ℝ) + 1) * x * s ^ n) * (s + x) -
              (s ^ (n + 2) + ((n : ℝ) + 1 + 1) * x * s ^ (n + 1)) =
              ((n : ℝ) + 1) * x ^ 2 * s ^ n := by rw [pow_succ s (n + 1), pow_succ s n]; ring
          linarith [show 0 ≤ ((n : ℝ) + 1) * x ^ 2 * s ^ n by positivity]
      _ ≤ (s + x) ^ (n + 1) * (s + x) := h1

theorem elemSymReal_le_pow_div_factorial {g : ℕ → ℝ} (ps : List ℕ) (hg : ∀ p ∈ ps, 0 ≤ g p) (r : ℕ) :
    elemSymReal g ps r ≤ ((ps.map g).sum) ^ r / (r.factorial : ℝ) := by
  induction ps generalizing r with
  | nil => cases r <;> simp [elemSymReal]
  | cons p rest ih =>
    cases r with
    | zero => simp [elemSymReal]
    | succ r =>
      unfold elemSymReal
      have hgp : 0 ≤ g p := hg p (by simp)
      have hrest : ∀ q ∈ rest, 0 ≤ g q := fun q hq => hg q (List.mem_cons_of_mem p hq)
      set S := (rest.map g).sum
      have hS0 : 0 ≤ S := List.sum_nonneg fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact hrest q hq
      have h1 := ih hrest (r + 1)
      have h2 := ih hrest r
      have hfac : (((r + 1).factorial : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_pos : (0 : ℝ) < (((r + 1).factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hrf_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      simp only [List.map_cons, List.sum_cons]
      calc elemSymReal g rest (r + 1) + g p * elemSymReal g rest r
          ≤ S ^ (r + 1) / (((r + 1).factorial : ℕ) : ℝ) + g p * (S ^ r / (r.factorial : ℝ)) := add_le_add h1 (mul_le_mul_of_nonneg_left h2 hgp)
        _ = (S ^ (r + 1) + ((r + 1 : ℕ) : ℝ) * g p * S ^ r) / (((r + 1).factorial : ℕ) : ℝ) := by
            rw [hfac]; field_simp [hrf_pos.ne', (by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0)]
        _ ≤ (S + g p) ^ (r + 1) / (((r + 1).factorial : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (pow_add_ge_lin hS0 hgp r) hfac_pos.le
        _ = (g p + S) ^ (r + 1) / (((r + 1).factorial : ℕ) : ℝ) := by rw [add_comm]

lemma swMinCap_ge_one {side r cost : ℕ} (hr : 1 ≤ r) (_hc : 0 < cost) :
    r * cost ≤ swMinCap side r cost := by
  unfold swMinCap
  split_ifs with h0 h1
  · have h : r ≤ 2 * ((r - 1) / 2) + 3 := by lia
    nlinarith
  · have hr1 : r = 1 := by simpa using h1
    subst hr1; simp
  · have h : r ≤ 2 * ((r - 2) / 2) + 4 := by lia
    nlinarith

private lemma prod_one_sub_le_one {g : ℕ → ℝ} (tl : List ℕ) (htl : ∀ q ∈ tl, 0 ≤ g q ∧ g q < 1) :
    (tl.map (fun q => 1 - g q)).prod ≤ 1 := by
  induction tl with
  | nil => simp
  | cons q t ih =>
    simp only [List.map_cons, List.prod_cons]
    have hq := htl q (by simp)
    have ht1 := ih (fun x hx => htl x (List.mem_cons_of_mem q hx))
    have ht0 : 0 ≤ (t.map (fun q => 1 - g q)).prod := List.prod_nonneg fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; linarith [(htl y (List.mem_cons_of_mem q hy)).2]
    nlinarith

theorem rosserExpectedGap_sameCost_le {g : ℕ → ℝ} {c : ℕ} (hc : 0 < c)
    (ps : List ℕ) (rest : List (ℕ × ℕ))
    (hps : ∀ p ∈ ps, 0 ≤ g p ∧ g p < 1)
    (hrest : ∀ q ∈ rest, 0 ≤ g q.1 ∧ g q.1 < 1) :
    let tp0 := (rosserExpectedGap g rest).1
    let tm0 := (rosserExpectedGap g rest).2
    let S := (ps.map (fun p => 1 - g p)).prod
    let e := rosserExpectedGap g (ps.map (fun p => (p, c)) ++ rest)
    (∀ k, e.1 k ≤ (1 / S) * (tp0 k + ∑ r ∈ Finset.Icc 1 ps.length, elemSymReal g ps r *
      ((if swMinCap 0 r c ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * c) else 0) +
       (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) c) ≤ k ∧ k < (r + 2) * c + 1 then 1 else 0)))) ∧
    (∀ k, e.2 k ≤ (1 / S) * (tm0 k + ∑ r ∈ Finset.Icc 1 ps.length, elemSymReal g ps r *
      ((if swMinCap 1 r c ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * c) else 0) +
       (if r % 2 = 0 ∧ swMinCap 1 (r - 1) c ≤ k ∧ k < (r + 2) * c + 1 then 1 else 0)))) := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
    have hgp := hps p (by simp)
    have htl := fun q hq => hps q (List.mem_cons_of_mem p hq)
    obtain ⟨ih0, ih1⟩ := ih htl
    have h1m : 0 < 1 - g p := by linarith [hgp.2]
    set tp0 := (rosserExpectedGap g rest).1
    set tm0 := (rosserExpectedGap g rest).2
    have hnn0 := rosserExpectedGap_nonneg rest hrest
    set Stl := (tl.map (fun q => 1 - g q)).prod
    have hStl_pos : 0 < Stl := List.prod_pos fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; linarith [(htl q hq).2]
    have hStl_le1 : Stl ≤ 1 := prod_one_sub_le_one tl htl
    have hS_eq : ((p :: tl).map (fun q => 1 - g q)).prod = (1 - g p) * Stl := by simp [Stl]
    have he_nn : ∀ r, 0 ≤ elemSymReal g tl r := fun r => elemSymReal_nonneg tl (fun q hq => (htl q hq).1) r
    have he_zero : elemSymReal g tl (tl.length + 1) = 0 := elemSymReal_eq_zero_of_gt tl (by lia)

    have hsplit_sum : ∀ (F : ℕ → ℝ),
        ∑ r ∈ Finset.Icc 1 (tl.length + 1), elemSymReal g (p :: tl) r * F r =
          (∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F r) +
          g p * F 1 +
          g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F (r + 1) := by
      intro F
      have hIcc1 : Finset.Icc 1 (tl.length + 1) = insert (tl.length + 1) (Finset.Icc 1 tl.length) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      have hterm : ∀ r ∈ Finset.Icc 1 (tl.length + 1),
          elemSymReal g (p :: tl) r * F r =
          elemSymReal g tl r * F r + g p * (elemSymReal g tl (r - 1) * F r) := fun r hr => by
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr1
        simp only [elemSymReal, Nat.add_sub_cancel]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∑ r ∈ Finset.Icc 1 (tl.length + 1), elemSymReal g tl r * F r =
          ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F r := by
        rw [hIcc1, Finset.sum_insert (by simp), he_zero, zero_mul, zero_add]
      have h2 : ∑ r ∈ Finset.Icc 1 (tl.length + 1), elemSymReal g tl (r - 1) * F r =
          F 1 + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F (r + 1) := by
        have hIcc0 : Finset.Icc 1 (tl.length + 1) = insert 1 ((Finset.Icc 1 tl.length).image (· + 1)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hr1 : r = 1
            · left; exact hr1
            · right; exact ⟨r - 1, ⟨by lia, by lia⟩, by lia⟩
          · rintro (rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> lia
        rw [hIcc0, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; lia)]
        simp only [Nat.sub_self, elemSymReal_zero, one_mul, Nat.add_sub_cancel]
      rw [h1, h2]; ring
    dsimp only
    simp only [List.map_cons, List.cons_append, rosserExpectedGap, List.length_cons]
    constructor
    ·
      intro k
      let F0 : ℕ → ℝ := fun r =>
        (if swMinCap 0 r c ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * c) else 0) +
        (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) c) ≤ k ∧ k < (r + 2) * c + 1 then 1 else 0)
      let F1 : ℕ → ℝ := fun r =>
        (if swMinCap 1 r c ≤ k - c then (if r % 2 = 1 then tp0 else tm0) (k - c - r * c) else 0) +
        (if r % 2 = 0 ∧ swMinCap 1 (r - 1) c ≤ k - c ∧ k - c < (r + 2) * c + 1 then 1 else 0)
      change (if c ≤ k ∧ 3 * c < k then _ else _) ≤
        1 / ((1 - g p) * Stl) * (tp0 k + ∑ r ∈ Finset.Icc 1 (tl.length + 1), elemSymReal g (p :: tl) r * F0 r)
      rw [hsplit_sum F0]
      split_ifs with hacc
      ·
        have hF0_1 : F0 1 = tm0 (k - c) := by
          rcases hacc with ⟨_, h3c⟩
          have hm1 : swMinCap 0 1 c = 3 * c + 1 := by simp [swMinCap]
          have hk1 : swMinCap 0 1 c ≤ k := by rw [hm1]; lia
          have hnot : ¬ k ≤ 3 * c := by lia
          simp [F0, hk1, hnot]
        have hF1_le : ∀ r ∈ Finset.Icc 1 tl.length, F1 r ≤ F0 (r + 1) := by
          intro r hr
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          dsimp [F1, F0]
          have hsub : k - c - r * c = k - (r + 1) * c := by rw [add_mul, one_mul, Nat.sub_sub, add_comm]
          have hA : (if swMinCap 1 r c ≤ k - c then (if r % 2 = 1 then tp0 else tm0) (k - c - r * c) else 0) ≤
              (if swMinCap 0 (r + 1) c ≤ k then (if (r + 1) % 2 = 1 then tm0 else tp0) (k - (r + 1) * c) else 0) := by
            have hcap_iff : swMinCap 1 r c ≤ k - c ↔ swMinCap 0 (r + 1) c ≤ k := by
              unfold swMinCap
              rcases hacc with ⟨_, h3c⟩
              by_cases hr_eq1 : r = 1
              · subst hr_eq1; simp; lia
              · have h1 : (r == 1) = false := beq_false_of_ne hr_eq1
                simp only [h1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Nat.add_sub_cancel]
                have hadd : (2 * ((r - 2) / 2) + 4) * c + 1 + c = (2 * (r / 2) + 3) * c + 1 := by
                  have : 2 * ((r - 2) / 2) + 5 = 2 * (r / 2) + 3 := by lia
                  nlinarith
                lia
            by_cases hcond : swMinCap 1 r c ≤ k - c
            · have hcond' : swMinCap 0 (r + 1) c ≤ k := hcap_iff.mp hcond
              simp only [hcond, hcond', ↓reduceIte, hsub]
              by_cases hodd : r % 2 = 1
              · have hev : (r + 1) % 2 ≠ 1 := by lia
                simp [hodd, hev]
              · have hodd' : (r + 1) % 2 = 1 := by lia
                simp [hodd, hodd']
            · have hcond' : ¬ swMinCap 0 (r + 1) c ≤ k := fun h => hcond (hcap_iff.mpr h)
              simp [hcond, hcond']
          have hB : (if r % 2 = 0 ∧ swMinCap 1 (r - 1) c ≤ k - c ∧ k - c < (r + 2) * c + 1 then (1 : ℝ) else 0) ≤
              (if (r + 1) % 2 = 1 ∧ (if r + 1 = 1 then 0 else swMinCap 0 (r + 1 - 1) c) ≤ k ∧ k < (r + 1 + 2) * c + 1 then 1 else 0) := by
            by_cases h1 : r % 2 = 0 ∧ swMinCap 1 (r - 1) c ≤ k - c ∧ k - c < (r + 2) * c + 1
            · have h2 : (r + 1) % 2 = 1 ∧ (if r + 1 = 1 then 0 else swMinCap 0 (r + 1 - 1) c) ≤ k ∧ k < (r + 1 + 2) * c + 1 := by
                rcases h1 with ⟨hev, hle, hlt⟩
                have hck : c ≤ k := hacc.1
                refine ⟨by lia, ?_, by lia⟩
                simp only [show r + 1 ≠ 1 by lia, ↓reduceIte, Nat.add_sub_cancel]
                have hr2 : 2 ≤ r := by lia
                unfold swMinCap at hle ⊢
                by_cases hr2eq : r = 2
                · subst hr2eq; simp at hle ⊢; lia
                · have hne : (r - 1 == 1) = false := beq_false_of_ne (by lia)
                  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hle
                  have hle' : (2 * ((r - 1 - 2) / 2) + 4) * c + 1 + c ≤ k := by lia
                  have h2eq : 2 * ((r - 1 - 2) / 2) + 4 + 1 = 2 * ((r - 1) / 2) + 3 := by lia
                  have hmul : (2 * ((r - 1 - 2) / 2) + 4) * c + 1 + c = (2 * ((r - 1) / 2) + 3) * c + 1 := by nlinarith
                  lia
              simp only [h1, h2, le_refl]
            · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
          exact add_le_add hA hB
        have hstep : (rosserExpectedGap g (tl.map (fun q => (q, c)) ++ rest)).1 k +
            g p * (rosserExpectedGap g (tl.map (fun q => (q, c)) ++ rest)).2 (k - c) ≤
            (1 / Stl) * (tp0 k + (∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 r) +
              g p * F0 1 + g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 (r + 1)) := by
          have h0 := ih0 k
          have h1 := ih1 (k - c)
          have hsum_le : ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F1 r ≤
              ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 (r + 1) :=
            Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hF1_le r hr) (he_nn r)
          calc _ ≤ (1 / Stl) * (tp0 k + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 r) +
                  g p * ((1 / Stl) * (tm0 (k - c) + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F1 r)) := add_le_add h0 (mul_le_mul_of_nonneg_left h1 hgp.1)
            _ = (1 / Stl) * (tp0 k + (∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 r) +
                  g p * F0 1 + g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F1 r) := by
                rw [hF0_1]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [hgp.1]) (by positivity)
        rw [div_le_iff₀ h1m]
        have heq : 1 / ((1 - g p) * Stl) *
            (tp0 k + ((∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 r) + g p * F0 1 +
              g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 (r + 1))) * (1 - g p) =
            (1 / Stl) * (tp0 k + (∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 r) +
              g p * F0 1 + g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 (r + 1)) := by
          field_simp [h1m.ne', hStl_pos.ne']; ring
        rw [heq]; exact hstep
      ·
        have hk3 : k ≤ 3 * c := by lia
        have hF0_1 : 1 ≤ F0 1 := by
          have h0 : 0 ≤ (if swMinCap 0 1 c ≤ k then tm0 (k - c) else 0) := by
            split_ifs
            · exact hnn0.2 _
            · exact le_rfl
          simp [F0, hk3]
          linarith
        have hF0_nn : ∀ r, 0 ≤ F0 r := fun r => by
          dsimp [F0]
          refine add_nonneg ?_ ?_
          · split_ifs; exact hnn0.2 _; exact hnn0.1 _; exact le_rfl
          · split_ifs <;> norm_num
        have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 (r + 1) :=
          Finset.sum_nonneg fun r _ => mul_nonneg (he_nn r) (hF0_nn (r + 1))
        have hgp_le : g p ≤ (1 / Stl) * (g p * F0 1) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hStl_pos]
          nlinarith [hgp.1, hStl_le1, hF0_1]
        have h0 := ih0 k
        rw [div_le_iff₀ h1m]
        have heq : 1 / ((1 - g p) * Stl) *
            (tp0 k + ((∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 r) + g p * F0 1 +
              g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 (r + 1))) * (1 - g p) =
            (1 / Stl) * (tp0 k + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 r) +
            (1 / Stl) * (g p * F0 1) +
            (1 / Stl) * (g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 (r + 1)) := by
          field_simp [h1m.ne', hStl_pos.ne']; ring
        rw [heq]
        have h3nn : 0 ≤ (1 / Stl) * (g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 (r + 1)) :=
          mul_nonneg (by positivity) (mul_nonneg hgp.1 hsum_nn)
        linarith
    ·
      intro k
      let G1 : ℕ → ℝ := fun r =>
        (if swMinCap 1 r c ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * c) else 0) +
        (if r % 2 = 0 ∧ swMinCap 1 (r - 1) c ≤ k ∧ k < (r + 2) * c + 1 then 1 else 0)
      let G0 : ℕ → ℝ := fun r =>
        (if swMinCap 0 r c ≤ k - c then (if r % 2 = 1 then tm0 else tp0) (k - c - r * c) else 0) +
        (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) c) ≤ k - c ∧ k - c < (r + 2) * c + 1 then 1 else 0)
      change (if c ≤ k then _ else _) ≤
        1 / ((1 - g p) * Stl) * (tm0 k + ∑ r ∈ Finset.Icc 1 (tl.length + 1), elemSymReal g (p :: tl) r * G1 r)
      rw [hsplit_sum G1]
      have hG1_nn : ∀ r, 0 ≤ G1 r := fun r => by
        dsimp [G1]
        refine add_nonneg ?_ ?_
        · split_ifs; exact hnn0.1 _; exact hnn0.2 _; exact le_rfl
        · split_ifs <;> norm_num
      split_ifs with hacc
      ·
        have hG1_1 : G1 1 = tp0 (k - c) := by
          have hm1 : swMinCap 1 1 c = c := by unfold swMinCap; simp
          simp [G1, hm1, hacc]
        have hG0_le : ∀ r ∈ Finset.Icc 1 tl.length, G0 r ≤ G1 (r + 1) := by
          intro r hr
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          dsimp [G0, G1]
          have hsub : k - c - r * c = k - (r + 1) * c := by rw [add_mul, one_mul, Nat.sub_sub, add_comm]
          have hA : (if swMinCap 0 r c ≤ k - c then (if r % 2 = 1 then tm0 else tp0) (k - c - r * c) else 0) ≤
              (if swMinCap 1 (r + 1) c ≤ k then (if (r + 1) % 2 = 1 then tp0 else tm0) (k - (r + 1) * c) else 0) := by
            have hcap_iff : swMinCap 0 r c ≤ k - c ↔ swMinCap 1 (r + 1) c ≤ k := by
              unfold swMinCap
              have hne : (r + 1 == 1) = false := beq_false_of_ne (by lia)
              simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
              have hadd : (2 * ((r - 1) / 2) + 3) * c + 1 + c = (2 * ((r + 1 - 2) / 2) + 4) * c + 1 := by
                have : (r - 1) / 2 = (r + 1 - 2) / 2 := by lia
                rw [this]; ring
              lia
            by_cases hcond : swMinCap 0 r c ≤ k - c
            · have hcond' : swMinCap 1 (r + 1) c ≤ k := hcap_iff.mp hcond
              simp only [hcond, hcond', ↓reduceIte, hsub]
              by_cases hodd : r % 2 = 1
              · have hev : (r + 1) % 2 ≠ 1 := by lia
                simp [hodd, hev]
              · have hodd' : (r + 1) % 2 = 1 := by lia
                simp [hodd, hodd']
            · have hcond' : ¬ swMinCap 1 (r + 1) c ≤ k := fun h => hcond (hcap_iff.mpr h)
              simp [hcond, hcond']
          have hB : (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) c) ≤ k - c ∧ k - c < (r + 2) * c + 1 then (1 : ℝ) else 0) ≤
              (if (r + 1) % 2 = 0 ∧ swMinCap 1 (r + 1 - 1) c ≤ k ∧ k < (r + 1 + 2) * c + 1 then 1 else 0) := by
            by_cases h1 : r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) c) ≤ k - c ∧ k - c < (r + 2) * c + 1
            · have h2 : (r + 1) % 2 = 0 ∧ swMinCap 1 (r + 1 - 1) c ≤ k ∧ k < (r + 1 + 2) * c + 1 := by
                rcases h1 with ⟨hodd, hle, hlt⟩
                refine ⟨by lia, ?_, by lia⟩
                rw [Nat.add_sub_cancel]
                by_cases hr1eq : r = 1
                · subst hr1eq; unfold swMinCap; simp; exact hacc
                · simp only [hr1eq, ↓reduceIte] at hle
                  unfold swMinCap at hle ⊢
                  have hne : (r == 1) = false := beq_false_of_ne hr1eq
                  simp only [hne, Bool.false_eq_true, ↓reduceIte]
                  have hle' : (2 * ((r - 1 - 1) / 2) + 3) * c + 1 + c ≤ k := by lia
                  have h2eq : 2 * ((r - 1 - 1) / 2) + 3 + 1 = 2 * ((r - 2) / 2) + 4 := by lia
                  have hmul : (2 * ((r - 1 - 1) / 2) + 3) * c + 1 + c = (2 * ((r - 2) / 2) + 4) * c + 1 := by nlinarith
                  lia
              simp only [h1, h2, le_refl]
            · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
          exact add_le_add hA hB
        have hstep : (rosserExpectedGap g (tl.map (fun q => (q, c)) ++ rest)).2 k +
            g p * (rosserExpectedGap g (tl.map (fun q => (q, c)) ++ rest)).1 (k - c) ≤
            (1 / Stl) * (tm0 k + (∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r) +
              g p * G1 1 + g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 (r + 1)) := by
          have h1 := ih1 k
          have h0 := ih0 (k - c)
          have hsum_le : ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G0 r ≤
              ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 (r + 1) :=
            Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hG0_le r hr) (he_nn r)
          calc _ ≤ (1 / Stl) * (tm0 k + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r) +
                  g p * ((1 / Stl) * (tp0 (k - c) + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G0 r)) := add_le_add h1 (mul_le_mul_of_nonneg_left h0 hgp.1)
            _ = (1 / Stl) * (tm0 k + (∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r) +
                  g p * G1 1 + g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G0 r) := by
                rw [hG1_1]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [hgp.1]) (by positivity)
        rw [div_le_iff₀ h1m]
        have heq : 1 / ((1 - g p) * Stl) *
            (tm0 k + ((∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r) + g p * G1 1 +
              g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 (r + 1))) * (1 - g p) =
            (1 / Stl) * (tm0 k + (∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r) +
              g p * G1 1 + g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 (r + 1)) := by
          field_simp [h1m.ne', hStl_pos.ne']; ring
        rw [heq]; exact hstep
      ·
        have h1 := ih1 k
        have hbase_nn : 0 ≤ tm0 k + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r := add_nonneg (hnn0.2 k) (Finset.sum_nonneg fun r _ => mul_nonneg (he_nn r) (hG1_nn r))
        have hextra_nn : 0 ≤ g p * G1 1 + g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 (r + 1) := add_nonneg (mul_nonneg hgp.1 (hG1_nn 1))
            (mul_nonneg hgp.1 (Finset.sum_nonneg fun r _ => mul_nonneg (he_nn r) (hG1_nn (r + 1))))
        have h1m_le1 : 1 - g p ≤ 1 := by linarith [hgp.1]
        have hinv_ge : 1 / Stl ≤ 1 / ((1 - g p) * Stl) :=
          one_div_le_one_div_of_le (mul_pos h1m hStl_pos) (by nlinarith)
        calc (rosserExpectedGap g (tl.map (fun q => (q, c)) ++ rest)).2 k
            ≤ (1 / Stl) * (tm0 k + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r) := h1
          _ ≤ (1 / ((1 - g p) * Stl)) * (tm0 k + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r) :=
              mul_le_mul_of_nonneg_right hinv_ge hbase_nn
          _ ≤ (1 / ((1 - g p) * Stl)) * (tm0 k + ((∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r) +
                g p * G1 1 + g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 (r + 1))) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem exactElemTail28_sound {ps : List ℕ} (hps : ∀ p ∈ ps, 2 ≤ p) (rMax : ℕ) :
    (exactElemTail28 ps rMax).length = min rMax ps.length ∧
    ∀ i (hi : i < (exactElemTail28 ps rMax).length),
      elemSymReal (fun p => 1 / ((p : ℝ) - 1)) ps (i + 1) ≤
        ((exactElemTail28 ps rMax)[i] : ℝ) / (SW28 : ℝ) := by
  unfold exactElemTail28
  by_cases hz : rMax = 0 ∨ ps.isEmpty
  · have hcond : (rMax == 0 || ps.isEmpty) = true := by
      rcases hz with rfl | h
      · simp
      · simp [h]
    simp only [hcond, ↓reduceIte, List.length_nil]
    refine ⟨?_, fun i hi => by simp at hi⟩
    rcases hz with rfl | h
    · simp
    · cases ps with
      | nil => simp
      | cons _ _ => simp at h
  · push Not at hz
    rcases hz with ⟨hr0, hne⟩
    have hcond : (rMax == 0 || ps.isEmpty) = false := by
      simp [beq_false_of_ne hr0, Bool.eq_false_iff.mpr hne]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    set m := min rMax ps.length
    have hfold : ∀ (l : List ℕ) (acc : List ℤ),
        (∀ p ∈ l, 2 ≤ p) →
        ∀ (hlen : acc.length = m + 1),
        ∀ (prev : List ℕ), (∀ p ∈ prev, 2 ≤ p) →
        (∀ k (hk : k < m + 1), elemSymReal (fun p => 1 / ((p : ℝ) - 1)) prev k ≤ (acc[k]'(hlen ▸ hk) : ℝ) / (SW28 : ℝ)) →
        let res := l.foldl (fun coeffs p =>
          let prevs := (0 : ℤ) :: coeffs.take (coeffs.length - 1)
          (coeffs.zip prevs).map fun (c, pr) => c + ceilDiv pr ((p - 1 : ℕ) : ℤ)) acc
        ∃ hrl : res.length = m + 1,
        ∀ k (hk : k < m + 1),
          elemSymReal (fun p => 1 / ((p : ℝ) - 1)) (l.reverse ++ prev) k ≤ (res[k]'(hrl ▸ hk) : ℝ) / (SW28 : ℝ) := by
      intro l
      induction l with
      | nil => intro acc _ hlen prev _ hbd; exact ⟨hlen, hbd⟩
      | cons p rest ih =>
        intro acc hl hlen prev hprev hbd
        simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        have hp2 : 2 ≤ p := hl p (by simp)
        set acc' := (acc.zip ((0 : ℤ) :: acc.take (acc.length - 1))).map fun (c, pr) =>
          c + ceilDiv pr ((p - 1 : ℕ) : ℤ)
        have hlen' : acc'.length = m + 1 := by
          dsimp [acc']; rw [List.length_map, List.length_zip, List.length_cons, List.length_take, hlen]; lia
        apply ih acc' (fun q hq => hl q (List.mem_cons_of_mem p hq)) hlen' (p :: prev)
          (fun q hq => by rcases List.mem_cons.mp hq with rfl | h; exact hp2; exact hprev q h)
        intro k hk
        dsimp [acc']
        rw [List.getElem_map, List.getElem_zip]
        cases k with
        | zero =>
          have h0 : ceilDiv 0 ((p - 1 : ℕ) : ℤ) = 0 := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : p - 1 ≠ 0)
            rw [hd]; unfold ceilDiv
            have : ((0 : ℕ) + (d : ℤ)) / ((d : ℤ) + 1) = 0 := Int.ediv_eq_zero_of_lt (by lia) (by lia)
            simpa using this
          simp only [List.getElem_cons_zero, h0, add_zero, elemSymReal_zero]
          simpa [elemSymReal_zero] using hbd 0 (by lia)
        | succ k =>
          simp only [List.getElem_cons_succ, List.getElem_take]
          unfold elemSymReal
          have h1 := hbd (k + 1) hk
          have h2 := hbd k (by lia)
          have hpm_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by lia
          have hcd := le_ceilDiv_real (acc[k]'(by lia)) hpm_pos
          have hp1R : (((p - 1 : ℕ) : ℤ) : ℝ) = (p : ℝ) - 1 := by
            rw [Int.cast_natCast, Nat.cast_sub (by lia), Nat.cast_one]
          rw [hp1R] at hcd
          have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          push_cast
          rw [add_div]
          refine add_le_add h1 ?_
          calc (1 / ((p : ℝ) - 1)) * elemSymReal (fun p => 1 / ((p : ℝ) - 1)) prev k
              ≤ (1 / ((p : ℝ) - 1)) * ((acc[k]'(by lia) : ℝ) / (SW28 : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = ((acc[k]'(by lia) : ℝ) / ((p : ℝ) - 1)) / (SW28 : ℝ) := by ring
            _ ≤ (ceilDiv (acc[k]'(by lia)) ((p - 1 : ℕ) : ℤ) : ℝ) / (SW28 : ℝ) :=
                div_le_div_of_nonneg_right hcd SW28_real_pos.le
    have hinit : ∀ k (hk : k < m + 1),
        elemSymReal (fun p => 1 / ((p : ℝ) - 1)) [] k ≤
          (((SW28 :: List.replicate m 0)[k]'(by simp; lia) : ℤ) : ℝ) / (SW28 : ℝ) := by
      intro k hk
      cases k with
      | zero => simp [elemSymReal, SW28_real_pos.ne']
      | succ k => simp [elemSymReal]
    have hres := hfold ps (SW28 :: List.replicate m 0) hps (by simp) [] (by simp) hinit

    have hrev : ∀ (l : List ℕ) (r : ℕ), elemSymReal (fun p => 1 / ((p : ℝ) - 1)) l.reverse r =
        elemSymReal (fun p => 1 / ((p : ℝ) - 1)) l r := by
      intro l
      induction l with
      | nil => intro r; simp
      | cons p t ih =>
        intro r
        rw [List.reverse_cons, elemSymReal_append]
        cases r with
        | zero => simp [elemSymReal]
        | succ r =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hvan : ∀ k ∈ Finset.range r, elemSymReal (fun p => 1 / ((p : ℝ) - 1)) [p] (r + 1 - k) = 0 := by
            intro k hk
            exact elemSymReal_eq_zero_of_gt [p] (by simp only [List.length_singleton]; have := Finset.mem_range.mp hk; lia)
          rw [Finset.sum_eq_zero (fun k hk => by rw [hvan k hk, mul_zero]), zero_add, Nat.sub_self,
            show r + 1 - r = 1 by lia]
          simp only [elemSymReal, ih (r + 1), ih r, mul_one, zero_add]
          ring
    rcases hres with ⟨hlen, hbd⟩
    refine ⟨by rw [List.length_drop, hlen]; lia, fun i hi => ?_⟩
    simp only [List.getElem_drop, Nat.add_comm 1 i]
    have h1 := hbd (i + 1) (by rw [List.length_drop, hlen] at hi; lia)
    rw [List.append_nil, hrev ps (i + 1)] at h1
    exact h1

theorem swBinElemCoeffs28_sound {mass : ℝ} {massHi28 : ℤ} (hm0 : 0 ≤ mass)
    (hm : mass ≤ (massHi28 : ℝ) / (SW28 : ℝ)) (rMax : ℕ) :
    (rMax = 0 ∨ massHi28 ≤ 0 → swBinElemCoeffs28 massHi28 rMax = []) ∧
    (0 < rMax → 0 < massHi28 →
      ∃ hlen : (swBinElemCoeffs28 massHi28 rMax).length = rMax,
      ∀ i (hi : i < rMax),
        mass ^ (i + 1) / ((i + 1).factorial : ℝ) ≤
          ((swBinElemCoeffs28 massHi28 rMax)[i]'(by rw [hlen]; exact hi) : ℝ) / (SW28 : ℝ)) := by
  constructor
  · rintro (rfl | hle)
    · unfold swBinElemCoeffs28; simp
    · unfold swBinElemCoeffs28; simp [bleInt_eq, hle]
  · intro hr0 hmpos
    unfold swBinElemCoeffs28
    have hfl : (rMax == 0 || bleInt massHi28 0) = false := by
      simp [beq_false_of_ne hr0.ne', decide_eq_false (by lia : ¬ massHi28 ≤ 0)]
    simp only [hfl, Bool.false_eq_true, ↓reduceIte]
    have hgo : ∀ (f r : ℕ) (topPrev : ℤ) (acc : List ℤ),
        1 ≤ r →
        mass ^ (r - 1) / ((r - 1).factorial : ℝ) ≤ (topPrev : ℝ) / (SW28 : ℝ) →
        ∀ (hlen : acc.length = r - 1),
        (∀ i (hi : i < r - 1), mass ^ (i + 1) / ((i + 1).factorial : ℝ) ≤
          (acc.reverse[i]'(by rw [List.length_reverse, hlen]; exact hi) : ℝ) / (SW28 : ℝ)) →
        ∃ hgl : (swBinElemCoeffs28.go massHi28 f r topPrev acc).length = r - 1 + f,
        ∀ i (hi : i < r - 1 + f), mass ^ (i + 1) / ((i + 1).factorial : ℝ) ≤
          ((swBinElemCoeffs28.go massHi28 f r topPrev acc)[i]'(hgl ▸ hi) : ℝ) / (SW28 : ℝ) := by
      intro f
      induction f with
      | zero =>
        intro r topPrev acc _ _ hlen hacc
        refine ⟨by simp [swBinElemCoeffs28.go, hlen], fun i hi => by simpa [swBinElemCoeffs28.go] using hacc i hi⟩
      | succ f ih =>
        intro r topPrev acc hr1 hprev hlen hacc
        unfold swBinElemCoeffs28.go
        set topR := ceilDiv (topPrev * massHi28) (SW28 * (r : ℤ))
        have htopR : mass ^ r / (r.factorial : ℝ) ≤ (topR : ℝ) / (SW28 : ℝ) := by
          have hr_pos : (0 : ℤ) < (r : ℤ) := by lia
          have hcd := le_ceilDiv_real (topPrev * massHi28) (mul_pos SW28_pos hr_pos)
          push_cast at hcd
          have hprev_nn : 0 ≤ mass ^ (r - 1) / ((r - 1).factorial : ℝ) := by positivity
          have hr_sub : r = (r - 1) + 1 := by lia
          have hpow_eq : mass ^ r / (r.factorial : ℝ) = (mass ^ (r - 1) / ((r - 1).factorial : ℝ)) * (mass / (r : ℝ)) := by
            conv_lhs => rw [hr_sub, pow_succ, Nat.factorial_succ]
            push_cast; rw [show ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) by rw [← Nat.cast_add_one, ← hr_sub]]
            ring
          rw [hpow_eq]
          calc _ ≤ ((topPrev : ℝ) / (SW28 : ℝ)) * (((massHi28 : ℝ) / (SW28 : ℝ)) / (r : ℝ)) :=
                mul_le_mul hprev (div_le_div_of_nonneg_right hm (Nat.cast_nonneg r))
                  (by positivity) (hprev_nn.trans hprev)
            _ = ((topPrev : ℝ) * (massHi28 : ℝ) / ((SW28 : ℝ) * (r : ℝ))) / (SW28 : ℝ) := by ring
            _ ≤ (topR : ℝ) / (SW28 : ℝ) := div_le_div_of_nonneg_right hcd SW28_real_pos.le
        have hstep := ih (r + 1) topR (topR :: acc) (by lia) (by simpa using htopR) (by simp; lia) (fun i hi => by
          simp only [List.reverse_cons]
          by_cases hlt : i < r - 1
          · rw [List.getElem_append_left (by rw [List.length_reverse]; lia)]
            exact hacc i hlt
          · have heq : i = r - 1 := by lia
            subst heq
            rw [List.getElem_append_right (by rw [List.length_reverse]; lia)]
            simp only [List.length_reverse, hlen, Nat.sub_self, List.getElem_singleton]
            rwa [show r - 1 + 1 = r by lia])
        obtain ⟨hgl, hgb⟩ := hstep
        have hidx : r + f = r - 1 + (f + 1) := by lia
        exact ⟨hgl.trans hidx, fun i hi => hgb i (by lia)⟩
    have h0 := hgo rMax 1 SW28 [] le_rfl (by simp [SW28_real_pos.ne']) rfl (fun i hi => by simp at hi)
    simpa using h0

theorem convolveElem28_sound {g : ℕ → ℝ} {psS psR : List ℕ}
    (hS : ∀ p ∈ psS, 0 ≤ g p) (hR : ∀ p ∈ psR, 0 ≤ g p)
    {sTail rTail : List ℤ} {rMax : ℕ}
    (hsLen : sTail.length = min rMax psS.length)
    (hsBd : ∀ i (hi : i < sTail.length), elemSymReal g psS (i + 1) ≤ (sTail[i] : ℝ) / (SW28 : ℝ))
    (hrBd : ∀ r, 1 ≤ r → r ≤ rMax → elemSymReal g psR r ≤ (if h : r - 1 < rTail.length then (rTail[r - 1] : ℝ) / (SW28 : ℝ) else 0)) :
    let conv := convolveElem28 sTail rTail rMax
    ∀ r, 1 ≤ r → r ≤ rMax →
      elemSymReal g (psS ++ psR) r ≤ (if h : r - 1 < conv.length then (conv[r - 1] : ℝ) / (SW28 : ℝ) else 0) := by
  intro conv r hr1 hrm
  rw [elemSymReal_append]
  dsimp only [conv]
  unfold convolveElem28
  by_cases hr0 : rMax = 0
  · lia
  · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte]
    by_cases hsE : sTail.isEmpty
    · simp only [hsE, ↓reduceIte]
      have hpsS0 : psS = [] := by
        have hnil : sTail = [] := by cases sTail with | nil => rfl | cons _ _ => simp at hsE
        have hlen0 : sTail.length = 0 := by rw [hnil]; rfl
        have : psS.length = 0 := by lia
        exact List.eq_nil_of_length_eq_zero this
      subst hpsS0
      have hsum : ∑ k ∈ Finset.range (r + 1), elemSymReal g [] k * elemSymReal g psR (r - k) = elemSymReal g psR r := by
        rw [Finset.sum_range_succ']; simp [elemSymReal]
      rw [hsum]
      have hrb := hrBd r hr1 hrm
      by_cases hlt : r - 1 < rTail.length
      · have hlt' : r - 1 < (rTail.take rMax).length := by rw [List.length_take]; lia
        simp only [hlt, hlt', ↓reduceDIte, List.getElem_take] at hrb ⊢
        exact hrb
      · have hlt' : ¬ r - 1 < (rTail.take rMax).length := by rw [List.length_take]; lia
        simp only [hlt, hlt', ↓reduceDIte] at hrb ⊢
        exact hrb
    · simp only [hsE, Bool.false_eq_true, ↓reduceIte]
      by_cases hrE : rTail.isEmpty
      · simp only [hrE, ↓reduceIte]
        have hr0' : ∀ m, 1 ≤ m → m ≤ rMax → elemSymReal g psR m = 0 := fun m hm1 hmm => by
          have h := hrBd m hm1 hmm
          have hnil : rTail = [] := by cases rTail with | nil => rfl | cons _ _ => simp at hrE
          rw [hnil] at h
          simp only [List.length_nil, Nat.not_lt_zero, ↓reduceDIte] at h
          exact le_antisymm h (elemSymReal_nonneg psR hR m)
        have hsum : ∑ k ∈ Finset.range (r + 1), elemSymReal g psS k * elemSymReal g psR (r - k) = elemSymReal g psS r := by
          rw [Finset.sum_range_succ, Nat.sub_self, show elemSymReal g psR 0 = 1 by cases psR <;> rfl, mul_one]
          rw [Finset.sum_eq_zero (fun k hk => by
            have hk_lt : k < r := Finset.mem_range.mp hk
            rw [hr0' (r - k) (by lia) (by lia), mul_zero]), zero_add]
        rw [hsum]
        by_cases hlt : r - 1 < sTail.length
        · have hlt' : r - 1 < (sTail.take rMax).length := by rw [List.length_take]; lia
          simp only [hlt', ↓reduceDIte, List.getElem_take]
          simpa [Nat.sub_add_cancel hr1] using hsBd (r - 1) hlt
        · have hlt' : ¬ r - 1 < (sTail.take rMax).length := by rw [List.length_take]; lia
          simp only [hlt', ↓reduceDIte]
          have hgt : psS.length < r := by lia
          rw [elemSymReal_eq_zero_of_gt psS hgt]
      · simp only [hrE, Bool.false_eq_true, ↓reduceIte]
        set sArr := (SW28 :: sTail).toArray
        set rArr := (SW28 :: rTail).toArray
        set maxR := min rMax (sTail.length + rTail.length)
        have hsArr_ge : ∀ k, k ≤ sTail.length → elemSymReal g psS k ≤ (sArr.getD k 0 : ℝ) / (SW28 : ℝ) := by
          intro k hk
          dsimp [sArr]; rw [Array.getD_eq_getD_getElem?]
          have hlt : k < (SW28 :: sTail).toArray.size := by simp; lia
          rw [Array.getElem?_eq_getElem hlt, Option.getD_some]
          cases k with
          | zero => simp [SW28_real_pos.ne']
          | succ k => simpa using hsBd k (by lia)
        have hrArr_ge : ∀ k, k ≤ rMax → k ≤ rTail.length → elemSymReal g psR k ≤ (rArr.getD k 0 : ℝ) / (SW28 : ℝ) := by
          intro k hkm hk
          dsimp [rArr]; rw [Array.getD_eq_getD_getElem?]
          have hlt : k < (SW28 :: rTail).toArray.size := by simp; lia
          rw [Array.getElem?_eq_getElem hlt, Option.getD_some]
          cases k with
          | zero => simp [SW28_real_pos.ne']
          | succ k =>
            have h := hrBd (k + 1) (by lia) hkm
            simp only [Nat.add_sub_cancel, show k < rTail.length by lia, ↓reduceDIte] at h
            simpa using h
        have hzero_s : ∀ k, sTail.length < k → k ≤ rMax → elemSymReal g psS k = 0 := fun k hk hkm =>
          elemSymReal_eq_zero_of_gt psS (by lia)
        have hzero_r : ∀ k, rTail.length < k → k ≤ rMax → elemSymReal g psR k = 0 := fun k hk hkm => by
          have h := hrBd k (by lia) hkm
          simp only [show ¬ k - 1 < rTail.length by lia, ↓reduceDIte] at h
          exact le_antisymm h (elemSymReal_nonneg psR hR k)
        by_cases hlt_max : r - 1 < maxR
        · have hlt_len : r - 1 < ((List.range maxR).map fun idx =>
              let r' := idx + 1
              let lo := if r' ≤ rTail.length then 0 else r' - rTail.length
              let hi := min r' sTail.length
              convolveElem28.sumLoop sArr rArr r' hi (hi + 1 - lo) lo 0).length := by
            rw [List.length_map, List.length_range]; exact hlt_max
          simp only [hlt_len, ↓reduceDIte, List.getElem_map, List.getElem_range, Nat.sub_add_cancel hr1]
          set lo := if r ≤ rTail.length then 0 else r - rTail.length
          set hi := min r sTail.length
          have hsum_restrict : ∑ k ∈ Finset.range (r + 1), elemSymReal g psS k * elemSymReal g psR (r - k) =
              ∑ k ∈ Finset.Ico lo (hi + 1), elemSymReal g psS k * elemSymReal g psR (r - k) := by
            symm
            apply Finset.sum_subset
            · intro k hk
              simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; lia
            · intro k hk hnot
              simp only [Finset.mem_range] at hk
              simp only [Finset.mem_Ico, not_and, not_lt] at hnot
              by_cases hkl : k < lo
              · have hgt : rTail.length < r - k := by dsimp [lo] at hkl; split_ifs at hkl <;> lia
                rw [hzero_r (r - k) hgt (by lia), mul_zero]
              · have hge : hi + 1 ≤ k := hnot (by lia)
                have hgt : sTail.length < k := by dsimp [hi] at hge; lia
                rw [hzero_s k hgt (by lia), zero_mul]
          rw [hsum_restrict]
          have hloop : ∀ (f k : ℕ) (acc : ℤ) (s : ℝ),
              lo ≤ k → k + f = hi + 1 →
              s ≤ (acc : ℝ) / (SW28 : ℝ) →
              s + ∑ j ∈ Finset.Ico k (hi + 1), elemSymReal g psS j * elemSymReal g psR (r - j) ≤
                (convolveElem28.sumLoop sArr rArr r hi f k acc : ℝ) / (SW28 : ℝ) := by
            intro f
            induction f with
            | zero =>
              intro k acc s _ hkf hs
              have : hi + 1 ≤ k := by lia
              simp [convolveElem28.sumLoop, Finset.Ico_eq_empty_of_le this, hs]
            | succ f ih =>
              intro k acc s hlk hkf hs
              unfold convolveElem28.sumLoop
              have hk_le_hi : ¬ hi < k := by lia
              simp only [hk_le_hi, ↓reduceIte]
              have hk_le_s : k ≤ sTail.length := by dsimp [hi] at hk_le_hi; lia
              have hrk_le_r : r - k ≤ rTail.length := by dsimp [lo] at hlk; split_ifs at hlk <;> lia
              have hterm : elemSymReal g psS k * elemSymReal g psR (r - k) ≤
                  (mulHi28 (sArr.getD k 0) (rArr.getD (r - k) 0) : ℝ) / (SW28 : ℝ) :=
                mulHi28_sound (elemSymReal_nonneg psS hS k) (elemSymReal_nonneg psR hR (r - k))
                  (hsArr_ge k hk_le_s) (hrArr_ge (r - k) (by lia) hrk_le_r)
              have hstep := ih (k + 1) (acc + mulHi28 (sArr.getD k 0) (rArr.getD (r - k) 0))
                (s + elemSymReal g psS k * elemSymReal g psR (r - k)) (by lia) (by lia)
                (by push_cast; rw [add_div]; linarith)
              have hIco : elemSymReal g psS k * elemSymReal g psR (r - k) +
                  ∑ j ∈ Finset.Ico (k + 1) (hi + 1), elemSymReal g psS j * elemSymReal g psR (r - j) =
                  ∑ j ∈ Finset.Ico k (hi + 1), elemSymReal g psS j * elemSymReal g psR (r - j) :=
                (Finset.sum_eq_sum_Ico_succ_bot (by lia : k < hi + 1) _).symm
              linarith
          have hlo_le : lo ≤ hi + 1 := by
            dsimp [lo, hi, maxR] at hlt_max ⊢; split_ifs <;> lia
          simpa using hloop (hi + 1 - lo) lo 0 0 le_rfl (by lia) (by simp)
        ·
          have hlt_len : ¬ r - 1 < ((List.range maxR).map fun idx =>
              let r' := idx + 1
              let lo := if r' ≤ rTail.length then 0 else r' - rTail.length
              let hi := min r' sTail.length
              convolveElem28.sumLoop sArr rArr r' hi (hi + 1 - lo) lo 0).length := by
            rw [List.length_map, List.length_range]; exact hlt_max
          simp only [hlt_len, ↓reduceDIte]
          have hgt_sum : sTail.length + rTail.length < r := by dsimp [maxR] at hlt_max; lia
          rw [Finset.sum_eq_zero]
          intro k hk
          have hk_le : k ≤ r := by have := Finset.mem_range.mp hk; lia
          by_cases hks : sTail.length < k
          · rw [hzero_s k hks (by lia), zero_mul]
          · rw [hzero_r (r - k) (by lia) (by lia), mul_zero]

end

end BuchstabSwitchingK2.FiniteSlabs
