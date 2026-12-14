import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseIntervalBridge.BuchstabSwitchingK2.FiniteSlabs.CertTypes
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseIntervalBridge.BuchstabSwitchingK2.FiniteSlabs.GridInterval
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.RosserBinDP
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.FoldedHead
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Core.MultiplicativeOmega
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical

noncomputable section

private theorem ten_pos_ob : (0 : ℝ) < 10 := by norm_num

private theorem ten_ne_ob : (10 : ℝ) ≠ 0 := by norm_num

private theorem ceilDiv_nonneg_ob {m d : ℤ} (hm : 0 ≤ m) (hd : 0 < d) : 0 ≤ ceilDiv m d := by
  have h := self_le_ceilDiv_mul m hd
  nlinarith

private theorem ceilDiv_ten_step_ob (m e : ℤ) :
    (m : ℝ) * (10 : ℝ) ^ e ≤ (ceilDiv m 10 : ℝ) * (10 : ℝ) ^ (e + 1) := by
  have hm : (m : ℝ) ≤ (ceilDiv m 10 : ℝ) * 10 := by
    exact_mod_cast self_le_ceilDiv_mul m (by norm_num : (0 : ℤ) < 10)
  have hpow : (0 : ℝ) < (10 : ℝ) ^ e := zpow_pos ten_pos_ob e
  calc
    (m : ℝ) * (10 : ℝ) ^ e ≤ ((ceilDiv m 10 : ℝ) * 10) * (10 : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right hm hpow.le
    _ = (ceilDiv m 10 : ℝ) * ((10 : ℝ) ^ e * (10 : ℝ) ^ (1 : ℤ)) := by rw [zpow_one]; ring
    _ = (ceilDiv m 10 : ℝ) * (10 : ℝ) ^ (e + 1) := by rw [← zpow_add₀ ten_ne_ob e 1]

theorem sciHi_ofScaled12_mem {x : ℝ} {xHi : ℤ}
    (hx0 : 0 ≤ x) (hx : x ≤ (xHi : ℝ) / (SCALE : ℝ)) :
    SciHi.MemUpper x (SciHi.ofScaled12 xHi) := by
  unfold SciHi.ofScaled12
  simp only [bleInt_eq]
  by_cases hle : xHi ≤ 0
  · simp only [hle, decide_true, ↓reduceIte]
    have hdiv : (xHi : ℝ) / (SCALE : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) SCALE_real_pos.le
    have hxeq : x = 0 := le_antisymm (hx.trans hdiv) hx0
    simp [SciHi.MemUpper, SciHi.val, hxeq]
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply SciHi.normPos_mem hx0 xHi (-10)
    have hS10 : (SCALE : ℝ) = (10 : ℝ) ^ (10 : ℤ) := by rw [SCALE_eq_pow]; norm_num
    rw [zpow_neg, ← div_eq_mul_inv, ← hS10]
    exact hx

theorem sciHi_ofNat_mem (n : ℕ) : SciHi.MemUpper (n : ℝ) (SciHi.ofNat n) := by
  unfold SciHi.ofNat
  by_cases hn : n = 0
  · subst hn; simp [SciHi.MemUpper, SciHi.val]
  · simp only [beq_iff_eq, hn, ↓reduceIte]
    apply SciHi.normPos_mem (Nat.cast_nonneg n) (n : ℤ) 0
    simp

private theorem sciHi_addOrdered_mem {am ae bm be : ℤ} (ha : 0 ≤ am) (hb : 0 ≤ bm) (he : be ≤ ae) :
    SciHi.MemUpper ((am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be)
      (SciHi.addOrdered am ae bm be) := by
  unfold SciHi.addOrdered
  dsimp only
  set diff : ℕ := (ae - be).toNat
  have hdiff_eq : (diff : ℤ) = ae - be := Int.toNat_of_nonneg (by lia)
  have hae_eq : ae = be + (diff : ℤ) := by lia
  have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ be := zpow_pos ten_pos_ob be
  have h10d_pos : (0 : ℤ) < (10 : ℤ) ^ diff := pow_pos (by norm_num) diff
  have h10d_R : (((10 : ℤ) ^ diff : ℤ) : ℝ) = (10 : ℝ) ^ (diff : ℤ) := by
    rw [zpow_natCast]; push_cast; rfl
  have h10d_ne : ((10 : ℝ) ^ diff) ≠ 0 := (pow_pos ten_pos_ob diff).ne'
  have hsum_eq : (am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be =
      ((am * (10 : ℤ) ^ diff + bm : ℤ) : ℝ) / ((10 : ℤ) ^ diff : ℝ) * (10 : ℝ) ^ ae := by
    rw [hae_eq, zpow_add₀ ten_ne_ob, zpow_natCast]
    push_cast
    field_simp [h10d_ne]
  have hbranch_exact :
      SciHi.MemUpper ((am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be)
        (let p10 : ℤ := Int.ofNat (10 ^ diff)
         let m := ceilDiv (am * p10 + bm) p10
         if bleInt SCI_HI m then ⟨ceilDiv m 10, ae + 1⟩ else ⟨m, ae⟩) := by
    dsimp only
    simp only [bleInt_eq, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.cast_ofNat]
    let p10 : ℤ := (10 : ℤ) ^ diff
    let m : ℤ := ceilDiv (am * p10 + bm) p10
    have hm_nn : 0 ≤ m := ceilDiv_nonneg_ob (add_nonneg (mul_nonneg ha h10d_pos.le) hb) h10d_pos
    have hcd := le_ceilDiv_real (am * p10 + bm) h10d_pos
    have hcd' : ((am * (10 : ℤ) ^ diff + bm : ℤ) : ℝ) / ((10 : ℤ) ^ diff : ℝ) ≤ (m : ℝ) := by
      dsimp only [p10, m] at hcd ⊢
      simpa [Int.cast_pow] using hcd
    have hle : (am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be ≤ (m : ℝ) * (10 : ℝ) ^ ae := by
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_right hcd' (zpow_pos ten_pos_ob ae).le
    split_ifs with hhi
    · refine ⟨ceilDiv_nonneg_ob hm_nn (by norm_num), ?_⟩
      dsimp only [SciHi.val]
      exact hle.trans (ceilDiv_ten_step_ob m ae)
    · exact ⟨hm_nn, hle⟩
  by_cases h13 : Nat.ble 13 diff = true
  · simp only [h13, ↓reduceIte]
    by_cases hbm : bleInt bm 10000000000000 = true
    · simp only [hbm, ↓reduceIte]
      have hdiff13 : 13 ≤ diff := Nat.ble_eq.mp h13
      have hbm13 : bm ≤ (10 : ℤ) ^ 13 := by
        rw [bleInt_eq, decide_eq_true_eq] at hbm
        exact hbm
      have hbm_le_p10 : (bm : ℝ) ≤ (10 : ℝ) ^ (diff : ℤ) := by
        have h1 : (bm : ℝ) ≤ (10 : ℝ) ^ (13 : ℕ) := by exact_mod_cast hbm13
        have h2 : (10 : ℝ) ^ (13 : ℕ) ≤ (10 : ℝ) ^ diff := pow_le_pow_right₀ (by norm_num) hdiff13
        rw [zpow_natCast]; exact h1.trans h2
      have hsmall : (bm : ℝ) * (10 : ℝ) ^ be ≤ (10 : ℝ) ^ ae := by
        rw [hae_eq, zpow_add₀ ten_ne_ob, mul_comm ((10 : ℝ) ^ be)]
        exact mul_le_mul_of_nonneg_right hbm_le_p10 hpow_pos.le
      have hle : (am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be ≤
          ((am + 1 : ℤ) : ℝ) * (10 : ℝ) ^ ae := by
        push_cast; linarith
      have hm_nn : 0 ≤ am + 1 := by lia
      split_ifs with hhi
      · refine ⟨ceilDiv_nonneg_ob hm_nn (by norm_num), ?_⟩
        dsimp only [SciHi.val]
        exact hle.trans (ceilDiv_ten_step_ob (am + 1) ae)
      · exact ⟨hm_nn, hle⟩
    · simp only [hbm, Bool.false_eq_true, ↓reduceIte]
      exact hbranch_exact
  · simp only [h13, Bool.false_eq_true, ↓reduceIte]
    exact hbranch_exact

theorem sciHi_add_mem {x y : ℝ} {a b : SciHi} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : SciHi.MemUpper x a) (hy : SciHi.MemUpper y b) :
    SciHi.MemUpper (x + y) (a.add b) := by
  unfold SciHi.add
  simp only [bleInt_eq, bltInt_eq]
  by_cases ha0 : a.mant ≤ 0
  · simp only [ha0, decide_true, ↓reduceIte]
    have ham : a.mant = 0 := le_antisymm ha0 hx.1
    have hx_eq : x = 0 := le_antisymm (by simpa [SciHi.val, ham] using hx.2) hx0
    simpa [hx_eq] using hy
  · simp only [ha0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hb0 : b.mant ≤ 0
    · simp only [hb0, decide_true, ↓reduceIte]
      have hbm : b.mant = 0 := le_antisymm hb0 hy.1
      have hy_eq : y = 0 := le_antisymm (by simpa [SciHi.val, hbm] using hy.2) hy0
      simpa [hy_eq] using hx
    · simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : a.exp10 < b.exp10
      · simp only [hlt, decide_true, ↓reduceIte]
        have hm := sciHi_addOrdered_mem hy.1 hx.1 hlt.le
        have hsum : x + y ≤ (b.mant : ℝ) * (10 : ℝ) ^ b.exp10 + (a.mant : ℝ) * (10 : ℝ) ^ a.exp10 := by
          unfold SciHi.MemUpper SciHi.val at hx hy
          linarith [hx.2, hy.2]
        exact ⟨hm.1, hsum.trans hm.2⟩
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hm := sciHi_addOrdered_mem hx.1 hy.1 (le_of_not_gt hlt)
        exact ⟨hm.1, (add_le_add hx.2 hy.2).trans hm.2⟩

theorem mul_one_add_le_ceilDiv_scale {m g : ℝ} {mHi gHi : ℤ}
    (_hm0 : 0 ≤ m) (hg0 : 0 ≤ 1 + g) (hmHi : 0 ≤ mHi)
    (hm : m ≤ (mHi : ℝ) / (SCALE : ℝ)) (hg : g ≤ (gHi : ℝ) / (SCALE : ℝ)) :
    m * (1 + g) ≤ (ceilDiv (mHi * (SCALE + gHi)) SCALE : ℝ) / (SCALE : ℝ) := by
  have hS := SCALE_real_pos
  have h1g : 1 + g ≤ ((SCALE + gHi : ℤ) : ℝ) / (SCALE : ℝ) := by
    push_cast
    rw [add_div, div_self hS.ne']
    linarith
  have hmul : m * (1 + g) ≤
      ((mHi : ℝ) / (SCALE : ℝ)) * (((SCALE + gHi : ℤ) : ℝ) / (SCALE : ℝ)) :=
    mul_le_mul hm h1g hg0 (div_nonneg (by exact_mod_cast hmHi) hS.le)
  have hcd := le_ceilDiv_real (mHi * (SCALE + gHi)) SCALE_pos
  push_cast at hcd
  have hstep :
      ((mHi : ℝ) / (SCALE : ℝ)) * (((SCALE + gHi : ℤ) : ℝ) / (SCALE : ℝ)) ≤
        (ceilDiv (mHi * (SCALE + gHi)) SCALE : ℝ) / (SCALE : ℝ) := by
    rw [div_mul_div_comm, ← div_div]
    push_cast
    exact div_le_div_of_nonneg_right hcd hS.le
  exact hmul.trans hstep

theorem half_le_ceilDiv_two_scale {x : ℝ} {s : ℤ}
    (hx : x ≤ (s : ℝ) / (SCALE : ℝ)) :
    (1 / 2 : ℝ) * x ≤ (ceilDiv s 2 : ℝ) / (SCALE : ℝ) := by
  have hS := SCALE_real_pos
  have hcd : (s : ℝ) / 2 ≤ (ceilDiv s 2 : ℝ) := by
    simpa using le_ceilDiv_real s (by norm_num : (0 : ℤ) < 2)
  calc
    (1 / 2 : ℝ) * x ≤ (1 / 2 : ℝ) * ((s : ℝ) / (SCALE : ℝ)) := by linarith
    _ = ((s : ℝ) / 2) / (SCALE : ℝ) := by ring
    _ ≤ (ceilDiv s 2 : ℝ) / (SCALE : ℝ) := div_le_div_of_nonneg_right hcd hS.le

theorem linearOrdCoeff_le_linearOrdCoeffHi {bNum bDen k stepInv : ℕ}
    (hbDen : 0 < bDen) (hsi : 0 < stepInv) :
    max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * ((k : ℝ) / (stepInv : ℝ))) +
      ((bNum : ℝ) / (bDen : ℝ)) / 800 ≤
      (linearOrdCoeffHi bNum bDen k stepInv : ℝ) / (SCALE : ℝ) := by
  unfold linearOrdCoeffHi
  dsimp only
  have hbDenR : (0 : ℝ) < (bDen : ℝ) := Nat.cast_pos.mpr hbDen
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  by_cases hcmp : 3127 * 80 * stepInv ≥ 43 * k * 500
  · simp only [hcmp, ↓reduceIte]
    have hden_pos : 0 < 500 * 800 * bDen := by positivity
    have hmem := (GridI.ofRatParts_mem ((3127 * (800 * bDen) + bNum * 500 : ℕ) : ℤ) hden_pos).2
    have hcmpR : (43 / 80 : ℝ) * ((k : ℝ) / (stepInv : ℝ)) ≤ 3127 / 500 := by
      have hnat : ((43 * k * 500 : ℕ) : ℝ) ≤ ((3127 * 80 * stepInv : ℕ) : ℝ) := by
        exact_mod_cast hcmp
      push_cast at hnat
      rw [show (43 / 80 : ℝ) * ((k : ℝ) / (stepInv : ℝ)) = (43 * (k : ℝ)) / (80 * (stepInv : ℝ)) by ring,
        div_le_iff₀ (by positivity : (0 : ℝ) < 80 * (stepInv : ℝ))]
      linarith
    rw [max_eq_left hcmpR]
    have heq : (3127 / 500 : ℝ) + ((bNum : ℝ) / (bDen : ℝ)) / 800 =
        ((((3127 * (800 * bDen) + bNum * 500 : ℕ) : ℤ) : ℝ) / ((500 * 800 * bDen : ℕ) : ℝ)) := by
      push_cast
      field_simp [hbDenR.ne']
      ring
    rw [heq]
    exact hmem
  · simp only [hcmp, ↓reduceIte]
    have hden_pos : 0 < 80 * stepInv * 800 * bDen := by positivity
    have hmem := (GridI.ofRatParts_mem
      ((43 * k * (800 * bDen) + bNum * (80 * stepInv) : ℕ) : ℤ) hden_pos).2
    have hcmpR : (3127 / 500 : ℝ) ≤ (43 / 80 : ℝ) * ((k : ℝ) / (stepInv : ℝ)) := by
      have hnat : ((3127 * 80 * stepInv : ℕ) : ℝ) ≤ ((43 * k * 500 : ℕ) : ℝ) := by
        exact_mod_cast (le_of_not_ge hcmp)
      push_cast at hnat
      rw [show (43 / 80 : ℝ) * ((k : ℝ) / (stepInv : ℝ)) = (43 * (k : ℝ)) / (80 * (stepInv : ℝ)) by ring,
        le_div_iff₀ (by positivity : (0 : ℝ) < 80 * (stepInv : ℝ))]
      linarith
    rw [max_eq_right hcmpR]
    have heq : (43 / 80 : ℝ) * ((k : ℝ) / (stepInv : ℝ)) + ((bNum : ℝ) / (bDen : ℝ)) / 800 =
        ((((43 * k * (800 * bDen) + bNum * (80 * stepInv) : ℕ) : ℤ) : ℝ) /
          ((80 * stepInv * 800 * bDen : ℕ) : ℝ)) := by
      push_cast
      field_simp [hbDenR.ne', hsiR.ne']
    rw [heq]
    exact hmem

def modeLogSlope (mode : WeightMode) : ℝ :=
  match mode with
  | .quad => 50 / 193
  | .linear => 43 / 80

def modeDegSlope (mode : WeightMode) (stepInv : ℕ) : ℝ :=
  modeLogSlope mode / (stepInv : ℝ)

theorem degSlope_mem (mode : WeightMode) {stepInv : ℕ} (hsi : 0 < stepInv) :
    SciHi.MemUpper (modeDegSlope mode stepInv)
      (match mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * stepInv)).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * stepInv)).hi) := by
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  cases mode with
  | quad =>
    apply sciHi_ofScaled12_mem (by unfold modeDegSlope modeLogSlope; positivity)
    have hm := (GridI.ofRatParts_mem 50 (by positivity : 0 < 193 * stepInv)).2
    have heq : modeDegSlope .quad stepInv = ((50 : ℤ) : ℝ) / ((193 * stepInv : ℕ) : ℝ) := by
      unfold modeDegSlope modeLogSlope; push_cast; field_simp [hsiR.ne']
    rw [heq]; exact hm
  | linear =>
    apply sciHi_ofScaled12_mem (by unfold modeDegSlope modeLogSlope; positivity)
    have hm := (GridI.ofRatParts_mem 43 (by positivity : 0 < 80 * stepInv)).2
    have heq : modeDegSlope .linear stepInv = ((43 : ℤ) : ℝ) / ((80 * stepInv : ℕ) : ℝ) := by
      unfold modeDegSlope modeLogSlope; push_cast; field_simp [hsiR.ne']
    rw [heq]; exact hm

theorem logSlope_mem (mode : WeightMode) :
    SciHi.MemUpper (modeLogSlope mode)
      (match mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi) := by
  cases mode with
  | quad =>
    apply sciHi_ofScaled12_mem (by unfold modeLogSlope; positivity)
    simpa [modeLogSlope] using (GridI.ofRatParts_mem 50 (by norm_num : 0 < 193)).2
  | linear =>
    apply sciHi_ofScaled12_mem (by unfold modeLogSlope; positivity)
    simpa [modeLogSlope] using (GridI.ofRatParts_mem 43 (by norm_num : 0 < 80)).2

def modeWeight (mode : WeightMode) (u : ℝ) : ℝ :=
  match mode with
  | .quad => u * (1 - u)
  | .linear => 1 - u

def modeNormConst (mode : WeightMode) : ℝ :=
  match mode with
  | .quad => 6
  | .linear => 2

def modeWeightMax (mode : WeightMode) : ℝ :=
  match mode with
  | .quad => 1 / 4
  | .linear => 1

def modeVolumeX (mode : WeightMode) (N : ℝ) : ℝ :=
  N / modeNormConst mode

theorem modeNormConst_pos (mode : WeightMode) : 0 < modeNormConst mode := by
  cases mode <;> simp [modeNormConst]

theorem modeWeightMax_pos (mode : WeightMode) : 0 < modeWeightMax mode := by
  cases mode <;> simp [modeWeightMax]

theorem modeVolumeX_pos (mode : WeightMode) {N : ℝ} (hN : 0 < N) : 0 < modeVolumeX mode N :=
  div_pos hN (modeNormConst_pos mode)

theorem modeWeight_nonneg (mode : WeightMode) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ modeWeight mode u := by
  cases mode with
  | quad => exact mul_nonneg hu0 (by linarith)
  | linear => dsimp [modeWeight]; linarith

theorem modeWeight_le_max (mode : WeightMode) {u : ℝ} (hu0 : 0 ≤ u) (_hu1 : u ≤ 1) :
    modeWeight mode u ≤ modeWeightMax mode := by
  cases mode with
  | quad =>
    dsimp [modeWeight, modeWeightMax]
    nlinarith [sq_nonneg (u - 1 / 2)]
  | linear =>
    dsimp [modeWeight, modeWeightMax]
    linarith

def primeShiftWeight (mode : WeightMode) (N p : ℕ) : ℝ :=
  Real.log (p : ℝ) * modeWeight mode ((p : ℝ) / (N : ℝ))

def vonMangoldtWeight (mode : WeightMode) (N n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * modeWeight mode ((n : ℝ) / (N : ℝ))

theorem primeShiftWeight_nonneg (mode : WeightMode) {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N) :
    0 ≤ primeShiftWeight mode N p := by
  unfold primeShiftWeight
  apply mul_nonneg (Real.log_nonneg (by exact_mod_cast hp1))
  by_cases hN0 : N = 0
  · subst hN0
    have : p = 0 := Nat.eq_zero_of_le_zero hpN
    lia
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    exact modeWeight_nonneg mode (div_nonneg (Nat.cast_nonneg p) hNpos.le)
      ((div_le_one hNpos).mpr (by exact_mod_cast hpN))

theorem primeShiftWeight_le_max_log (mode : WeightMode) {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N) :
    primeShiftWeight mode N p ≤ modeWeightMax mode * Real.log (N : ℝ) := by
  have hNpos : 0 < N := lt_of_lt_of_le (by lia : 0 < p) hpN
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hpR
  have hlog_le : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hpN)
  have hw_le : modeWeight mode ((p : ℝ) / (N : ℝ)) ≤ modeWeightMax mode :=
    modeWeight_le_max mode (div_nonneg (Nat.cast_nonneg p) hNR.le)
      ((div_le_one hNR).mpr (by exact_mod_cast hpN))
  unfold primeShiftWeight
  calc
    Real.log (p : ℝ) * modeWeight mode ((p : ℝ) / (N : ℝ))
        ≤ Real.log (p : ℝ) * modeWeightMax mode := mul_le_mul_of_nonneg_left hw_le hlog_nn
    _ = modeWeightMax mode * Real.log (p : ℝ) := mul_comm _ _
    _ ≤ modeWeightMax mode * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le (modeWeightMax_pos mode).le

theorem vonMangoldtWeight_nonneg (mode : WeightMode) {N n : ℕ} (hnN : n ≤ N) :
    0 ≤ vonMangoldtWeight mode N n := by
  unfold vonMangoldtWeight
  by_cases hN0 : N = 0
  · subst hN0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnN
    simp [hn0]
  · have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (modeWeight_nonneg mode (div_nonneg (Nat.cast_nonneg n) hNR.le)
        ((div_le_one hNR).mpr (by exact_mod_cast hnN)))

theorem vonMangoldtWeight_eq_primeShiftWeight (mode : WeightMode) {N p : ℕ} (hp : p.Prime) :
    vonMangoldtWeight mode N p = primeShiftWeight mode N p := by
  unfold vonMangoldtWeight primeShiftWeight
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp]

def weightedChenCount (mode : WeightMode) (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ 0 < N - p ∧ omegaMult (N - p) ≤ 2),
    primeShiftWeight mode N p

def weightedChenCountStrict (mode : WeightMode) (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N - p ∧ omegaMult (N - p) ≤ 2),
    primeShiftWeight mode N p

theorem weightedChenCountStrict_le_weightedChenCount (mode : WeightMode) (N : ℕ) :
    weightedChenCountStrict mode N ≤ weightedChenCount mode N := by
  unfold weightedChenCountStrict weightedChenCount
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨hp.1, hp.2.1, by lia, hp.2.2.2⟩
  · intro p hp _
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact primeShiftWeight_nonneg mode hp.2.1.one_le hp.1.le

def sievedPrimesReal (N : ℕ) (Z : ℝ) : Finset ℕ :=
  (Finset.range N).filter fun p =>
    p.Prime ∧ ¬ p ∣ N ∧ ∀ r : ℕ, r.Prime → (r : ℝ) ≤ Z → ¬ r ∣ N - p

def mediumPrimesReal (N : ℕ) (Z Y : ℝ) : Finset ℕ :=
  (Finset.range N).filter fun q =>
    q.Prime ∧ ¬ q ∣ N ∧ Z < (q : ℝ) ∧ (q : ℝ) ≤ Y

def largePrimesReal (N : ℕ) (Z : ℝ) : Finset ℕ :=
  (Finset.range N).filter fun q =>
    q.Prime ∧ ¬ q ∣ N ∧ Z < (q : ℝ)

def oneMediumTriple (Z Y : ℝ) (n : ℕ) : Prop :=
  ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧
    Z < (q : ℝ) ∧ (q : ℝ) ≤ Y ∧ Y < (r : ℝ) ∧ r < s ∧ n = q * r * s

def zeroMediumTriple (Y : ℝ) (n : ℕ) : Prop :=
  ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧
    Y < (q : ℝ) ∧ q < r ∧ r < s ∧ n = q * r * s

def ordinaryScore (mode : WeightMode) (N : ℕ) (Z Y : ℝ) : ℝ :=
  (∑ p ∈ sievedPrimesReal N Z, primeShiftWeight mode N p) -
  (1 / 2 : ℝ) * ∑ q ∈ mediumPrimesReal N Z Y,
    ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ∣ N - p), primeShiftWeight mode N p -
  ∑ q ∈ largePrimesReal N Z,
    ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight mode N p

def switchedTripleSum (mode : WeightMode) (N : ℕ) (Z Y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => oneMediumTriple Z Y (N - p)),
    primeShiftWeight mode N p +
  ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => zeroMediumTriple Y (N - p)),
    primeShiftWeight mode N p

private theorem not_dvd_of_dvd_sub_ob {N p r : ℕ} (hpN : p < N) (hp_prime : p.Prime)
    (hp_ndvd : ¬ p ∣ N) (hr_prime : r.Prime) (hr_sub : r ∣ N - p) :
    ¬ r ∣ N := by
  intro hrN
  have hrp : r ∣ p := by
    have h1 : N - (N - p) = p := Nat.sub_sub_self hpN.le
    rw [← h1]
    exact Nat.dvd_sub hrN hr_sub
  have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr_prime hp_prime).mp hrp
  subst heq
  exact hp_ndvd hrN

private theorem sublist_prod_dvd : ∀ {L₁ L₂ : List ℕ}, List.Sublist L₁ L₂ → L₁.prod ∣ L₂.prod
  | _, _, .slnil => dvd_refl 1
  | _, _, .cons a h => dvd_trans (sublist_prod_dvd h) (dvd_mul_left _ a)
  | _, _, .cons_cons a h => mul_dvd_mul_left a (sublist_prod_dvd h)

private theorem nodup_primeFactorsList_of_no_sq {n : ℕ} (hn : 0 < n)
    (hnosq : ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ n) :
    n.primeFactorsList.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro q
  by_cases hq : q.Prime
  · by_contra hgt
    have h2 : 2 ≤ n.primeFactorsList.count q := by lia
    have hsub : List.Sublist (List.replicate 2 q) n.primeFactorsList :=
      List.replicate_sublist_iff.mpr h2
    have hdvd : q ^ 2 ∣ n := by
      have h1 := sublist_prod_dvd hsub
      rw [List.prod_replicate, Nat.prod_primeFactorsList hn.ne'] at h1
      exact h1
    exact hnosq q hq hdvd
  · have hnot : q ∉ n.primeFactorsList := fun hmem => hq (Nat.prime_of_mem_primeFactorsList hmem)
    rw [List.count_eq_zero.mpr hnot]
    exact Nat.zero_le 1

theorem chen_pointwise_score_le {N p : ℕ} {Z Y : ℝ}
    (hZ1 : 1 ≤ Z) (hZY : Z ≤ Y) (hNY : (N : ℝ) < Z * Y ^ 3)
    (hp : p ∈ sievedPrimesReal N Z) :
    (1 : ℝ) -
      (1 / 2 : ℝ) * (((mediumPrimesReal N Z Y).filter (fun q => q ∣ N - p)).card : ℝ) -
      (((largePrimesReal N Z).filter (fun q => q ^ 2 ∣ N - p)).card : ℝ) -
      (1 / 2 : ℝ) * (if oneMediumTriple Z Y (N - p) then (1 : ℝ) else 0) -
      (if zeroMediumTriple Y (N - p) then (1 : ℝ) else 0) ≤
    if omegaMult (N - p) ≤ 2 then 1 else 0 := by
  simp only [sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
  rcases hp with ⟨hpN, hp_prime, hp_ndvd, hrough⟩
  set n := N - p
  have hn_pos : 0 < n := Nat.sub_pos_of_lt hpN
  have hn_lt : n < N := Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le p) hpN) hp_prime.pos
  by_cases hω : omegaMult n ≤ 2
  · simp only [hω, ↓reduceIte]
    have h1 : (0 : ℝ) ≤ (((mediumPrimesReal N Z Y).filter (fun q => q ∣ n)).card : ℝ) :=
      Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (((largePrimesReal N Z).filter (fun q => q ^ 2 ∣ n)).card : ℝ) :=
      Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ (if oneMediumTriple Z Y n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h4 : (0 : ℝ) ≤ (if zeroMediumTriple Y n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    linarith
  · simp only [hω, ↓reduceIte]
    have hω3 : 3 ≤ omegaMult n := by lia

    by_cases hsq : ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ n
    · rcases hsq with ⟨q, hq_prime, hq_sq⟩
      have hq_dvd : q ∣ n := dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hq_sq
      have hq_lt : q < N := lt_of_le_of_lt (Nat.le_of_dvd hn_pos hq_dvd) hn_lt
      have hq_ndvd : ¬ q ∣ N := not_dvd_of_dvd_sub_ob hpN hp_prime hp_ndvd hq_prime hq_dvd
      have hq_gtZ : Z < (q : ℝ) := by
        by_contra hle
        exact hrough q hq_prime (le_of_not_gt hle) hq_dvd
      have hq_mem : q ∈ (largePrimesReal N Z).filter (fun q => q ^ 2 ∣ n) := by
        simp only [largePrimesReal, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨hq_lt, hq_prime, hq_ndvd, hq_gtZ⟩, hq_sq⟩
      have hcard_sq : (1 : ℝ) ≤ (((largePrimesReal N Z).filter (fun q => q ^ 2 ∣ n)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨q, hq_mem⟩
      have h1 : (0 : ℝ) ≤ (((mediumPrimesReal N Z Y).filter (fun q => q ∣ n)).card : ℝ) :=
        Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ (if oneMediumTriple Z Y n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h4 : (0 : ℝ) ≤ (if zeroMediumTriple Y n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    ·
      push Not at hsq
      have hnodup : n.primeFactorsList.Nodup := nodup_primeFactorsList_of_no_sq hn_pos hsq
      have hsorted : n.primeFactorsList.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted n).pairwise
      have hstrict : n.primeFactorsList.Pairwise (· < ·) := by
        refine (List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_)
        have hle := List.pairwise_iff_getElem.mp hsorted i j hi hj hij
        have hne : n.primeFactorsList[i] ≠ n.primeFactorsList[j] :=
          (List.nodup_iff_injective_getElem.mp hnodup).ne
            (show (⟨i, hi⟩ : Fin n.primeFactorsList.length) ≠ ⟨j, hj⟩ from
              fun h => Nat.ne_of_lt hij (congrArg Fin.val h))
        exact lt_of_le_of_ne hle hne
      have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList hn_pos.ne'
      have hmem_props : ∀ r ∈ n.primeFactorsList,
          r.Prime ∧ r < N ∧ ¬ r ∣ N ∧ Z < (r : ℝ) := fun r hr => by
        have hrp := Nat.prime_of_mem_primeFactorsList hr
        have hrd := Nat.dvd_of_mem_primeFactorsList hr
        have hrl := lt_of_le_of_lt (Nat.le_of_dvd hn_pos hrd) hn_lt
        have hrn := not_dvd_of_dvd_sub_ob hpN hp_prime hp_ndvd hrp hrd
        have hrz : Z < (r : ℝ) := by
          by_contra hle; exact hrough r hrp (le_of_not_gt hle) hrd
        exact ⟨hrp, hrl, hrn, hrz⟩
      set M_n := (mediumPrimesReal N Z Y).filter (fun q => q ∣ n)
      by_cases hM2 : 2 ≤ M_n.card
      · have hM2R : (2 : ℝ) ≤ (M_n.card : ℝ) := by exact_mod_cast hM2
        have h2 : (0 : ℝ) ≤ (((largePrimesReal N Z).filter (fun q => q ^ 2 ∣ n)).card : ℝ) :=
          Nat.cast_nonneg _
        have h3 : (0 : ℝ) ≤ (if oneMediumTriple Z Y n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have h4 : (0 : ℝ) ≤ (if zeroMediumTriple Y n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
      ·
        have hM_le1 : M_n.card ≤ 1 := by lia
        have hlen_le3 : n.primeFactorsList.length ≤ 3 := by
          by_contra hgt3
          have h4 : 4 ≤ n.primeFactorsList.length := by lia
          match hL : n.primeFactorsList with
          | [] | [_] | [_, _] | [_, _, _] => simp [hL] at h4
          | a :: b :: c :: d :: rest =>
            rw [hL] at hstrict hprod
            have hab : a < b := (List.pairwise_cons.mp hstrict).1 b (by simp)
            have hbc : b < c := (List.pairwise_cons.mp (List.pairwise_cons.mp hstrict).2).1 c (by simp)
            have hcd : c < d :=
              (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hstrict).2).2).1 d (by simp)
            have haP := hmem_props a (by rw [hL]; simp)
            have hbP := hmem_props b (by rw [hL]; simp)
            have hcP := hmem_props c (by rw [hL]; simp)
            have hdP := hmem_props d (by rw [hL]; simp)
            have hb_gtY : Y < (b : ℝ) := by
              by_contra hb_leY
              have hb_leY' : (b : ℝ) ≤ Y := le_of_not_gt hb_leY
              have ha_leY' : (a : ℝ) ≤ Y := le_trans (by exact_mod_cast hab.le) hb_leY'
              have haM : a ∈ M_n := by
                simp only [M_n, mediumPrimesReal, Finset.mem_filter, Finset.mem_range]
                exact ⟨⟨haP.2.1, haP.1, haP.2.2.1, haP.2.2.2, ha_leY'⟩,
                  Nat.dvd_of_mem_primeFactorsList (by rw [hL]; simp)⟩
              have hbM : b ∈ M_n := by
                simp only [M_n, mediumPrimesReal, Finset.mem_filter, Finset.mem_range]
                exact ⟨⟨hbP.2.1, hbP.1, hbP.2.2.1, hbP.2.2.2, hb_leY'⟩,
                  Nat.dvd_of_mem_primeFactorsList (by rw [hL]; simp)⟩
              have hcard2 : 2 ≤ M_n.card := by
                have hsub : ({a, b} : Finset ℕ) ⊆ M_n := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption
                have h2ab : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair (Nat.ne_of_lt hab)
                exact h2ab ▸ Finset.card_le_card hsub
              lia
            have hc_gtY : Y < (c : ℝ) := lt_trans hb_gtY (by exact_mod_cast hbc)
            have hd_gtY : Y < (d : ℝ) := lt_trans hc_gtY (by exact_mod_cast hcd)
            have hrest_pos : 1 ≤ rest.prod := by
              have : ∀ x ∈ rest, 1 ≤ x := fun x hx =>
                (hmem_props x (by rw [hL]; simp [hx])).1.one_le
              clear hL hstrict hprod
              induction rest with
              | nil => simp
              | cons u tl ih =>
                simp only [List.prod_cons]
                exact Nat.mul_pos (this u (by simp)) (ih fun x hx => this x (by simp [hx]))
            have hprod_ge : a * b * c * d ≤ n := by
              rw [← hprod]
              simp only [List.prod_cons]
              calc a * b * c * d = a * (b * (c * (d * 1))) := by ring
                _ ≤ a * (b * (c * (d * rest.prod))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                    (Nat.mul_le_mul_left _ hrest_pos)))
            have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ1
            have hYpos : 0 < Y := lt_of_lt_of_le hZpos hZY
            have hprodR : Z * Y ^ 3 < (n : ℝ) := by
              have h1 : Z * Y < (a : ℝ) * (b : ℝ) :=
                mul_lt_mul'' haP.2.2.2 hb_gtY hZpos.le hYpos.le
              have h2 : Y * Y < (c : ℝ) * (d : ℝ) :=
                mul_lt_mul'' hc_gtY hd_gtY hYpos.le hYpos.le
              have h3 : (Z * Y) * (Y * Y) < ((a : ℝ) * (b : ℝ)) * ((c : ℝ) * (d : ℝ)) :=
                mul_lt_mul'' h1 h2 (mul_nonneg hZpos.le hYpos.le) (mul_nonneg hYpos.le hYpos.le)
              have h4R : ((a * b * c * d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hprod_ge
              push_cast at h4R
              linarith [show Z * Y ^ 3 = (Z * Y) * (Y * Y) by ring,
                show ((a : ℝ) * (b : ℝ)) * ((c : ℝ) * (d : ℝ)) = (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) by ring]
            have hnR : (n : ℝ) < (N : ℝ) := by exact_mod_cast hn_lt
            linarith

        have hlen3 : n.primeFactorsList.length = 3 := by
          unfold omegaMult at hω3
          lia
        match hL : n.primeFactorsList with
        | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [hL] at hlen3
        | [q, r, s] =>
          rw [hL] at hstrict hprod
          have hqr : q < r := (List.pairwise_cons.mp hstrict).1 r (by simp)
          have hrs : r < s := (List.pairwise_cons.mp (List.pairwise_cons.mp hstrict).2).1 s (by simp)
          have hqP := hmem_props q (by rw [hL]; simp)
          have hrP := hmem_props r (by rw [hL]; simp)
          have hsP := hmem_props s (by rw [hL]; simp)
          have hneq : n = q * r * s := by
            rw [← hprod]; simp [mul_assoc]
          have hr_gtY : Y < (r : ℝ) := by
            by_contra hr_leY
            have hr_leY' : (r : ℝ) ≤ Y := le_of_not_gt hr_leY
            have hq_leY' : (q : ℝ) ≤ Y := le_trans (by exact_mod_cast hqr.le) hr_leY'
            have hqM : q ∈ M_n := by
              simp only [M_n, mediumPrimesReal, Finset.mem_filter, Finset.mem_range]
              exact ⟨⟨hqP.2.1, hqP.1, hqP.2.2.1, hqP.2.2.2, hq_leY'⟩,
                Nat.dvd_of_mem_primeFactorsList (by rw [hL]; simp)⟩
            have hrM : r ∈ M_n := by
              simp only [M_n, mediumPrimesReal, Finset.mem_filter, Finset.mem_range]
              exact ⟨⟨hrP.2.1, hrP.1, hrP.2.2.1, hrP.2.2.2, hr_leY'⟩,
                Nat.dvd_of_mem_primeFactorsList (by rw [hL]; simp)⟩
            have hsub : ({q, r} : Finset ℕ) ⊆ M_n := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have h2qr : 2 ≤ M_n.card :=
              (Finset.card_pair (Nat.ne_of_lt hqr)) ▸ Finset.card_le_card hsub
            lia
          by_cases hq_leY : (q : ℝ) ≤ Y
          · have hqM : q ∈ M_n := by
              simp only [M_n, mediumPrimesReal, Finset.mem_filter, Finset.mem_range]
              exact ⟨⟨hqP.2.1, hqP.1, hqP.2.2.1, hqP.2.2.2, hq_leY⟩,
                Nat.dvd_of_mem_primeFactorsList (by rw [hL]; simp)⟩
            have hM1 : (1 : ℝ) ≤ (M_n.card : ℝ) := by
              exact_mod_cast Finset.card_pos.mpr ⟨q, hqM⟩
            have hT1 : oneMediumTriple Z Y n :=
              ⟨q, r, s, hqP.1, hrP.1, hsP.1, hqP.2.2.2, hq_leY, hr_gtY, hrs, hneq⟩
            simp only [hT1, ↓reduceIte]
            have h2 : (0 : ℝ) ≤ (((largePrimesReal N Z).filter (fun q => q ^ 2 ∣ n)).card : ℝ) :=
              Nat.cast_nonneg _
            have h4 : (0 : ℝ) ≤ (if zeroMediumTriple Y n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            linarith
          · have hq_gtY : Y < (q : ℝ) := lt_of_not_ge hq_leY
            have hT0 : zeroMediumTriple Y n :=
              ⟨q, r, s, hqP.1, hrP.1, hsP.1, hq_gtY, hqr, hrs, hneq⟩
            simp only [hT0, ↓reduceIte]
            have h1 : (0 : ℝ) ≤ (M_n.card : ℝ) := Nat.cast_nonneg _
            have h2 : (0 : ℝ) ≤ (((largePrimesReal N Z).filter (fun q => q ^ 2 ∣ n)).card : ℝ) :=
              Nat.cast_nonneg _
            have h3 : (0 : ℝ) ≤ (if oneMediumTriple Z Y n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            linarith

theorem chen_pointwise_weighted_ineq (mode : WeightMode) {N : ℕ} {Z Y : ℝ}
    (hZ1 : 1 ≤ Z) (hZY : Z ≤ Y) (hNY : (N : ℝ) < Z * Y ^ 3) :
    ordinaryScore mode N Z Y - switchedTripleSum mode N Z Y ≤ weightedChenCount mode N := by
  set A := sievedPrimesReal N Z
  set M := mediumPrimesReal N Z Y
  set L := largePrimesReal N Z
  have hw_nn : ∀ p ∈ A, 0 ≤ primeShiftWeight mode N p := fun p hp => by
    simp only [A, sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
    exact primeShiftWeight_nonneg mode hp.2.1.one_le hp.1.le

  have hcomm_med :
      ∑ p ∈ A, (((M.filter (fun q => q ∣ N - p)).card : ℝ) * primeShiftWeight mode N p) =
        ∑ q ∈ M, ∑ p ∈ A.filter (fun p => q ∣ N - p), primeShiftWeight mode N p := by
    have hcard : ∀ p ∈ A,
        (((M.filter (fun q => q ∣ N - p)).card : ℝ) * primeShiftWeight mode N p) =
          ∑ q ∈ M, if q ∣ N - p then primeShiftWeight mode N p else 0 := fun p _ => by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_filter]
  have hcomm_sq :
      ∑ p ∈ A, (((L.filter (fun q => q ^ 2 ∣ N - p)).card : ℝ) * primeShiftWeight mode N p) =
        ∑ q ∈ L, ∑ p ∈ A.filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight mode N p := by
    have hcard : ∀ p ∈ A,
        (((L.filter (fun q => q ^ 2 ∣ N - p)).card : ℝ) * primeShiftWeight mode N p) =
          ∑ q ∈ L, if q ^ 2 ∣ N - p then primeShiftWeight mode N p else 0 := fun p _ => by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_filter]
  have hT1 :
      ∑ p ∈ A, ((if oneMediumTriple Z Y (N - p) then (1 : ℝ) else 0) * primeShiftWeight mode N p) =
        ∑ p ∈ A.filter (fun p => oneMediumTriple Z Y (N - p)), primeShiftWeight mode N p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  have hT0 :
      ∑ p ∈ A, ((if zeroMediumTriple Y (N - p) then (1 : ℝ) else 0) * primeShiftWeight mode N p) =
        ∑ p ∈ A.filter (fun p => zeroMediumTriple Y (N - p)), primeShiftWeight mode N p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  have hgood_sum :
      ∑ p ∈ A, ((if omegaMult (N - p) ≤ 2 then (1 : ℝ) else 0) * primeShiftWeight mode N p) ≤
        weightedChenCount mode N := by
    have heq :
        ∑ p ∈ A, ((if omegaMult (N - p) ≤ 2 then (1 : ℝ) else 0) * primeShiftWeight mode N p) =
          ∑ p ∈ A.filter (fun p => omegaMult (N - p) ≤ 2), primeShiftWeight mode N p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    rw [heq]
    unfold weightedChenCount
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      simp only [A, sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨hp.1.1, hp.1.2.1, Nat.sub_pos_of_lt hp.1.1, hp.2⟩
    · intro p hp _
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      exact primeShiftWeight_nonneg mode hp.2.1.one_le hp.1.le
  have hpoint :
      ∑ p ∈ A,
        ((1 : ℝ) -
          (1 / 2 : ℝ) * (((M.filter (fun q => q ∣ N - p)).card : ℝ)) -
          (((L.filter (fun q => q ^ 2 ∣ N - p)).card : ℝ)) -
          (1 / 2 : ℝ) * (if oneMediumTriple Z Y (N - p) then (1 : ℝ) else 0) -
          (if zeroMediumTriple Y (N - p) then (1 : ℝ) else 0)) * primeShiftWeight mode N p ≤
      ∑ p ∈ A, (if omegaMult (N - p) ≤ 2 then (1 : ℝ) else 0) * primeShiftWeight mode N p :=
    Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_right (chen_pointwise_score_le hZ1 hZY hNY hp) (hw_nn p hp)
  have hlhs_eq :
      ∑ p ∈ A,
        ((1 : ℝ) -
          (1 / 2 : ℝ) * (((M.filter (fun q => q ∣ N - p)).card : ℝ)) -
          (((L.filter (fun q => q ^ 2 ∣ N - p)).card : ℝ)) -
          (1 / 2 : ℝ) * (if oneMediumTriple Z Y (N - p) then (1 : ℝ) else 0) -
          (if zeroMediumTriple Y (N - p) then (1 : ℝ) else 0)) * primeShiftWeight mode N p =
      ordinaryScore mode N Z Y - switchedTripleSum mode N Z Y := by
    have hexp : ∀ p ∈ A,
        ((1 : ℝ) -
          (1 / 2 : ℝ) * (((M.filter (fun q => q ∣ N - p)).card : ℝ)) -
          (((L.filter (fun q => q ^ 2 ∣ N - p)).card : ℝ)) -
          (1 / 2 : ℝ) * (if oneMediumTriple Z Y (N - p) then (1 : ℝ) else 0) -
          (if zeroMediumTriple Y (N - p) then (1 : ℝ) else 0)) * primeShiftWeight mode N p =
        primeShiftWeight mode N p -
          (1 / 2 : ℝ) * ((((M.filter (fun q => q ∣ N - p)).card : ℝ)) * primeShiftWeight mode N p) -
          ((((L.filter (fun q => q ^ 2 ∣ N - p)).card : ℝ)) * primeShiftWeight mode N p) -
          (1 / 2 : ℝ) * ((if oneMediumTriple Z Y (N - p) then (1 : ℝ) else 0) * primeShiftWeight mode N p) -
          ((if zeroMediumTriple Y (N - p) then (1 : ℝ) else 0) * primeShiftWeight mode N p) := fun p _ => by
      ring
    rw [Finset.sum_congr rfl hexp,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hcomm_med, hcomm_sq, hT1, hT0]
    unfold ordinaryScore switchedTripleSum
    ring
  rw [← hlhs_eq]
  exact hpoint.trans hgood_sum

theorem chen_pointwise_weighted_strict_ineq (mode : WeightMode) {N : ℕ} {Z Y : ℝ}
    (hZ1 : 1 ≤ Z) (hZY : Z ≤ Y) (hNY : (N : ℝ) < Z * Y ^ 3) :
    ordinaryScore mode N Z Y - switchedTripleSum mode N Z Y -
      (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight mode N (N - 1) else 0) ≤
      weightedChenCountStrict mode N := by
  have hbase := chen_pointwise_weighted_ineq mode hZ1 hZY hNY
  have hdiff : weightedChenCount mode N ≤
      weightedChenCountStrict mode N +
        (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight mode N (N - 1) else 0) := by
    unfold weightedChenCount weightedChenCountStrict
    set S_all := (Finset.range N).filter (fun p => p.Prime ∧ 0 < N - p ∧ omegaMult (N - p) ≤ 2)
    set S_str := (Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N - p ∧ omegaMult (N - p) ≤ 2)
    have hsplit : S_all = S_str ∪ S_all.filter (fun p => ¬ (2 ≤ N - p)) := by
      ext p
      simp only [S_all, S_str, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro h
        by_cases h2 : 2 ≤ N - p
        · exact Or.inl ⟨h.1, h.2.1, h2, h.2.2.2⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h, _⟩)
        · exact ⟨h1, h2, by lia, h4⟩
        · exact h
    have hdisj : Disjoint S_str (S_all.filter (fun p => ¬ (2 ≤ N - p))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2.2.1
    rw [hsplit, Finset.sum_union hdisj]
    have hrem_le :
        ∑ p ∈ S_all.filter (fun p => ¬ (2 ≤ N - p)), primeShiftWeight mode N p ≤
          if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight mode N (N - 1) else 0 := by
      by_cases hcond : (N - 1).Prime ∧ 1 ≤ N
      · simp only [hcond]
        have hsub : S_all.filter (fun p => ¬ (2 ≤ N - p)) ⊆ {N - 1} := by
          intro p hp
          simp only [S_all, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hp ⊢
          lia
        calc
          ∑ p ∈ S_all.filter (fun p => ¬ (2 ≤ N - p)), primeShiftWeight mode N p
              ≤ ∑ p ∈ ({N - 1} : Finset ℕ), primeShiftWeight mode N p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
              simp only [Finset.mem_singleton] at hp
              subst hp
              exact primeShiftWeight_nonneg mode hcond.1.one_le (Nat.sub_le N 1)
          _ = primeShiftWeight mode N (N - 1) := by simp
      · simp only [hcond, ite_false]
        have hempty : S_all.filter (fun p => ¬ (2 ≤ N - p)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          simp only [S_all, Finset.mem_filter, Finset.mem_range] at hp
          have hpeq : p = N - 1 := by lia
          have hN1 : 1 ≤ N := by lia
          subst hpeq
          exact hcond ⟨hp.1.2.1, hN1⟩
        rw [hempty]
        simp
    linarith
  linarith

theorem exists_prime_add_omegaMult_le_two_of_weightedChenCount_pos
    {mode : WeightMode} {N : ℕ} (hpos : 0 < weightedChenCount mode N) :
    ∃ p : ℕ, p < N ∧ p.Prime ∧ 0 < N - p ∧ omegaMult (N - p) ≤ 2 := by
  unfold weightedChenCount at hpos
  by_contra hnone
  push Not at hnone
  have hzero :
      ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ 0 < N - p ∧ omegaMult (N - p) ≤ 2),
        primeShiftWeight mode N p = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact absurd hp.2.2.2 (not_le.mpr (hnone p hp.1 hp.2.1 hp.2.2.1))
  linarith

theorem exists_prime_add_prime_or_semiprime_of_strict_pos
    {mode : WeightMode} {N : ℕ} (hpos : 0 < weightedChenCountStrict mode N) :
    ∃ p m : ℕ, p.Prime ∧ p + m = N ∧ 2 ≤ m ∧ omegaMult m ≤ 2 ∧
      (m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q * r) := by
  unfold weightedChenCountStrict at hpos
  have hne : ((Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N - p ∧ omegaMult (N - p) ≤ 2)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hpos
  rcases hne with ⟨p, hp⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  refine ⟨p, N - p, hp.2.1, Nat.add_sub_of_le hp.1.le, hp.2.2.1, hp.2.2.2, ?_⟩
  set m := N - p
  have hm_ne0 : m ≠ 0 := by lia
  have hm_ne1 : m ≠ 1 := by lia
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm_ne0
  have hlen : m.primeFactorsList.length ≤ 2 := hp.2.2.2
  match hL : m.primeFactorsList with
  | [] =>
    rw [hL] at hprod
    simp at hprod
    exact absurd hprod.symm hm_ne1
  | [q] =>
    left
    have hq_mem : q ∈ m.primeFactorsList := by rw [hL]; simp
    have hq_eq : q = m := by rw [hL] at hprod; simpa using hprod
    rw [← hq_eq]
    exact Nat.prime_of_mem_primeFactorsList hq_mem
  | [q, r] =>
    right
    have hq_mem : q ∈ m.primeFactorsList := by rw [hL]; simp
    have hr_mem : r ∈ m.primeFactorsList := by rw [hL]; simp
    have hqr_eq : q * r = m := by rw [hL] at hprod; simpa using hprod
    exact ⟨q, r, Nat.prime_of_mem_primeFactorsList hq_mem,
      Nat.prime_of_mem_primeFactorsList hr_mem, hqr_eq.symm⟩
  | _ :: _ :: _ :: _ =>
    simp [hL] at hlen

def primeBinSet (N stepInv j : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun q =>
    q.Prime ∧ ¬ q ∣ N ∧
    Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)) < (q : ℝ) ∧
    (q : ℝ) ≤ Real.exp ((j : ℝ) / (stepInv : ℝ))

theorem sum_mediumPrimes_eq_sum_bins {N stepInv a b : ℕ} (hsi : 0 < stepInv) (hab : a ≤ b)
    (f : ℕ → ℝ) :
    (∑ q ∈ mediumPrimesReal N (Real.exp ((a : ℝ) / (stepInv : ℝ)))
        (Real.exp ((b : ℝ) / (stepInv : ℝ))), f q) =
      ∑ j ∈ Finset.Ico (a + 1) (b + 1), ∑ q ∈ primeBinSet N stepInv j, f q := by
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty]
    apply Finset.sum_eq_zero
    intro q hq
    simp only [mediumPrimesReal, Finset.mem_filter] at hq
    linarith [hq.2.2.2.1, hq.2.2.2.2]
  | succ k hak ih =>
    have hsplit_ico : Finset.Ico (a + 1) (k + 1 + 1) =
        insert (k + 1) (Finset.Ico (a + 1) (k + 1)) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      lia
    have hnotmem : k + 1 ∉ Finset.Ico (a + 1) (k + 1) := by simp
    rw [hsplit_ico, Finset.sum_insert hnotmem, ← ih]
    have hset : mediumPrimesReal N (Real.exp ((a : ℝ) / (stepInv : ℝ)))
          (Real.exp (((k + 1 : ℕ) : ℝ) / (stepInv : ℝ))) =
        primeBinSet N stepInv (k + 1) ∪
          mediumPrimesReal N (Real.exp ((a : ℝ) / (stepInv : ℝ)))
            (Real.exp ((k : ℝ) / (stepInv : ℝ))) := by
      ext q
      simp only [mediumPrimesReal, primeBinSet, Finset.mem_union, Finset.mem_filter,
        Finset.mem_range, Nat.add_sub_cancel]
      have hmono : Real.exp ((a : ℝ) / (stepInv : ℝ)) ≤ Real.exp ((k : ℝ) / (stepInv : ℝ)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hak) hsiR.le)
      have hmono2 : Real.exp ((k : ℝ) / (stepInv : ℝ)) ≤
          Real.exp (((k + 1 : ℕ) : ℝ) / (stepInv : ℝ)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hsiR.le)
      constructor
      · rintro ⟨hqN, hqp, hqn, hqa, hqk1⟩
        by_cases hqk : (q : ℝ) ≤ Real.exp ((k : ℝ) / (stepInv : ℝ))
        · exact Or.inr ⟨hqN, hqp, hqn, hqa, hqk⟩
        · exact Or.inl ⟨hqN, hqp, hqn, lt_of_not_ge hqk, hqk1⟩
      · rintro (⟨hqN, hqp, hqn, hqk, hqk1⟩ | ⟨hqN, hqp, hqn, hqa, hqk⟩)
        · exact ⟨hqN, hqp, hqn, lt_of_le_of_lt hmono hqk, hqk1⟩
        · exact ⟨hqN, hqp, hqn, hqa, hqk.trans hmono2⟩
    have hdisj : Disjoint (primeBinSet N stepInv (k + 1))
        (mediumPrimesReal N (Real.exp ((a : ℝ) / (stepInv : ℝ)))
          (Real.exp ((k : ℝ) / (stepInv : ℝ)))) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [primeBinSet, mediumPrimesReal, Finset.mem_filter, Nat.add_sub_cancel] at hq1 hq2
      linarith [hq1.2.2.2.1, hq2.2.2.2.2]
    rw [hset, Finset.sum_union hdisj]

theorem sum_largePrimes_eq_sum_bins_add_tail {N stepInv z c : ℕ} (hsi : 0 < stepInv) (hzc : z ≤ c)
    (f : ℕ → ℝ) :
    (∑ q ∈ largePrimesReal N (Real.exp ((z : ℝ) / (stepInv : ℝ))), f q) =
      (∑ j ∈ Finset.Ico (z + 1) (c + 1), ∑ q ∈ primeBinSet N stepInv j, f q) +
      ∑ q ∈ largePrimesReal N (Real.exp ((c : ℝ) / (stepInv : ℝ))), f q := by
  rw [← sum_mediumPrimes_eq_sum_bins hsi hzc f]
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  have hmono : Real.exp ((z : ℝ) / (stepInv : ℝ)) ≤ Real.exp ((c : ℝ) / (stepInv : ℝ)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hzc) hsiR.le)
  have hset : largePrimesReal N (Real.exp ((z : ℝ) / (stepInv : ℝ))) =
      mediumPrimesReal N (Real.exp ((z : ℝ) / (stepInv : ℝ))) (Real.exp ((c : ℝ) / (stepInv : ℝ))) ∪
      largePrimesReal N (Real.exp ((c : ℝ) / (stepInv : ℝ))) := by
    ext q
    simp only [largePrimesReal, mediumPrimesReal, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hqN, hqp, hqn, hqz⟩
      by_cases hqc : (q : ℝ) ≤ Real.exp ((c : ℝ) / (stepInv : ℝ))
      · exact Or.inl ⟨hqN, hqp, hqn, hqz, hqc⟩
      · exact Or.inr ⟨hqN, hqp, hqn, lt_of_not_ge hqc⟩
    · rintro (⟨hqN, hqp, hqn, hqz, _⟩ | ⟨hqN, hqp, hqn, hqc⟩)
      · exact ⟨hqN, hqp, hqn, hqz⟩
      · exact ⟨hqN, hqp, hqn, lt_of_le_of_lt hmono hqc⟩
  have hdisj : Disjoint
      (mediumPrimesReal N (Real.exp ((z : ℝ) / (stepInv : ℝ))) (Real.exp ((c : ℝ) / (stepInv : ℝ))))
      (largePrimesReal N (Real.exp ((c : ℝ) / (stepInv : ℝ)))) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [mediumPrimesReal, largePrimesReal, Finset.mem_filter] at hq1 hq2
    linarith [hq1.2.2.2.2, hq2.2.2.2]
  rw [hset, Finset.sum_union hdisj]

private theorem sum_odd_nat (K : ℕ) :
    ∑ m ∈ Finset.range K, (2 * (m : ℝ) + 1) = (K : ℝ) ^ 2 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_odd_sq_nat (K : ℕ) :
    ∑ m ∈ Finset.range K, (2 * (m : ℝ) + 1) ^ 2 = (K : ℝ) * (4 * (K : ℝ) ^ 2 - 1) / 3 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_odd_multiples_modeWeight_le (mode : WeightMode) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {K : ℕ} (hK : ∀ m < K, ((2 * m + 1 : ℕ) : ℝ) * δ < 1) :
    (∑ m ∈ Finset.range K, modeWeight mode (1 - ((2 * m + 1 : ℕ) : ℝ) * δ)) ≤
      (1 / modeNormConst mode) / (2 * δ) + modeWeightMax mode := by
  cases K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have h1 : (0 : ℝ) < (1 / modeNormConst mode) / (2 * δ) :=
      div_pos (div_pos zero_lt_one (modeNormConst_pos mode)) (by linarith)
    linarith [modeWeightMax_pos mode]
  | succ k =>
    have hlast : (2 * (k : ℝ) + 1) * δ < 1 := by
      have h := hK k (Nat.lt_succ_self k)
      push_cast at h
      exact h
    set K_R : ℝ := ((k + 1 : ℕ) : ℝ)
    have hK_eq : K_R = (k : ℝ) + 1 := by simp [K_R]
    have h2K_sub : (2 * K_R - 1) * δ < 1 := by rw [hK_eq]; linarith
    cases mode with
    | linear =>
      simp only [modeWeight, modeNormConst, modeWeightMax, sub_sub_cancel]
      have hsum : (∑ m ∈ Finset.range (k + 1), ((2 * m + 1 : ℕ) : ℝ) * δ) = K_R ^ 2 * δ := by
        rw [← Finset.sum_mul]
        have heq : (∑ m ∈ Finset.range (k + 1), ((2 * m + 1 : ℕ) : ℝ)) = K_R ^ 2 := by
          simpa [K_R] using sum_odd_nat (k + 1)
        rw [heq]
      rw [hsum]

      have h2Kδ : 2 * K_R * δ < 1 + δ := by linarith
      have hK_nn : 0 ≤ K_R := Nat.cast_nonneg _
      have hsq : (2 * K_R * δ) ^ 2 ≤ (1 + δ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2Kδ.le 2
      have htarget : K_R ^ 2 * δ ≤ (1 / 2 : ℝ) / (2 * δ) + 1 := by
        have h4δ : 0 < 4 * δ := by linarith
        rw [show (1 / 2 : ℝ) / (2 * δ) + 1 = (1 + 4 * δ) / (4 * δ) by field_simp [hδ0.ne']; ring]
        rw [le_div_iff₀ h4δ]
        nlinarith
      exact htarget
    | quad =>
      simp only [modeWeight, modeNormConst, modeWeightMax]
      have hterm : ∀ m ∈ Finset.range (k + 1),
          (1 - ((2 * m + 1 : ℕ) : ℝ) * δ) * (1 - (1 - ((2 * m + 1 : ℕ) : ℝ) * δ)) =
            (2 * (m : ℝ) + 1) * δ - (2 * (m : ℝ) + 1) ^ 2 * δ ^ 2 := fun m _ => by
        push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        sum_odd_nat, sum_odd_sq_nat]
      change K_R ^ 2 * δ - K_R * (4 * K_R ^ 2 - 1) / 3 * δ ^ 2 ≤ (1 / 6 : ℝ) / (2 * δ) + 1 / 4
      have hrhs : (1 / 6 : ℝ) / (2 * δ) + 1 / 4 = 1 / (12 * δ) + 1 / 4 := by
        field_simp [hδ0.ne']; ring
      rw [hrhs]
      by_cases hk0 : k = 0
      · subst hk0
        have hK1 : K_R = 1 := by simp [K_R]
        rw [hK1]
        have h12 : 0 ≤ 1 / (12 * δ) := by positivity
        nlinarith [sq_nonneg (δ - 1 / 2)]
      ·
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
        have hK2 : 2 ≤ K_R := by rw [hK_eq]; linarith
        have h3δ : 3 * δ < 1 := by nlinarith
        have hKδ : K_R * δ < 2 / 3 := by nlinarith
        have hKδ_nn : 0 ≤ K_R * δ := by positivity

        have hcubic : (K_R * δ) ^ 2 - (4 / 3 : ℝ) * (K_R * δ) ^ 3 ≤ 1 / 12 := by
          have hfac : 1 / 12 - ((K_R * δ) ^ 2 - (4 / 3 : ℝ) * (K_R * δ) ^ 3) =
              (1 - 2 * (K_R * δ)) ^ 2 * (1 + 4 * (K_R * δ)) / 12 := by ring
          have hnn : 0 ≤ (1 - 2 * (K_R * δ)) ^ 2 * (1 + 4 * (K_R * δ)) / 12 := by positivity
          linarith
        have hdiv : ((K_R * δ) ^ 2 - (4 / 3 : ℝ) * (K_R * δ) ^ 3) / δ ≤ 1 / (12 * δ) := by
          have h1 := div_le_div_of_nonneg_right hcubic hδ0.le
          have h2 : (1 / 12 : ℝ) / δ = 1 / (12 * δ) := by field_simp [hδ0.ne']
          linarith
        have hrem : K_R * δ ^ 2 / 3 ≤ 1 / 4 := by nlinarith
        have hsplit : K_R ^ 2 * δ - K_R * (4 * K_R ^ 2 - 1) / 3 * δ ^ 2 =
            ((K_R * δ) ^ 2 - (4 / 3 : ℝ) * (K_R * δ) ^ 3) / δ + K_R * δ ^ 2 / 3 := by
          field_simp [hδ0.ne']; ring
        linarith

theorem unsieved_square_tail_bound (mode : WeightMode) {N : ℕ} (heven : Even N) (hN4 : 4 ≤ N)
    {Z T : ℝ} :
    (∑ q ∈ largePrimesReal N T,
      ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight mode N p) ≤
      (Real.log (N : ℝ) / 2) *
        (∑ q ∈ largePrimesReal N T, (1 : ℝ) / ((q : ℝ) ^ 2)) * modeVolumeX mode (N : ℝ) +
      modeWeightMax mode * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have hNpos : 0 < N := by lia
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ N))

  have hper_q : ∀ q ∈ largePrimesReal N T,
      (∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight mode N p) ≤
        if q ^ 2 < N then
          Real.log (N : ℝ) * (modeVolumeX mode (N : ℝ) / (2 * (q : ℝ) ^ 2) + modeWeightMax mode)
        else 0 := by
    intro q hq
    simp only [largePrimesReal, Finset.mem_filter, Finset.mem_range] at hq
    rcases hq with ⟨_, hq_prime, hq_ndvd, _⟩
    by_cases hq2N : q ^ 2 < N
    · simp only [hq2N, ↓reduceIte]
      have hq2_pos : 0 < q ^ 2 := pow_pos hq_prime.pos 2
      have hq_odd : Odd q := hq_prime.odd_of_ne_two fun h2 => by
        subst h2; exact hq_ndvd (even_iff_two_dvd.mp heven)
      set K := ((N - 1) / q ^ 2 + 1) / 2

      let S_q := (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p)
      have hmap_in : ∀ p ∈ S_q,
          ∃ m ∈ Finset.range K, N - p = (2 * m + 1) * q ^ 2 := by
        intro p hp
        simp only [S_q, sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
        rcases hp with ⟨⟨hpN, hp_prime, hp_ndvd, _⟩, ⟨k, hk⟩⟩
        have hp_odd : Odd p := hp_prime.odd_of_ne_two fun h2 => by
          subst h2; exact hp_ndvd (even_iff_two_dvd.mp heven)
        have hNp_pos : 0 < N - p := Nat.sub_pos_of_lt hpN
        have hNp_odd : Odd (N - p) := by
          rcases heven with ⟨a, ha⟩
          rcases hp_odd with ⟨b, hb⟩
          refine ⟨a - b - 1, ?_⟩
          lia
        have hk_odd : Odd k := by
          rw [mul_comm] at hk
          rw [hk] at hNp_odd
          exact (Nat.odd_mul.mp hNp_odd).1
        rcases hk_odd with ⟨m, rfl⟩
        have hNp_le : N - p ≤ N - 1 := by lia
        have h2m1_le : 2 * m + 1 ≤ (N - 1) / q ^ 2 := by
          rw [Nat.le_div_iff_mul_le hq2_pos]
          rw [mul_comm] at hk
          lia
        exact ⟨m, Finset.mem_range.mpr (by lia), by rw [mul_comm]; exact hk⟩

      have hstep1 :
          ∑ p ∈ S_q, primeShiftWeight mode N p ≤
            Real.log (N : ℝ) *
              ∑ m ∈ Finset.range K, modeWeight mode (1 - ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ)) := by
        rw [Finset.mul_sum]
        let φ : ℕ → ℕ := fun p => ((N - p) / q ^ 2 - 1) / 2
        have hφ_maps : ∀ p ∈ S_q, φ p ∈ Finset.range K := fun p hp => by
          rcases hmap_in p hp with ⟨m, hmK, hmEq⟩
          have hdiv : (N - p) / q ^ 2 = 2 * m + 1 := by
            rw [hmEq, Nat.mul_div_cancel _ hq2_pos]
          have hφ_eq : φ p = m := by dsimp [φ]; rw [hdiv]; lia
          rwa [hφ_eq]
        have hφ_inj : Set.InjOn φ (S_q : Set ℕ) := by
          intro p₁ hp₁ p₂ hp₂ heq
          rcases hmap_in p₁ hp₁ with ⟨m₁, _, hm₁⟩
          rcases hmap_in p₂ hp₂ with ⟨m₂, _, hm₂⟩
          have h1 : φ p₁ = m₁ := by dsimp [φ]; rw [hm₁, Nat.mul_div_cancel _ hq2_pos]; lia
          have h2 : φ p₂ = m₂ := by dsimp [φ]; rw [hm₂, Nat.mul_div_cancel _ hq2_pos]; lia
          have hm12 : m₁ = m₂ := by rw [← h1, ← h2, heq]
          have hsub_eq : N - p₁ = N - p₂ := by rw [hm₁, hm₂, hm12]
          have hp₁N : p₁ < N := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1)
          have hp₂N : p₂ < N := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1)
          lia
        calc
          ∑ p ∈ S_q, primeShiftWeight mode N p
              ≤ ∑ p ∈ S_q, Real.log (N : ℝ) *
                  modeWeight mode (1 - ((2 * φ p + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ)) := by
                refine Finset.sum_le_sum fun p hp => ?_
                rcases hmap_in p hp with ⟨m, _, hmEq⟩
                have hφ_eq : φ p = m := by dsimp [φ]; rw [hmEq, Nat.mul_div_cancel _ hq2_pos]; lia
                rw [hφ_eq]
                have hpN : p < N := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
                have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
                have harg : (p : ℝ) / (N : ℝ) =
                    1 - ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ) := by
                  have hNpR : (N : ℝ) - (p : ℝ) = ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) := by
                    have hcast : ((N - p : ℕ) : ℝ) = (((2 * m + 1) * q ^ 2 : ℕ) : ℝ) := by
                      exact_mod_cast hmEq
                    rw [Nat.cast_sub hpN.le, Nat.cast_mul] at hcast
                    exact hcast
                  field_simp [hNR.ne']
                  linarith
                unfold primeShiftWeight
                rw [harg]
                have hw_nn : 0 ≤ modeWeight mode ((p : ℝ) / (N : ℝ)) :=
                  modeWeight_nonneg mode (div_nonneg (Nat.cast_nonneg p) hNR.le)
                    ((div_le_one hNR).mpr (by exact_mod_cast hpN.le))
                rw [← harg]
                exact mul_le_mul_of_nonneg_right
                  (Real.log_le_log (Nat.cast_pos.mpr hp_prime.pos) (by exact_mod_cast hpN.le)) hw_nn
          _ = ∑ m ∈ S_q.image φ,
                Real.log (N : ℝ) *
                  modeWeight mode (1 - ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ)) :=
                (Finset.sum_image (f := fun m => Real.log (N : ℝ) *
                  modeWeight mode (1 - ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ)))
                  (fun a ha b hb h => hφ_inj ha hb h)).symm
          _ ≤ ∑ m ∈ Finset.range K,
                Real.log (N : ℝ) *
                  modeWeight mode (1 - ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ)) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
                · intro m hm
                  rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
                  exact hφ_maps p hp
                · intro m hm _
                  have hmK : m < K := Finset.mem_range.mp hm
                  have hmul_lt : (2 * m + 1) * q ^ 2 < N := by
                    have h1 : 2 * m + 1 ≤ (N - 1) / q ^ 2 := by lia
                    have h2 := Nat.mul_le_mul_right (q ^ 2) h1
                    have h3 := Nat.div_mul_le_self (N - 1) (q ^ 2)
                    lia
                  have hu1 : ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
                    rw [div_le_one hNR]
                    exact_mod_cast hmul_lt.le
                  have hu0 : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ) := by positivity
                  exact mul_nonneg hlogN_nn (modeWeight_nonneg mode (by linarith) (by linarith))
      set δ : ℝ := ((q ^ 2 : ℕ) : ℝ) / (N : ℝ)
      have hδ0 : 0 < δ := div_pos (Nat.cast_pos.mpr hq2_pos) hNR
      have hδ1 : δ < 1 := (div_lt_one hNR).mpr (by exact_mod_cast hq2N)
      have hK_lt : ∀ m < K, ((2 * m + 1 : ℕ) : ℝ) * δ < 1 := fun m hm => by
        have h1 : 2 * m + 1 ≤ (N - 1) / q ^ 2 := by lia
        have h2 : (2 * m + 1) * q ^ 2 < N := by
          have := Nat.mul_le_mul_right (q ^ 2) h1
          have := Nat.div_mul_le_self (N - 1) (q ^ 2)
          lia
        dsimp [δ]
        rw [mul_div_assoc', div_lt_one hNR]
        exact_mod_cast h2
      have hriem := sum_odd_multiples_modeWeight_le mode hδ0 hδ1 hK_lt
      have hrew : (∑ m ∈ Finset.range K,
            modeWeight mode (1 - ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ))) =
          ∑ m ∈ Finset.range K, modeWeight mode (1 - ((2 * m + 1 : ℕ) : ℝ) * δ) := by
        refine Finset.sum_congr rfl fun m _ => by dsimp [δ]; rw [mul_div_assoc']
      have hvol_eq : (1 / modeNormConst mode) / (2 * δ) =
          modeVolumeX mode (N : ℝ) / (2 * (q : ℝ) ^ 2) := by
        unfold modeVolumeX
        dsimp [δ]
        push_cast
        have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
        have hnc : modeNormConst mode ≠ 0 := (modeNormConst_pos mode).ne'
        field_simp [hqR, hNR.ne', hnc]
      rw [hrew] at hstep1
      rw [hvol_eq] at hriem
      exact hstep1.trans (mul_le_mul_of_nonneg_left hriem hlogN_nn)
    · simp only [hq2N, ↓reduceIte]
      have hempty : (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        simp only [sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
        have hpos : 0 < N - p := Nat.sub_pos_of_lt hp.1.1
        have hle : q ^ 2 ≤ N - p := Nat.le_of_dvd hpos hp.2
        have hlt : N - p < N := Nat.sub_lt hNpos hp.1.2.1.pos
        lia
      simp [hempty]

  have hsum_q := Finset.sum_le_sum hper_q

  have hcard_le : (((largePrimesReal N T).filter (fun q => q ^ 2 < N)).card : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hsub : (largePrimesReal N T).filter (fun q => q ^ 2 < N) ⊆ Finset.range (Nat.sqrt N + 1) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
      have hsq : q ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by rw [← sq]; exact hq.2.le)
      lia

    have hsub1 : (largePrimesReal N T).filter (fun q => q ^ 2 < N) ⊆ Finset.Icc 1 (Nat.sqrt N) := by
      intro q hq
      simp only [largePrimesReal, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      exact ⟨hq.1.2.1.one_le, Nat.le_sqrt.mpr (by rw [← sq]; exact hq.2.le)⟩
    have hcard_nat : ((largePrimesReal N T).filter (fun q => q ^ 2 < N)).card ≤ Nat.sqrt N := by
      simpa using Finset.card_le_card hsub1
    have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hNR.le, sq]
      exact_mod_cast Nat.sqrt_le N
    exact (by exact_mod_cast hcard_nat : (((largePrimesReal N T).filter (fun q => q ^ 2 < N)).card : ℝ) ≤
      (Nat.sqrt N : ℝ)).trans hsqrt_le

  have hrhs_le :
      (∑ q ∈ largePrimesReal N T,
        if q ^ 2 < N then
          Real.log (N : ℝ) * (modeVolumeX mode (N : ℝ) / (2 * (q : ℝ) ^ 2) + modeWeightMax mode)
        else 0) ≤
      (Real.log (N : ℝ) / 2) *
        (∑ q ∈ largePrimesReal N T, (1 : ℝ) / ((q : ℝ) ^ 2)) * modeVolumeX mode (N : ℝ) +
      modeWeightMax mode * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    have hsplit :
        (∑ q ∈ largePrimesReal N T,
          if q ^ 2 < N then
            Real.log (N : ℝ) * (modeVolumeX mode (N : ℝ) / (2 * (q : ℝ) ^ 2) + modeWeightMax mode)
          else 0) =
        (∑ q ∈ (largePrimesReal N T).filter (fun q => q ^ 2 < N),
          Real.log (N : ℝ) * (modeVolumeX mode (N : ℝ) / (2 * (q : ℝ) ^ 2))) +
        (∑ q ∈ (largePrimesReal N T).filter (fun q => q ^ 2 < N),
          Real.log (N : ℝ) * modeWeightMax mode) := by
      rw [← Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]
    have hpart1 :
        (∑ q ∈ (largePrimesReal N T).filter (fun q => q ^ 2 < N),
          Real.log (N : ℝ) * (modeVolumeX mode (N : ℝ) / (2 * (q : ℝ) ^ 2))) ≤
        (Real.log (N : ℝ) / 2) *
          (∑ q ∈ largePrimesReal N T, (1 : ℝ) / ((q : ℝ) ^ 2)) * modeVolumeX mode (N : ℝ) := by
      have hfactor : ∀ q : ℕ,
          Real.log (N : ℝ) * (modeVolumeX mode (N : ℝ) / (2 * (q : ℝ) ^ 2)) =
            (Real.log (N : ℝ) / 2 * modeVolumeX mode (N : ℝ)) * ((1 : ℝ) / ((q : ℝ) ^ 2)) := fun q => by
        ring
      rw [Finset.sum_congr rfl (fun q _ => hfactor q), ← Finset.mul_sum]
      have hsub_sum :
          (∑ q ∈ (largePrimesReal N T).filter (fun q => q ^ 2 < N), (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
            ∑ q ∈ largePrimesReal N T, (1 : ℝ) / ((q : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      have hcoeff_nn : 0 ≤ Real.log (N : ℝ) / 2 * modeVolumeX mode (N : ℝ) :=
        mul_nonneg (by linarith) (modeVolumeX_pos mode hNR).le
      calc
        (Real.log (N : ℝ) / 2 * modeVolumeX mode (N : ℝ)) *
            (∑ q ∈ (largePrimesReal N T).filter (fun q => q ^ 2 < N), (1 : ℝ) / ((q : ℝ) ^ 2))
            ≤ (Real.log (N : ℝ) / 2 * modeVolumeX mode (N : ℝ)) *
                (∑ q ∈ largePrimesReal N T, (1 : ℝ) / ((q : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hsub_sum hcoeff_nn
        _ = (Real.log (N : ℝ) / 2) *
              (∑ q ∈ largePrimesReal N T, (1 : ℝ) / ((q : ℝ) ^ 2)) * modeVolumeX mode (N : ℝ) := by ring
    have hpart2 :
        (∑ q ∈ (largePrimesReal N T).filter (fun q => q ^ 2 < N),
          Real.log (N : ℝ) * modeWeightMax mode) ≤
        modeWeightMax mode * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcoeff_nn : 0 ≤ Real.log (N : ℝ) * modeWeightMax mode :=
        mul_nonneg hlogN_nn (modeWeightMax_pos mode).le
      calc
        (((largePrimesReal N T).filter (fun q => q ^ 2 < N)).card : ℝ) *
            (Real.log (N : ℝ) * modeWeightMax mode)
            ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) * modeWeightMax mode) :=
              mul_le_mul_of_nonneg_right hcard_le hcoeff_nn
        _ = modeWeightMax mode * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring
    linarith
  exact hsum_q.trans hrhs_le

def sievedVonMangoldt (mode : WeightMode) (N : ℕ) (Z : ℝ) : ℝ :=
  ∑ n ∈ (Finset.range N).filter (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n),
    vonMangoldtWeight mode N n

def sievedVonMangoldtDvd (mode : WeightMode) (N : ℕ) (Z : ℝ) (q₀ : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range N).filter (fun n =>
      q₀ ∣ N - n ∧ ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n),
    vonMangoldtWeight mode N n

theorem sum_sievedPrimes_dvd_le_vonMangoldt (mode : WeightMode) {N : ℕ} {Z : ℝ} (q₀ : ℕ) :
    (∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q₀ ∣ N - p), primeShiftWeight mode N p) ≤
      sievedVonMangoldtDvd mode N Z q₀ := by
  unfold sievedVonMangoldtDvd
  have heq :
      (∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q₀ ∣ N - p), primeShiftWeight mode N p) =
        ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q₀ ∣ N - p), vonMangoldtWeight mode N p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    exact (vonMangoldtWeight_eq_primeShiftWeight mode hp_prime).symm
  rw [heq]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    simp only [sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨hp.1.1, hp.2, fun r hr _ hrZ => hp.1.2.2.2 r hr hrZ⟩
  · intro n hn _
    exact vonMangoldtWeight_nonneg mode (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le

private theorem sum_log_prime_divisors_le {N : ℕ} (hN : 0 < N) :
    ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ p ∣ N), Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
  set S := (Finset.range N).filter (fun p => p.Prime ∧ p ∣ N)
  have hprod_dvd : (∏ p ∈ S, p) ∣ N := by
    refine Finset.prod_primes_dvd N (fun p hp => (Finset.mem_filter.mp hp).2.1.prime)
      (fun p hp => (Finset.mem_filter.mp hp).2.2)
  have hprod_pos : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
  have hprod_le : ∏ p ∈ S, p ≤ N := Nat.le_of_dvd hN hprod_dvd
  have hlog_prod : ∑ p ∈ S, Real.log (p : ℝ) = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.1.ne_zero]
  rw [hlog_prod]
  exact Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (by exact_mod_cast hprod_le)

private theorem minFac_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p ^ k).minFac = p := by
  have hne1 : p ^ k ≠ 1 := by
    intro h
    have := Nat.one_lt_pow hk hp.one_lt
    lia
  have hmf_p : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
  have hmf_dvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
  have hmf_dvd_p : (p ^ k).minFac ∣ p := hmf_p.dvd_of_dvd_pow hmf_dvd
  exact (Nat.prime_dvd_prime_iff_eq hmf_p hp).mp hmf_dvd_p

private theorem sum_vonMangoldt_proper_powers_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have hNpos : 0 < N := by lia
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ N))

  set P := (Finset.Icc 1 (Nat.sqrt N)).filter Nat.Prime
  set B := (Finset.range N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have hsub_nonzero :
      ∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ B, ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      simp only [B, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
    · intro n hn hnotB
      simp only [Finset.mem_filter] at hn
      simp only [B, Finset.mem_filter, not_and] at hnotB
      have hnotpp : ¬ IsPrimePow n := hnotB hn.1 hn.2
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp
  rw [hsub_nonzero]

  have hfiber_mem : ∀ n ∈ B, n.minFac ∈ P := fun n hn => by
    simp only [B, Finset.mem_filter, Finset.mem_range] at hn
    rcases hn.2.2 with ⟨p, k, hp, hk, hpk⟩
    have hp_nat : p.Prime := Nat.prime_iff.mpr hp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by lia
      subst hk1
      rw [pow_one] at hpk
      exact hn.2.1 (hpk ▸ hp_nat)
    have hmf : n.minFac = p := by
      rw [← hpk]
      exact minFac_prime_pow hp_nat (by lia)
    rw [hmf]
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hp_nat.one_le, Nat.le_sqrt.mpr ?_⟩, hp_nat⟩
    have hsq : p * p ≤ p ^ k := by
      rw [← sq]
      exact Nat.pow_le_pow_right hp_nat.pos hk2
    rw [hpk] at hsq
    exact hsq.trans hn.1.le
  rw [← Finset.sum_fiberwise_of_maps_to hfiber_mem]
  have hper_p : ∀ p ∈ P,
      (∑ n ∈ B.filter (fun n => n.minFac = p), ArithmeticFunction.vonMangoldt n) ≤ Real.log (N : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    set Fp := B.filter (fun n => n.minFac = p)
    have hterm : ∀ n ∈ Fp, ArithmeticFunction.vonMangoldt n = Real.log (p : ℝ) := fun n hn => by
      simp only [Fp, B, Finset.mem_filter] at hn
      simp only [ArithmeticFunction.vonMangoldt_apply, hn.1.2.2, ↓reduceIte, hn.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    by_cases hcard0 : Fp.card = 0
    · simp [hcard0, hlogN_nn]
    · have hpow_le : p ^ Fp.card ≤ N := by
        have hks : ∀ n ∈ Fp, 2 ≤ n.factorization p ∧ p ^ (n.factorization p) = n := fun n hn => by
          simp only [Fp, B, Finset.mem_filter] at hn
          rcases hn.1.2.2 with ⟨q, k, hq, hk, hqk⟩
          have hq_nat : q.Prime := Nat.prime_iff.mpr hq
          have hk2 : 2 ≤ k := by
            by_contra hlt
            have hk1 : k = 1 := by lia
            subst hk1
            rw [pow_one] at hqk
            exact hn.1.2.1 (hqk ▸ hq_nat)
          have hmf : n.minFac = q := by rw [← hqk]; exact minFac_prime_pow hq_nat (by lia)
          have hqp : q = p := hmf.symm.trans hn.2
          subst hqp
          have hfac : n.factorization q = k := by
            rw [← hqk, Nat.Prime.factorization_pow hq_nat, Finsupp.single_eq_same]
          rw [hfac]
          exact ⟨hk2, hqk⟩
        let f : ℕ → ℕ := fun n => n.factorization p
        have hf_inj : Set.InjOn f (Fp : Set ℕ) := fun n₁ hn₁ n₂ hn₂ heq => by
          rw [← (hks n₁ hn₁).2, ← (hks n₂ hn₂).2]
          exact congrArg (p ^ ·) heq
        have hne : (Fp.image f).Nonempty := (Finset.card_pos.mp (Nat.pos_of_ne_zero hcard0)).image f
        set kmax := (Fp.image f).max' hne
        have hkmax_mem : kmax ∈ Fp.image f := Finset.max'_mem _ hne
        rcases Finset.mem_image.mp hkmax_mem with ⟨n₀, hn₀, hn₀_eq⟩
        have hsub_Icc : Fp.image f ⊆ Finset.Icc 2 kmax := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
          exact Finset.mem_Icc.mpr ⟨(hks n hn).1, Finset.le_max' _ _ hk⟩
        have hcard_le_kmax : Fp.card ≤ kmax := by
          have h1 : Fp.card = (Fp.image f).card := (Finset.card_image_of_injOn hf_inj).symm
          have h2 : (Fp.image f).card ≤ (Finset.Icc 2 kmax).card := Finset.card_le_card hsub_Icc
          simp only [Nat.card_Icc] at h2
          lia
        have hn₀_lt : n₀ < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn₀).1).1
        calc
          p ^ Fp.card ≤ p ^ kmax := Nat.pow_le_pow_right hp_prime.pos hcard_le_kmax
          _ = p ^ (f n₀) := by rw [hn₀_eq]
          _ = n₀ := (hks n₀ hn₀).2
          _ ≤ N := hn₀_lt.le
      have hlog_pow : (Fp.card : ℝ) * Real.log (p : ℝ) = Real.log ((p ^ Fp.card : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
      rw [hlog_pow]
      exact Real.log_le_log (Nat.cast_pos.mpr (pow_pos hp_prime.pos _)) (by exact_mod_cast hpow_le)
  calc
    ∑ p ∈ P, ∑ n ∈ B.filter (fun n => n.minFac = p), ArithmeticFunction.vonMangoldt n
        ≤ ∑ _p ∈ P, Real.log (N : ℝ) := Finset.sum_le_sum hper_p
    _ = (P.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      have hP_le : (P.card : ℝ) ≤ Real.sqrt (N : ℝ) := by
        have h1 : P.card ≤ Nat.sqrt N := by
          simpa using Finset.card_le_card (Finset.filter_subset Nat.Prime (Finset.Icc 1 (Nat.sqrt N)))
        have h2 : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) hNR.le, sq]
          exact_mod_cast Nat.sqrt_le N
        exact (by exact_mod_cast h1 : (P.card : ℝ) ≤ (Nat.sqrt N : ℝ)).trans h2
      exact mul_le_mul_of_nonneg_right hP_le hlogN_nn

theorem vonMangoldt_sub_sievedPrimes_le (mode : WeightMode) {N : ℕ} (hN : 2 ≤ N) {Z : ℝ} :
    sievedVonMangoldt mode N Z -
      (∑ p ∈ sievedPrimesReal N Z, primeShiftWeight mode N p) ≤
      modeWeightMax mode * (Real.sqrt (N : ℝ) + 1) * Real.log (N : ℝ) := by
  set S_vm := (Finset.range N).filter (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n)
  set S_pr := sievedPrimesReal N Z
  have hsub : S_pr ⊆ S_vm := by
    intro p hp
    simp only [S_pr, sievedPrimesReal, S_vm, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨hp.1, fun r hr _ hrZ => hp.2.2.2 r hr hrZ⟩
  have hpr_eq : ∑ p ∈ S_pr, primeShiftWeight mode N p = ∑ p ∈ S_pr, vonMangoldtWeight mode N p :=
    Finset.sum_congr rfl fun p hp =>
      (vonMangoldtWeight_eq_primeShiftWeight mode (Finset.mem_filter.mp hp).2.1).symm
  unfold sievedVonMangoldt
  change (∑ n ∈ S_vm, vonMangoldtWeight mode N n) - (∑ p ∈ S_pr, primeShiftWeight mode N p) ≤ _
  rw [hpr_eq, ← Finset.sum_sdiff hsub]
  simp only [add_sub_cancel_right]

  have hdiff_sub : S_vm \ S_pr ⊆
      (Finset.range N).filter (fun n => ¬ n.Prime) ∪
      (Finset.range N).filter (fun n => n.Prime ∧ n ∣ N) := by
    intro n hn
    rcases Finset.mem_sdiff.mp hn with ⟨hnvm, hnnot⟩
    simp only [S_vm, Finset.mem_filter, Finset.mem_range] at hnvm
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    by_cases hnp : n.Prime
    · right
      refine ⟨hnvm.1, hnp, ?_⟩
      by_contra hndvd
      apply hnnot
      simp only [S_pr, sievedPrimesReal, Finset.mem_filter, Finset.mem_range]
      refine ⟨hnvm.1, hnp, hndvd, fun r hr hrZ hrdvd => ?_⟩
      have hrN : ¬ r ∣ N := not_dvd_of_dvd_sub_ob hnvm.1 hnp hndvd hr hrdvd
      exact hnvm.2 r hr hrN hrZ hrdvd
    · left; exact ⟨hnvm.1, hnp⟩
  have hdisj : Disjoint
      ((Finset.range N).filter (fun n => ¬ n.Prime))
      ((Finset.range N).filter (fun n => n.Prime ∧ n ∣ N)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by lia)
  have hvw_le : ∀ n ∈ Finset.range N,
      vonMangoldtWeight mode N n ≤ modeWeightMax mode * ArithmeticFunction.vonMangoldt n := fun n hn => by
    have hnN : n ≤ N := (Finset.mem_range.mp hn).le
    have hw : modeWeight mode ((n : ℝ) / (N : ℝ)) ≤ modeWeightMax mode :=
      modeWeight_le_max mode (div_nonneg (Nat.cast_nonneg n) hNR.le)
        ((div_le_one hNR).mpr (by exact_mod_cast hnN))
    unfold vonMangoldtWeight
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hw ArithmeticFunction.vonMangoldt_nonneg
  calc
    ∑ n ∈ S_vm \ S_pr, vonMangoldtWeight mode N n
        ≤ ∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Prime) ∪
            (Finset.range N).filter (fun n => n.Prime ∧ n ∣ N), vonMangoldtWeight mode N n :=
          Finset.sum_le_sum_of_subset_of_nonneg hdiff_sub fun n hn _ => by
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hn
            rcases hn with h | h <;> exact vonMangoldtWeight_nonneg mode h.1.le
    _ = (∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Prime), vonMangoldtWeight mode N n) +
        (∑ n ∈ (Finset.range N).filter (fun n => n.Prime ∧ n ∣ N), vonMangoldtWeight mode N n) :=
          Finset.sum_union hdisj
    _ ≤ (∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Prime),
          modeWeightMax mode * ArithmeticFunction.vonMangoldt n) +
        (∑ n ∈ (Finset.range N).filter (fun n => n.Prime ∧ n ∣ N),
          modeWeightMax mode * Real.log (n : ℝ)) := by
          apply add_le_add
          · exact Finset.sum_le_sum fun n hn => hvw_le n (Finset.mem_filter.mp hn).1
          · refine Finset.sum_le_sum fun n hn => ?_
            have hnp : n.Prime := (Finset.mem_filter.mp hn).2.1
            have h1 := hvw_le n (Finset.mem_filter.mp hn).1
            rwa [ArithmeticFunction.vonMangoldt_apply_prime hnp] at h1
    _ = modeWeightMax mode *
          ((∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n) +
           (∑ n ∈ (Finset.range N).filter (fun n => n.Prime ∧ n ∣ N), Real.log (n : ℝ))) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    _ ≤ modeWeightMax mode * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (sum_vonMangoldt_proper_powers_le hN) (sum_log_prime_divisors_le (by lia)))
            (modeWeightMax_pos mode).le
    _ = modeWeightMax mode * (Real.sqrt (N : ℝ) + 1) * Real.log (N : ℝ) := by ring

private theorem mul_exp_neg_half_antitone {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y * Real.exp (-y / 2) ≤ x * Real.exp (-x / 2) := by
  have hanti : AntitoneOn (fun t : ℝ => t * Real.exp (-t / 2)) (Set.Ici 2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 2) ?_ ?_ ?_
    · exact (continuous_id.mul (Real.continuous_exp.comp (continuous_id.neg.div_const 2))).continuousOn
    · intro t _
      exact (differentiableAt_id.mul
        ((differentiableAt_id.neg.div_const 2).exp)).differentiableWithinAt
    · intro t ht
      have ht2 : (2 : ℝ) ≤ t := by
        rw [interior_Ici] at ht
        exact le_of_lt ht
      have hd : HasDerivAt (fun u : ℝ => u * Real.exp (-u / 2))
          ((1 - t / 2) * Real.exp (-t / 2)) t := by
        have h1 : HasDerivAt (fun u : ℝ => -u / 2) (-1 / 2) t := by
          simpa using (hasDerivAt_id t).neg.div_const 2
        have h2 := (hasDerivAt_id t).mul h1.exp
        refine h2.congr_deriv ?_
        dsimp
        ring
      rw [hd.deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  exact hanti hx (hx.trans hxy) hxy

theorem endpoint_discrepancy_le (mode : WeightMode) {N : ℕ} {a v VNz : ℝ}
    (ha42 : (4283 / 100 : ℝ) ≤ a) (hlo : a ≤ Real.log (N : ℝ))
    (hv_pos : 0 < v) (hv_le : v ≤ VNz) :
    modeWeightMax mode * (2 * Real.sqrt (N : ℝ) + 2) * Real.log (N : ℝ) ≤
      ((3 * modeWeightMax mode * modeNormConst mode * a / v) * Real.exp (-a / 2)) *
        (modeVolumeX mode (N : ℝ) * VNz) := by
  have ha_pos : 0 < a := by linarith
  have hlogN_ge42 : (42 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have hN_ge_exp42 : Real.exp 42 ≤ (N : ℝ) := by
    by_cases hN0 : N = 0
    · subst hN0; simp at hlogN_ge42; linarith
    · exact (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))).mp hlogN_ge42
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hN_ge_pow : (2 : ℝ) ^ 42 ≤ (N : ℝ) := by
    calc
      (2 : ℝ) ^ 42 ≤ (Real.exp 1) ^ 42 := pow_le_pow_left₀ (by norm_num) hexp1 42
      _ = Real.exp 42 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (N : ℝ) := hN_ge_exp42
  have hNR_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by norm_num) hN_ge_pow
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hNR_pos.le]
    linarith [show (4 : ℝ) ≤ (2 : ℝ) ^ 42 by norm_num]
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by linarith
  have h2to3 : 2 * Real.sqrt (N : ℝ) + 2 ≤ 3 * Real.sqrt (N : ℝ) := by linarith
  have hsqrt_eq : Real.sqrt (N : ℝ) = (N : ℝ) * Real.exp (-Real.log (N : ℝ) / 2) := by
    have hexp_half : Real.exp (Real.log (N : ℝ) / 2) = Real.sqrt (N : ℝ) := by
      have hsq : Real.exp (Real.log (N : ℝ) / 2) ^ 2 = (N : ℝ) := by
        rw [← Real.exp_nat_mul]
        have h2 : ((2 : ℕ) : ℝ) * (Real.log (N : ℝ) / 2) = Real.log (N : ℝ) := by push_cast; ring
        rw [h2, Real.exp_log hNR_pos]
      conv_rhs => rw [← hsq]
      rw [Real.sqrt_sq (Real.exp_pos _).le]
    have hneg : Real.exp (-Real.log (N : ℝ) / 2) = (Real.sqrt (N : ℝ))⁻¹ := by
      rw [show -Real.log (N : ℝ) / 2 = -(Real.log (N : ℝ) / 2) by ring, Real.exp_neg, hexp_half]
    rw [hneg]
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR_pos
    have hmul : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNR_pos.le
    field_simp [hsq_pos.ne']
    linarith
  have hanti := mul_exp_neg_half_antitone (by linarith : (2 : ℝ) ≤ a) hlo
  have hsqrt_log : Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) * (a * Real.exp (-a / 2)) := by
    rw [hsqrt_eq]
    calc
      (N : ℝ) * Real.exp (-Real.log (N : ℝ) / 2) * Real.log (N : ℝ)
          = (N : ℝ) * (Real.log (N : ℝ) * Real.exp (-Real.log (N : ℝ) / 2)) := by ring
      _ ≤ (N : ℝ) * (a * Real.exp (-a / 2)) := mul_le_mul_of_nonneg_left hanti hNR_pos.le
  have hnc_pos := modeNormConst_pos mode
  have hM_pos := modeWeightMax_pos mode
  have hVN_ratio : 1 ≤ VNz / v := (one_le_div hv_pos).mpr hv_le
  calc
    modeWeightMax mode * (2 * Real.sqrt (N : ℝ) + 2) * Real.log (N : ℝ)
        ≤ modeWeightMax mode * (3 * Real.sqrt (N : ℝ)) * Real.log (N : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hlogN_nn
          exact mul_le_mul_of_nonneg_left h2to3 hM_pos.le
    _ = 3 * modeWeightMax mode * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by ring
    _ ≤ 3 * modeWeightMax mode * ((N : ℝ) * (a * Real.exp (-a / 2))) :=
          mul_le_mul_of_nonneg_left hsqrt_log (by positivity)
    _ = 3 * modeWeightMax mode * (N : ℝ) * (a * Real.exp (-a / 2)) * 1 := by ring
    _ ≤ 3 * modeWeightMax mode * (N : ℝ) * (a * Real.exp (-a / 2)) * (VNz / v) :=
          mul_le_mul_of_nonneg_left hVN_ratio (by positivity)
    _ = ((3 * modeWeightMax mode * modeNormConst mode * a / v) * Real.exp (-a / 2)) *
          (modeVolumeX mode (N : ℝ) * VNz) := by
          unfold modeVolumeX; field_simp [hv_pos.ne', hnc_pos.ne']

def sieveVolume (N : ℕ) (Z : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range (Nat.floor Z + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N),
    (1 - (1 : ℝ) / ((p : ℝ) - 1))

theorem sieveVolume_pos_of_even {N : ℕ} (heven : Even N) (Z : ℝ) : 0 < sieveVolume N Z := by
  unfold sieveVolume
  refine Finset.prod_pos fun p hp => ?_
  simp only [Finset.mem_filter] at hp
  have hp_ne2 : p ≠ 2 := fun h2 => hp.2.2 (h2 ▸ even_iff_two_dvd.mp heven)
  have hp3 : 3 ≤ p := by
    have := hp.2.1.two_le; lia
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hden : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have hinv : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hden
  linarith

def rosserDivisorSum (f : ℕ → ℝ) : Bool → ℕ → List (ℕ × ℕ) → ℝ
  | _, _, [] => f 1
  | false, cap, (p, cost) :: rest =>
    rosserDivisorSum f false cap rest -
      if cost ≤ cap ∧ 3 * cost < cap then
        rosserDivisorSum (fun d => f (p * d)) true (cap - cost) rest
      else 0
  | true, cap, (p, cost) :: rest =>
    rosserDivisorSum f true cap rest -
      if cost ≤ cap then
        rosserDivisorSum (fun d => f (p * d)) false (cap - cost) rest
      else 0

def rosserSupportCount : Bool → ℕ → List (ℕ × ℕ) → ℕ
  | _, _, [] => 1
  | false, cap, (_, cost) :: rest =>
    rosserSupportCount false cap rest +
      if cost ≤ cap ∧ 3 * cost < cap then rosserSupportCount true (cap - cost) rest else 0
  | true, cap, (_, cost) :: rest =>
    rosserSupportCount true cap rest +
      if cost ≤ cap then rosserSupportCount false (cap - cost) rest else 0

theorem rosserDivisorSum_zero (side : Bool) (cap : ℕ) (primes : List (ℕ × ℕ)) :
    rosserDivisorSum (fun _ => 0) side cap primes = 0 := by
  induction primes generalizing side cap with
  | nil => simp [rosserDivisorSum]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    cases side <;> simp [rosserDivisorSum, ih]

theorem rosserDivisorSum_add (f₁ f₂ : ℕ → ℝ) (side : Bool) (cap : ℕ) (primes : List (ℕ × ℕ)) :
    rosserDivisorSum (fun d => f₁ d + f₂ d) side cap primes =
      rosserDivisorSum f₁ side cap primes + rosserDivisorSum f₂ side cap primes := by
  induction primes generalizing f₁ f₂ side cap with
  | nil => simp [rosserDivisorSum]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    cases side <;> simp only [rosserDivisorSum] <;> split_ifs <;>
      simp only [ih, sub_zero] <;> ring

theorem rosserDivisorSum_const_mul (c : ℝ) (f : ℕ → ℝ) (side : Bool) (cap : ℕ)
    (primes : List (ℕ × ℕ)) :
    rosserDivisorSum (fun d => c * f d) side cap primes =
      c * rosserDivisorSum f side cap primes := by
  induction primes generalizing f side cap with
  | nil => simp [rosserDivisorSum]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    cases side <;> simp only [rosserDivisorSum] <;> split_ifs <;>
      simp only [ih, sub_zero, mul_sub]

theorem rosserDivisorSum_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℝ)
    (side : Bool) (cap : ℕ) (primes : List (ℕ × ℕ)) :
    rosserDivisorSum (fun d => ∑ x ∈ s, F x d) side cap primes =
      ∑ x ∈ s, rosserDivisorSum (F x) side cap primes := by
  induction s using Finset.induction_on with
  | empty => simp [rosserDivisorSum_zero]
  | @insert a s ha ih =>
    have heq : (fun d => ∑ x ∈ insert a s, F x d) = fun d => F a d + ∑ x ∈ s, F x d := by
      ext d; exact Finset.sum_insert ha
    rw [heq, rosserDivisorSum_add, ih, Finset.sum_insert ha]

theorem rosserDivisorSum_eval_eq_rosserWeight (primes : List (ℕ × ℕ))
    (hprimes : ∀ q ∈ primes, q.1.Prime) (hnodup : (primes.map Prod.fst).Nodup)
    (m : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ primes, q.1 ∈ S ↔ q.1 ∣ m) :
    ∀ (side : Bool) (cap base : ℕ),
      base ∣ m → (∀ q ∈ primes, Nat.Coprime q.1 base) →
      rosserDivisorSum (fun d => if base * d ∣ m then (1 : ℝ) else 0) side cap primes =
        (rosserWeight side cap primes S : ℝ) := by
  induction primes with
  | nil =>
    intro side cap base hbase _
    simp [rosserDivisorSum, rosserWeight, hbase]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hp_prime : p.Prime := hprimes (p, cost) (by simp)
    have hrest_primes : ∀ q ∈ rest, q.1.Prime := fun q hq => hprimes q (List.mem_cons_of_mem _ hq)
    have hrest_S : ∀ q ∈ rest, q.1 ∈ S ↔ q.1 ∣ m := fun q hq => hS q (List.mem_cons_of_mem _ hq)
    have ih_rest := ih hrest_primes hnodup.2 hrest_S
    intro side cap base hbase hcop
    have hcop_p : Nat.Coprime p base := hcop (p, cost) (by simp)
    have hcop_rest : ∀ q ∈ rest, Nat.Coprime q.1 base := fun q hq => hcop q (List.mem_cons_of_mem _ hq)
    have hcop_rest_p : ∀ q ∈ rest, Nat.Coprime q.1 (base * p) := fun q hq => by
      have hqp_ne : q.1 ≠ p := fun heq => hnodup.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      exact (hcop_rest q hq).mul_right ((hrest_primes q hq).coprime_iff_not_dvd.mpr fun hdvd =>
        hqp_ne ((Nat.prime_dvd_prime_iff_eq (hrest_primes q hq) hp_prime).mp hdvd))
    have hrew : (fun d => if base * (p * d) ∣ m then (1 : ℝ) else 0) =
        fun d => if (base * p) * d ∣ m then (1 : ℝ) else 0 := by
      ext d; rw [mul_assoc]
    have hp_mem : p ∈ S ↔ p ∣ m := hS (p, cost) (by simp)
    cases side with
    | false =>
      simp only [rosserDivisorSum, rosserWeight]
      rw [ih_rest false cap base hbase hcop_rest]
      by_cases hpS : p ∈ S
      · have hp_dvd : p ∣ m := hp_mem.mp hpS
        have hbp_dvd : base * p ∣ m := hcop_p.symm.mul_dvd_of_dvd_of_dvd hbase hp_dvd
        simp only [hpS, ↓reduceIte]
        split_ifs with hcond
        · rw [hrew, ih_rest true (cap - cost) (base * p) hbp_dvd hcop_rest_p]
          push_cast; ring
        · simp
      · have hp_ndvd : ¬ p ∣ m := fun hd => hpS (hp_mem.mpr hd)
        have hzero_fn : (fun d => if base * (p * d) ∣ m then (1 : ℝ) else 0) = fun _ => 0 := by
          ext d
          have hnd : ¬ base * (p * d) ∣ m := fun hdvd =>
            hp_ndvd (dvd_trans ⟨base * d, by ring⟩ hdvd)
          simp [hnd]
        simp only [hpS, ↓reduceIte]
        split_ifs
        · rw [hzero_fn, rosserDivisorSum_zero, sub_zero]
        · simp
    | true =>
      simp only [rosserDivisorSum, rosserWeight]
      rw [ih_rest true cap base hbase hcop_rest]
      by_cases hpS : p ∈ S
      · have hp_dvd : p ∣ m := hp_mem.mp hpS
        have hbp_dvd : base * p ∣ m := hcop_p.symm.mul_dvd_of_dvd_of_dvd hbase hp_dvd
        simp only [hpS, ↓reduceIte]
        split_ifs with hcond
        · rw [hrew, ih_rest false (cap - cost) (base * p) hbp_dvd hcop_rest_p]
          push_cast; ring
        · simp
      · have hp_ndvd : ¬ p ∣ m := fun hd => hpS (hp_mem.mpr hd)
        have hzero_fn : (fun d => if base * (p * d) ∣ m then (1 : ℝ) else 0) = fun _ => 0 := by
          ext d
          have hnd : ¬ base * (p * d) ∣ m := fun hdvd =>
            hp_ndvd (dvd_trans ⟨base * d, by ring⟩ hdvd)
          simp [hnd]
        simp only [hpS, ↓reduceIte]
        split_ifs
        · rw [hzero_fn, rosserDivisorSum_zero, sub_zero]
        · simp

private theorem coprime_prime_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ {xs : List ℕ}, (∀ q ∈ xs, q.Prime) → p ∉ xs → Nat.Coprime p xs.prod
  | [], _, _ => Nat.coprime_one_right p
  | q :: rest, hq, hnot => by
    simp only [List.mem_cons, not_or] at hnot
    simp only [List.prod_cons]
    have hqp : q.Prime := hq q (by simp)
    have h1 : Nat.Coprime p q :=
      hp.coprime_iff_not_dvd.mpr fun hdvd =>
        hnot.1 ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hdvd)
    exact h1.mul_right (coprime_prime_list_prod hp (fun r hr => hq r (List.mem_cons_of_mem _ hr)) hnot.2)

theorem rosserDivisorSum_congr {f₁ f₂ : ℕ → ℝ} (primes : List (ℕ × ℕ))
    (hcongr : ∀ d : ℕ, d ∣ (primes.map Prod.fst).prod → f₁ d = f₂ d) :
    ∀ (side : Bool) (cap : ℕ),
      rosserDivisorSum f₁ side cap primes = rosserDivisorSum f₂ side cap primes := by
  induction primes generalizing f₁ f₂ with
  | nil =>
    intro side cap
    simp only [rosserDivisorSum]
    exact hcongr 1 (dvd_refl 1)
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    intro side cap
    have hrest : ∀ d : ℕ, d ∣ (rest.map Prod.fst).prod → f₁ d = f₂ d := fun d hd =>
      hcongr d (dvd_trans hd (dvd_mul_left _ p))
    have hmul : ∀ d : ℕ, d ∣ (rest.map Prod.fst).prod → f₁ (p * d) = f₂ (p * d) := fun d hd =>
      hcongr (p * d) (by simpa [List.map_cons, List.prod_cons] using mul_dvd_mul_left p hd)
    cases side <;> simp only [rosserDivisorSum] <;> split_ifs
    · rw [ih hrest, ih hmul]
    · rw [ih hrest]
    · rw [ih hrest, ih hmul]
    · rw [ih hrest]

theorem rosserDivisorSum_mult_eq_expectedGap (g : ℕ → ℝ) (primes : List (ℕ × ℕ))
    (hsorted : SortedCosts primes)
    (hprimes : ∀ q ∈ primes, q.1.Prime) (hnodup : (primes.map Prod.fst).Nodup)
    (hg : ∀ q ∈ primes, 0 ≤ g q.1 ∧ g q.1 < 1) :
    ∀ (h : ℕ → ℝ) (base : ℕ),
      (∀ q ∈ primes, Nat.Coprime q.1 base) →
      (∀ q ∈ primes, ∀ d : ℕ, Nat.Coprime q.1 d → h (q.1 * d) = g q.1 * h d) →
      (∀ cap : ℕ,
        rosserDivisorSum (fun d => h (base * d)) false cap primes =
          h base * (primes.map (fun q => 1 - g q.1)).prod *
            (1 + (rosserExpectedGap g primes).1 cap)) ∧
      (∀ cap : ℕ, maxPrimeCost primes ≤ cap →
        rosserDivisorSum (fun d => h (base * d)) true cap primes =
          h base * (primes.map (fun q => 1 - g q.1)).prod *
            (1 - (rosserExpectedGap g primes).2 cap)) := by
  induction hsorted with
  | nil =>
    intro h base _ _
    simp [rosserDivisorSum, rosserExpectedGap]
  | @cons p cost rest hle hrest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hmax_rest : maxPrimeCost rest ≤ cost := maxPrimeCost_le_of_sorted hle
    have hp_prime : p.Prime := hprimes (p, cost) (by simp)
    have hgp : 0 ≤ g p ∧ g p < 1 := hg (p, cost) (by simp)
    have h1gp_ne : (1 - g p) ≠ 0 := by linarith [hgp.2]
    have hrest_primes : ∀ q ∈ rest, q.1.Prime := fun q hq => hprimes q (List.mem_cons_of_mem _ hq)
    have hrest_g : ∀ q ∈ rest, 0 ≤ g q.1 ∧ g q.1 < 1 := fun q hq => hg q (List.mem_cons_of_mem _ hq)
    have ih_rest := ih hrest_primes hnodup.2 hrest_g
    intro h base hcop hmult
    have hcop_p : Nat.Coprime p base := hcop (p, cost) (by simp)
    have hcop_rest : ∀ q ∈ rest, Nat.Coprime q.1 base := fun q hq => hcop q (List.mem_cons_of_mem _ hq)
    have hmult_rest : ∀ q ∈ rest, ∀ d : ℕ, Nat.Coprime q.1 d → h (q.1 * d) = g q.1 * h d :=
      fun q hq => hmult q (List.mem_cons_of_mem _ hq)
    have hbase_rest := ih_rest h base hcop_rest hmult_rest
    have hp_cop_prod : Nat.Coprime p (rest.map Prod.fst).prod :=
      coprime_prime_list_prod hp_prime
        (fun q hq => by
          rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
          exact hrest_primes r hr)
        hnodup.1
    have hscale : ∀ side' cap',
        rosserDivisorSum (fun d => h (base * (p * d))) side' cap' rest =
          g p * rosserDivisorSum (fun d => h (base * d)) side' cap' rest := by
      intro side' cap'
      rw [← rosserDivisorSum_const_mul]
      refine rosserDivisorSum_congr rest (fun d hd => ?_) side' cap'
      have hcop_pd : Nat.Coprime p d := Nat.Coprime.coprime_dvd_right hd hp_cop_prod
      have hcop_pbd : Nat.Coprime p (base * d) := hcop_p.mul_right hcop_pd
      rw [show base * (p * d) = p * (base * d) by ring]
      exact hmult (p, cost) (by simp) (base * d) hcop_pbd
    set V_rest := (rest.map (fun q => 1 - g q.1)).prod
    set tp := (rosserExpectedGap g rest).1
    set tm := (rosserExpectedGap g rest).2
    constructor
    · intro cap
      simp only [rosserDivisorSum, rosserExpectedGap, List.map_cons, List.prod_cons]
      rw [hbase_rest.1 cap]
      split_ifs with hacc
      · have hrem : maxPrimeCost rest ≤ cap - cost := by lia
        rw [hscale true (cap - cost), hbase_rest.2 (cap - cost) hrem]
        field_simp [h1gp_ne]
        ring
      · rw [sub_zero]
        field_simp [h1gp_ne]
        ring
    · intro cap hcap
      have hcost_le : cost ≤ cap := hcap
      simp only [rosserDivisorSum, rosserExpectedGap, hcost_le, ↓reduceIte,
        List.map_cons, List.prod_cons]
      rw [hbase_rest.2 cap (hmax_rest.trans hcost_le),
        hscale false (cap - cost), hbase_rest.1 (cap - cost)]
      field_simp [h1gp_ne]
      ring

inductive RosserDivisor : Bool → ℕ → List (ℕ × ℕ) → ℕ → Prop where
  | nil (side : Bool) (cap : ℕ) : RosserDivisor side cap [] 1
  | skip {side : Bool} {cap p cost : ℕ} {rest : List (ℕ × ℕ)} {d : ℕ}
      (hd : RosserDivisor side cap rest d) :
      RosserDivisor side cap ((p, cost) :: rest) d
  | takeFalse {cap p cost : ℕ} {rest : List (ℕ × ℕ)} {d : ℕ}
      (hcond : cost ≤ cap ∧ 3 * cost < cap)
      (hd : RosserDivisor true (cap - cost) rest d) :
      RosserDivisor false cap ((p, cost) :: rest) (p * d)
  | takeTrue {cap p cost : ℕ} {rest : List (ℕ × ℕ)} {d : ℕ}
      (hcond : cost ≤ cap)
      (hd : RosserDivisor false (cap - cost) rest d) :
      RosserDivisor true cap ((p, cost) :: rest) (p * d)

theorem RosserDivisor.dvd_prod {side : Bool} {cap : ℕ} {primes : List (ℕ × ℕ)} {d : ℕ}
    (hd : RosserDivisor side cap primes d) : d ∣ (primes.map Prod.fst).prod := by
  induction hd with
  | nil => exact dvd_refl 1
  | skip _ ih => exact dvd_trans ih (dvd_mul_left _ _)
  | takeFalse _ _ ih => simpa [List.map_cons, List.prod_cons] using mul_dvd_mul_left _ ih
  | takeTrue _ _ ih => simpa [List.map_cons, List.prod_cons] using mul_dvd_mul_left _ ih

theorem RosserDivisor.odd {side : Bool} {cap : ℕ} {primes : List (ℕ × ℕ)} {d : ℕ}
    (hd : RosserDivisor side cap primes d) (hp : ∀ q ∈ primes, Odd q.1) : Odd d := by
  induction hd with
  | nil => exact odd_one
  | skip _ ih => exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
  | @takeFalse _ p cost _ _ _ _ ih =>
    exact (hp (p, cost) (by simp)).mul (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
  | @takeTrue _ p cost _ _ _ _ ih =>
    exact (hp (p, cost) (by simp)).mul (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

theorem RosserDivisor.pos {side : Bool} {cap : ℕ} {primes : List (ℕ × ℕ)} {d : ℕ}
    (hd : RosserDivisor side cap primes d) (hp : ∀ q ∈ primes, 0 < q.1) : 0 < d := by
  induction hd with
  | nil => exact Nat.one_pos
  | skip _ ih => exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
  | @takeFalse _ p cost _ _ _ _ ih =>
    exact Nat.mul_pos (hp (p, cost) (by simp)) (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
  | @takeTrue _ p cost _ _ _ _ ih =>
    exact Nat.mul_pos (hp (p, cost) (by simp)) (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

theorem RosserDivisor.coprime {side : Bool} {cap m : ℕ} {primes : List (ℕ × ℕ)} {d : ℕ}
    (hd : RosserDivisor side cap primes d) (hp : ∀ q ∈ primes, Nat.Coprime q.1 m) : Nat.Coprime d m := by
  induction hd with
  | nil => exact Nat.coprime_one_left m
  | skip _ ih => exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
  | @takeFalse _ p cost _ _ _ _ ih =>
    exact (hp (p, cost) (by simp)).mul_left (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
  | @takeTrue _ p cost _ _ _ _ ih =>
    exact (hp (p, cost) (by simp)).mul_left (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

theorem RosserDivisor.le_exp {side : Bool} {cap stepInv : ℕ} {primes : List (ℕ × ℕ)} {d : ℕ}
    (hsi : 0 < stepInv)
    (hd : RosserDivisor side cap primes d)
    (hcost : ∀ q ∈ primes, (q.1 : ℝ) ≤ Real.exp ((q.2 : ℝ) / (stepInv : ℝ))) :
    (d : ℝ) ≤ Real.exp ((cap : ℝ) / (stepInv : ℝ)) := by
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  induction hd with
  | nil =>
    simp only [Nat.cast_one]
    exact Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) hsiR.le)
  | skip _ ih => exact ih (fun q hq => hcost q (List.mem_cons_of_mem _ hq))
  | @takeFalse cap p cost rest d hcond _ ih =>
    have hp := hcost (p, cost) (by simp)
    have hr := ih (fun q hq => hcost q (List.mem_cons_of_mem _ hq))
    have hsum : ((cost : ℝ) / (stepInv : ℝ)) + (((cap - cost : ℕ) : ℝ) / (stepInv : ℝ)) =
        (cap : ℝ) / (stepInv : ℝ) := by
      rw [Nat.cast_sub hcond.1]; ring
    calc
      ((p * d : ℕ) : ℝ) = (p : ℝ) * (d : ℝ) := by push_cast; ring
      _ ≤ Real.exp ((cost : ℝ) / (stepInv : ℝ)) * Real.exp (((cap - cost : ℕ) : ℝ) / (stepInv : ℝ)) :=
            mul_le_mul hp hr (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((cap : ℝ) / (stepInv : ℝ)) := by rw [← Real.exp_add, hsum]
  | @takeTrue cap p cost rest d hcond _ ih =>
    have hp := hcost (p, cost) (by simp)
    have hr := ih (fun q hq => hcost q (List.mem_cons_of_mem _ hq))
    have hsum : ((cost : ℝ) / (stepInv : ℝ)) + (((cap - cost : ℕ) : ℝ) / (stepInv : ℝ)) =
        (cap : ℝ) / (stepInv : ℝ) := by
      rw [Nat.cast_sub hcond]; ring
    calc
      ((p * d : ℕ) : ℝ) = (p : ℝ) * (d : ℝ) := by push_cast; ring
      _ ≤ Real.exp ((cost : ℝ) / (stepInv : ℝ)) * Real.exp (((cap - cost : ℕ) : ℝ) / (stepInv : ℝ)) :=
            mul_le_mul hp hr (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((cap : ℝ) / (stepInv : ℝ)) := by rw [← Real.exp_add, hsum]

theorem abs_rosserDivisorSum_le_supportCount (f : ℕ → ℝ) (primes : List (ℕ × ℕ)) {B : ℝ} (_hB : 0 ≤ B) :
    ∀ (side : Bool) (cap : ℕ),
      (∀ d : ℕ, RosserDivisor side cap primes d → |f d| ≤ B) →
      |rosserDivisorSum f side cap primes| ≤ (rosserSupportCount side cap primes : ℝ) * B := by
  induction primes generalizing f with
  | nil =>
    intro side cap hf
    simp only [rosserDivisorSum, rosserSupportCount, Nat.cast_one, one_mul]
    exact hf 1 (RosserDivisor.nil side cap)
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    intro side cap hf
    have hrest : ∀ d : ℕ, RosserDivisor side cap rest d → |f d| ≤ B := fun d hd =>
      hf d (RosserDivisor.skip hd)
    cases side <;> simp only [rosserDivisorSum, rosserSupportCount] <;> split_ifs with hcond
    · have hmul : ∀ d : ℕ, RosserDivisor true (cap - cost) rest d → |f (p * d)| ≤ B := fun d hd =>
        hf (p * d) (RosserDivisor.takeFalse hcond hd)
      calc
        |rosserDivisorSum f false cap rest -
            rosserDivisorSum (fun d => f (p * d)) true (cap - cost) rest|
            ≤ |rosserDivisorSum f false cap rest| +
              |rosserDivisorSum (fun d => f (p * d)) true (cap - cost) rest| := abs_sub _ _
        _ ≤ (rosserSupportCount false cap rest : ℝ) * B +
            (rosserSupportCount true (cap - cost) rest : ℝ) * B := add_le_add (ih f false cap hrest) (ih (fun d => f (p * d)) true (cap - cost) hmul)
        _ = ((rosserSupportCount false cap rest + rosserSupportCount true (cap - cost) rest : ℕ) : ℝ) * B := by
              push_cast; ring
    · simp only [sub_zero, add_zero]
      exact ih f false cap hrest
    · have hmul : ∀ d : ℕ, RosserDivisor false (cap - cost) rest d → |f (p * d)| ≤ B := fun d hd =>
        hf (p * d) (RosserDivisor.takeTrue hcond hd)
      calc
        |rosserDivisorSum f true cap rest -
            rosserDivisorSum (fun d => f (p * d)) false (cap - cost) rest|
            ≤ |rosserDivisorSum f true cap rest| +
              |rosserDivisorSum (fun d => f (p * d)) false (cap - cost) rest| := abs_sub _ _
        _ ≤ (rosserSupportCount true cap rest : ℝ) * B +
            (rosserSupportCount false (cap - cost) rest : ℝ) * B := add_le_add (ih f true cap hrest) (ih (fun d => f (p * d)) false (cap - cost) hmul)
        _ = ((rosserSupportCount true cap rest + rosserSupportCount false (cap - cost) rest : ℕ) : ℝ) * B := by
              push_cast; ring
    · simp only [sub_zero, add_zero]
      exact ih f true cap hrest

theorem rosserExpectedGap_deletion_eq_filter (g : ℕ → ℝ) (P : ℕ → Bool) (primes : List (ℕ × ℕ)) :
    rosserExpectedGap (fun p => if P p then g p else 0) primes =
      rosserExpectedGap g (primes.filter (fun q => P q.1)) := by
  induction primes with
  | nil => simp [rosserExpectedGap]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    cases hPp : P p
    · simp only [List.filter_cons, hPp, Bool.false_eq_true, ↓reduceIte, rosserExpectedGap, ih]
      ext k <;> simp
    · simp only [List.filter_cons, hPp, ↓reduceIte, rosserExpectedGap, ih]

theorem rosserSupportCount_filter_le (P : ℕ × ℕ → Bool) (primes : List (ℕ × ℕ)) :
    ∀ (side : Bool) (cap : ℕ),
      rosserSupportCount side cap (primes.filter P) ≤ rosserSupportCount side cap primes := by
  induction primes with
  | nil => intro side cap; simp [rosserSupportCount]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    intro side cap
    cases hP : P (p, cost)
    · simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte]
      cases side <;> simp only [rosserSupportCount] <;> exact (ih _ cap).trans (Nat.le_add_right _ _)
    · simp only [List.filter_cons, hP, ↓reduceIte]
      cases side <;> simp only [rosserSupportCount] <;> split_ifs
      · exact Nat.add_le_add (ih false cap) (ih true (cap - cost))
      · exact Nat.add_le_add (ih false cap) le_rfl
      · exact Nat.add_le_add (ih true cap) (ih false (cap - cost))
      · exact Nat.add_le_add (ih true cap) le_rfl

theorem sortedCosts_filter {P : ℕ × ℕ → Bool} {primes : List (ℕ × ℕ)} (hs : SortedCosts primes) :
    SortedCosts (primes.filter P) ∧ maxPrimeCost (primes.filter P) ≤ maxPrimeCost primes := by
  induction hs with
  | nil => exact ⟨SortedCosts.nil, le_rfl⟩
  | @cons p cost rest hle _ ih =>
    have hmax_rest : maxPrimeCost rest ≤ cost := maxPrimeCost_le_of_sorted hle
    cases hP : P (p, cost)
    · simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ih.1, ih.2.trans hmax_rest⟩
    · simp only [List.filter_cons, hP, ↓reduceIte]
      refine ⟨SortedCosts.cons (fun q hq => hle q (List.mem_of_mem_filter hq)) ih.1, le_rfl⟩

def progressionSum (mode : WeightMode) (N d : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range N).filter (fun n => d ∣ N - n), vonMangoldtWeight mode N n

def progressionRem (mode : WeightMode) (N d : ℕ) : ℝ :=
  progressionSum mode N d - modeVolumeX mode (N : ℝ) / (Nat.totient d : ℝ)

def progressionSumCoprime (mode : WeightMode) (N K d : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K ∧ d ∣ N - n), vonMangoldtWeight mode N n

def progressionRemCoprime (mode : WeightMode) (N K d : ℕ) : ℝ :=
  progressionSumCoprime mode N K d - modeVolumeX mode (N : ℝ) / (Nat.totient d : ℝ)

def treeCoprimeMod (ps : ℕ → ℕ) (m N : ℕ) : ℕ :=
  ∏ i ∈ Finset.range m, if ¬ ps i ∣ N then ps i else 1

theorem treeCoprimeMod_ne_zero (ps : ℕ → ℕ) (m N : ℕ)
    (hp : ∀ i < m, (ps i).Prime ∧ 3 ≤ ps i) : treeCoprimeMod ps m N ≠ 0 := by
  unfold treeCoprimeMod
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  by_cases hnd : ¬ ps i ∣ N
  · simp [hnd, (hp i (Finset.mem_range.mp hi)).1.ne_zero]
  · simp [hnd]

theorem treeCoprimeMod_primeFactors_card_le (ps : ℕ → ℕ) (m N : ℕ)
    (hp : ∀ i < m, (ps i).Prime ∧ 3 ≤ ps i) :
    (treeCoprimeMod ps m N).primeFactors.card ≤ m := by
  have hsub : (treeCoprimeMod ps m N).primeFactors ⊆ (Finset.range m).image ps := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    rcases hq with ⟨hqP, hqDvd, _⟩
    unfold treeCoprimeMod at hqDvd
    have hex : ∃ i ∈ Finset.range m, q ∣ (if ¬ ps i ∣ N then ps i else 1) := by
      have hind : ∀ s : Finset ℕ, q ∣ ∏ i ∈ s, (if ¬ ps i ∣ N then ps i else 1) →
          ∃ i ∈ s, q ∣ (if ¬ ps i ∣ N then ps i else 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro h; simp at h; exact absurd h hqP.ne_one
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          intro h
          rcases hqP.dvd_mul.mp h with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a s, h1⟩
          · rcases ih h2 with ⟨i, hi, hqi⟩
            exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩
      exact hind (Finset.range m) hqDvd
    rcases hex with ⟨i, hi, hqi⟩
    by_cases hnd : ¬ ps i ∣ N
    · simp only [hnd] at hqi
      have hpi := (hp i (Finset.mem_range.mp hi)).1
      have heq : q = ps i := (Nat.prime_dvd_prime_iff_eq hqP hpi).mp hqi
      exact Finset.mem_image.mpr ⟨i, hi, heq.symm⟩
    · simp only [hnd] at hqi
      exact absurd (Nat.dvd_one.mp hqi) hqP.ne_one
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem sum_vonMangoldtWeight_not_coprime_le (mode : WeightMode) {N K : ℕ}
    (hN : 1 ≤ N) (hK : K ≠ 0) :
    (∑ n ∈ (Finset.range N).filter (fun n => ¬ Nat.Coprime n K), vonMangoldtWeight mode N n) ≤
      modeWeightMax mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ) := by
  classical
  have hwm_nn : 0 ≤ modeWeightMax mode := (modeWeightMax_pos mode).le
  have hN_pos : 0 < N := by lia
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hpoint : ∀ n ∈ (Finset.range N).filter (fun n => ¬ Nat.Coprime n K),
      vonMangoldtWeight mode N n ≤
        ∑ p ∈ K.primeFactors,
          if ∃ a : ℕ, 1 ≤ a ∧ n = p ^ a then modeWeightMax mode * Real.log (p : ℝ) else 0 := by
    intro n hn
    have hn_lt : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hnc : ¬ Nat.Coprime n K := (Finset.mem_filter.mp hn).2
    have hrhs_nn : ∀ p ∈ K.primeFactors,
        0 ≤ (if ∃ a : ℕ, 1 ≤ a ∧ n = p ^ a then modeWeightMax mode * Real.log (p : ℝ) else 0) := by
      intro p hp
      split_ifs
      · exact mul_nonneg hwm_nn (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
      · exact le_rfl
    by_cases hpp : IsPrimePow n
    · rw [isPrimePow_nat_iff] at hpp
      rcases hpp with ⟨p, a, hp, ha, hpa⟩
      have hpK : p ∣ K := by
        by_contra hnd
        have hcop : Nat.Coprime p K := hp.coprime_iff_not_dvd.mpr hnd
        exact hnc (hpa ▸ hcop.pow_left a)
      have hp_mem : p ∈ K.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpK, hK⟩
      have hΛ : ArithmeticFunction.vonMangoldt n = Real.log (p : ℝ) := by
        rw [← hpa, ArithmeticFunction.vonMangoldt_apply_pow ha.ne',
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hw : modeWeight mode ((n : ℝ) / (N : ℝ)) ≤ modeWeightMax mode :=
        modeWeight_le_max mode (div_nonneg (Nat.cast_nonneg n) hNR_pos.le)
          ((div_le_one hNR_pos).mpr (by exact_mod_cast hn_lt.le))
      have hterm : vonMangoldtWeight mode N n ≤ modeWeightMax mode * Real.log (p : ℝ) := by
        unfold vonMangoldtWeight
        rw [hΛ]
        have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
        calc Real.log (p : ℝ) * modeWeight mode ((n : ℝ) / (N : ℝ))
            ≤ Real.log (p : ℝ) * modeWeightMax mode := mul_le_mul_of_nonneg_left hw hlp_nn
          _ = modeWeightMax mode * Real.log (p : ℝ) := mul_comm _ _
      have hex : ∃ a : ℕ, 1 ≤ a ∧ n = p ^ a := ⟨a, ha, hpa.symm⟩
      calc vonMangoldtWeight mode N n
          ≤ if ∃ a : ℕ, 1 ≤ a ∧ n = p ^ a then modeWeightMax mode * Real.log (p : ℝ) else 0 := by
            simp [hex, hterm]
        _ ≤ ∑ q ∈ K.primeFactors,
              if ∃ a : ℕ, 1 ≤ a ∧ n = q ^ a then modeWeightMax mode * Real.log (q : ℝ) else 0 :=
            Finset.single_le_sum hrhs_nn hp_mem
    · have h0 : vonMangoldtWeight mode N n = 0 := by
        unfold vonMangoldtWeight
        rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, zero_mul]
      rw [h0]
      exact Finset.sum_nonneg hrhs_nn
  have h1 := Finset.sum_le_sum hpoint
  rw [Finset.sum_comm] at h1
  have hper_p : ∀ p ∈ K.primeFactors,
      (∑ n ∈ (Finset.range N).filter (fun n => ¬ Nat.Coprime n K),
        if ∃ a : ℕ, 1 ≤ a ∧ n = p ^ a then modeWeightMax mode * Real.log (p : ℝ) else 0) ≤
      modeWeightMax mode * Real.log (N : ℝ) := by
    intro p hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_lt.le)
    rw [← Finset.sum_filter]
    set S := ((Finset.range N).filter (fun n => ¬ Nat.Coprime n K)).filter
      (fun n => ∃ a : ℕ, 1 ≤ a ∧ n = p ^ a)
    have hsub : S ⊆ (Finset.Icc 1 (Nat.log p N)).image (fun a => p ^ a) := by
      intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_range] at hn
      rcases hn.2 with ⟨a, ha1, rfl⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha1, Nat.le_log_of_pow_le hpP.one_lt hn.1.1.le⟩, rfl⟩
    have hcard : S.card ≤ Nat.log p N := by
      calc S.card ≤ ((Finset.Icc 1 (Nat.log p N)).image (fun a => p ^ a)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (Nat.log p N)).card := Finset.card_image_le
        _ = Nat.log p N := by simp
    have hlog_mul : (Nat.log p N : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
      have hpow_le : (p ^ Nat.log p N : ℕ) ≤ N := Nat.pow_log_le_self p hN_pos.ne'
      have hpow_leR : ((p ^ Nat.log p N : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hpow_le
      have hpow_pos : (0 : ℝ) < ((p ^ Nat.log p N : ℕ) : ℝ) := by
        exact_mod_cast pow_pos hpP.pos (Nat.log p N)
      have hrl := Real.log_le_log hpow_pos hpow_leR
      rw [Nat.cast_pow, Real.log_pow] at hrl
      exact hrl
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (S.card : ℝ) * (modeWeightMax mode * Real.log (p : ℝ))
        = modeWeightMax mode * ((S.card : ℝ) * Real.log (p : ℝ)) := by ring
      _ ≤ modeWeightMax mode * ((Nat.log p N : ℝ) * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlp_nn) hwm_nn
      _ ≤ modeWeightMax mode * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_mul hwm_nn
  calc
    (∑ n ∈ (Finset.range N).filter (fun n => ¬ Nat.Coprime n K), vonMangoldtWeight mode N n)
        ≤ ∑ p ∈ K.primeFactors,
            ∑ n ∈ (Finset.range N).filter (fun n => ¬ Nat.Coprime n K),
              if ∃ a : ℕ, 1 ≤ a ∧ n = p ^ a then modeWeightMax mode * Real.log (p : ℝ) else 0 := h1
    _ ≤ ∑ _p ∈ K.primeFactors, (modeWeightMax mode * Real.log (N : ℝ)) := Finset.sum_le_sum hper_p
    _ = modeWeightMax mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma del_term_div_XV_le (mode : WeightMode) {N : ℕ} {a b v VNz cK mCap cardR : ℝ}
    (hN : 0 < N) (hv : 0 < v) (hVN : 0 < VNz) (hv_le : v ≤ VNz)
    (hlo : a ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ b)
    (hcK_nn : 0 ≤ cK) (hcK_le : cK ≤ mCap) (hcard_nn : 0 ≤ cardR) :
    (cardR * (modeWeightMax mode * Real.log (N : ℝ) * cK)) /
      (modeVolumeX mode (N : ℝ) * VNz) ≤
    ((modeWeightMax mode * modeNormConst mode * b / v) * Real.exp (-a)) * (mCap * cardR) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hwm : 0 < modeWeightMax mode := modeWeightMax_pos mode
  have hnc : 0 < modeNormConst mode := modeNormConst_pos mode
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hb_nn : 0 ≤ b := hlog_nn.trans hhi
  have hmCap_nn : 0 ≤ mCap := hcK_nn.trans hcK_le
  have hN_inv : (1 : ℝ) / (N : ℝ) ≤ Real.exp (-a) := by
    rw [one_div, Real.exp_neg, inv_le_inv₀ hNR (Real.exp_pos _), ← Real.exp_log hNR]
    exact Real.exp_le_exp.mpr hlo
  have hV_inv : (1 : ℝ) / VNz ≤ 1 / v := one_div_le_one_div_of_le hv hv_le
  have h1 : modeWeightMax mode * Real.log (N : ℝ) * cK ≤ modeWeightMax mode * b * mCap :=
    mul_le_mul (mul_le_mul_of_nonneg_left hhi hwm.le) hcK_le hcK_nn (mul_nonneg hwm.le hb_nn)
  have hrew :
      (cardR * (modeWeightMax mode * Real.log (N : ℝ) * cK)) / (modeVolumeX mode (N : ℝ) * VNz) =
      ((modeWeightMax mode * Real.log (N : ℝ) * cK) * modeNormConst mode * (1 / VNz) * (1 / (N : ℝ))) * cardR := by
    unfold modeVolumeX; field_simp [hNR.ne', hnc.ne', hVN.ne']
  rw [hrew]
  have hstep1 :
      (modeWeightMax mode * Real.log (N : ℝ) * cK) * modeNormConst mode * (1 / VNz) ≤
      (modeWeightMax mode * b * mCap) * modeNormConst mode * (1 / v) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h1 hnc.le) hV_inv
      (div_nonneg zero_le_one hVN.le)
      (mul_nonneg (mul_nonneg (mul_nonneg hwm.le hb_nn) hmCap_nn) hnc.le)
  have hstep2 :
      ((modeWeightMax mode * Real.log (N : ℝ) * cK) * modeNormConst mode * (1 / VNz)) * (1 / (N : ℝ)) ≤
      ((modeWeightMax mode * b * mCap) * modeNormConst mode * (1 / v)) * Real.exp (-a) :=
    mul_le_mul hstep1 hN_inv (div_nonneg zero_le_one hNR.le)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hwm.le hb_nn) hmCap_nn) hnc.le)
        (div_nonneg zero_le_one hv.le))
  calc
    ((modeWeightMax mode * Real.log (N : ℝ) * cK) * modeNormConst mode * (1 / VNz) * (1 / (N : ℝ))) * cardR
        ≤ (((modeWeightMax mode * b * mCap) * modeNormConst mode * (1 / v)) * Real.exp (-a)) * cardR :=
          mul_le_mul_of_nonneg_right hstep2 hcard_nn
    _ = ((modeWeightMax mode * modeNormConst mode * b / v) * Real.exp (-a)) * (mCap * cardR) := by ring

end

end BuchstabSwitchingK2.FiniteSlabs
