import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineApEnvelope.BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAudit.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertCheck
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.PrimeGridSoundness

/-!
# Soundness of Pure-Init Arithmetic and Exponential Checkers (`OrdinaryCertArith.lean`, part 1)

Real soundness proofs for Sections 1–2 of `OrdinaryCertCheck.lean`:
1. `pow10Int_eq`, unconditional `SciHi18` outward arithmetic (`normPos_mem`, `ofNat_mem`,
   `ofS18_mem`, `mul_mem`, `mulNat_mem`, `divNatCeil_mem`, `add_mem`, `leSciHi_sound`),
   and `leS18SciHi_sound`.
2. Certified lower bound `expPosLo20_sound`, yielding `checkRatExpNegLeSci_sound`,
   `checkRatExpNegLeScale_sound`, `checkRatInvExpSubOneLeScale_sound`,
   `checkBetaZeroBound_sound`, `checkQPrimBase_sound`, `checkBetaZeroTabRange_sound`,
   and `checkGridQuadBinsRange_sound`.
3. `oddPrimes52` primality/strict-order/completeness (`≤ 241`) and `log_oddPrimes52_le`
   directly from `checkLogOddPrimes52_ok`.

Source: `BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertArith` in Visio-Vanitas/buchstab-switching
at 9cd39507d69a9b9029674950f834f6fdfc7be926, lines 28–1322. The stopping-tree metadata
soundness (upstream lines 1324–2860) is split into a separate package.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

/-! ## Section 1: `pow10Int`, Unconditional `SciHi18`, and `expPosLo20` Soundness -/

theorem S18_eq_pow : OrdS18 = (10 : ℤ) ^ 18 := by decide
theorem S18_pos : (0 : ℤ) < OrdS18 := by decide
theorem S18_real_pos : (0 : ℝ) < (OrdS18 : ℝ) := by exact_mod_cast S18_pos
theorem S18_real_eq_pow : (OrdS18 : ℝ) = (10 : ℝ) ^ (18 : ℕ) := by norm_num [OrdS18]
theorem S18_TO_10_eq : S18_TO_10 = (10 : ℤ) ^ 8 := by decide
theorem S18_TO_10_pos : (0 : ℤ) < S18_TO_10 := by decide
theorem S18_eq_SCALE_mul : OrdS18 = SCALE * S18_TO_10 := by decide
theorem S28_eq_pow : S28 = (10 : ℤ) ^ 28 := by decide
theorem S28_pos : (0 : ℤ) < S28 := by decide
theorem S28_real_pos : (0 : ℝ) < (S28 : ℝ) := by exact_mod_cast S28_pos
theorem S28_eq_SCALE_mul_S18 : S28 = SCALE * OrdS18 := by decide
theorem EXP_PREC_eq_pow : EXP_PREC = (10 : ℤ) ^ 22 := by decide
theorem EXP_PREC_pos : (0 : ℤ) < EXP_PREC := by decide
theorem POW10_21_eq : SciHi18.POW10_21 = (10 : ℤ) ^ 21 := by decide
theorem POW10_40_eq : SciHi18.POW10_40 = (10 : ℤ) ^ 40 := by decide
theorem POW10_60_eq : SciHi18.POW10_60 = (10 : ℤ) ^ 60 := by decide

private theorem pow10Int_go_eq : ∀ (fuel : ℕ) (base acc : ℤ) (e : ℕ),
    e < 2 ^ fuel → pow10Int.go fuel base acc e = acc * base ^ e
  | 0, base, acc, e, he => by
    have : e = 0 := by simp at he; lia
    subst this; simp [pow10Int.go]
  | f + 1, base, acc, e, he => by
    unfold pow10Int.go
    by_cases h0 : e = 0
    · subst h0; simp
    · have h0b : (e == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ f := by
        have h2 : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        lia
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        rw [pow10Int_go_eq f (base * base) (acc * base) (e / 2) hhalf]
        have heq : e = 2 * (e / 2) + 1 := by lia
        conv_rhs => rw [heq]
        rw [pow_add, pow_one, pow_mul, mul_pow]
        ring
      · have hne : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [pow10Int_go_eq f (base * base) acc (e / 2) hhalf]
        have heq : e = 2 * (e / 2) := by lia
        conv_rhs => rw [heq]
        rw [pow_mul, sq]

theorem pow10Int_eq (n : ℕ) : pow10Int n = (10 : ℤ) ^ n := by
  unfold pow10Int
  have hlt : n < 2 ^ (n + 1) := by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
    lia
  rw [pow10Int_go_eq (n + 1) 10 1 n hlt, one_mul]

theorem pow10Int_real (n : ℕ) : (pow10Int n : ℝ) = (10 : ℝ) ^ n := by
  rw [pow10Int_eq]; push_cast; rfl

theorem pow10Int_pos (n : ℕ) : (0 : ℤ) < pow10Int n := by
  rw [pow10Int_eq]; positivity

namespace SciHi18

/-- Exact real value `mant * 10 ^ exp10` of a `SciHi18` upper bound. -/
noncomputable def val (a : SciHi18) : ℝ :=
  (a.mant : ℝ) * (10 : ℝ) ^ a.exp10

/-- `MemUpper x a` means `0 ≤ a.mant` and `x ≤ a.val`. -/
def MemUpper (x : ℝ) (a : SciHi18) : Prop :=
  0 ≤ a.mant ∧ x ≤ a.val

theorem val_nonneg {a : SciHi18} (hm : 0 ≤ a.mant) : 0 ≤ a.val := by
  have hmant : (0 : ℝ) ≤ (a.mant : ℝ) := by exact_mod_cast hm
  have hten : 0 ≤ (10 : ℝ) ^ a.exp10 := zpow_nonneg (by norm_num) _
  exact mul_nonneg hmant hten

theorem zero_val : SciHi18.zero.val = 0 := by
  simp [SciHi18.zero, SciHi18.val]

theorem one_val : SciHi18.one.val = 1 := by
  simp only [SciHi18.one, SciHi18.val, S18_real_eq_pow]
  have h10 : (10 : ℝ) ≠ 0 := by norm_num
  rw [show (-18 : ℤ) = -((18 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  exact mul_inv_cancel₀ (pow_ne_zero 18 h10)

theorem one_mem : MemUpper 1 SciHi18.one :=
  ⟨S18_pos.le, by rw [one_val]⟩

theorem zero_mem {x : ℝ} (hx : x ≤ 0) : MemUpper x SciHi18.zero :=
  ⟨le_rfl, by rw [zero_val]; exact hx⟩

private theorem upLoop_val (fuel : ℕ) (m e : ℤ) (hm : 0 ≤ m) :
    0 ≤ (upLoop fuel m e).mant ∧ (upLoop fuel m e).val = (m : ℝ) * (10 : ℝ) ^ e := by
  induction fuel generalizing m e with
  | zero => exact ⟨hm, rfl⟩
  | succ f ih =>
    unfold upLoop
    by_cases hlt : m < OrdS18
    · have hltb : bltInt m OrdS18 = true := by rw [bltInt_eq]; exact decide_eq_true hlt
      simp only [hltb, ↓reduceIte]
      have ⟨hm', hv'⟩ := ih (m * 10) (e - 1) (by lia)
      refine ⟨hm', ?_⟩
      rw [hv']
      have h10 : (10 : ℝ) ≠ 0 := by norm_num
      push_cast; rw [zpow_sub_one₀ h10]; field_simp [h10]
    · have hltb : bltInt m OrdS18 = false := by rw [bltInt_eq]; exact decide_eq_false hlt
      simp only [hltb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm, rfl⟩

private theorem downLoop_mem (fuel : ℕ) (m e : ℤ) (hm : 0 ≤ m) :
    0 ≤ (downLoop fuel m e).mant ∧ (m : ℝ) * (10 : ℝ) ^ e ≤ (downLoop fuel m e).val := by
  induction fuel generalizing m e with
  | zero => exact ⟨hm, le_rfl⟩
  | succ f ih =>
    unfold downLoop
    by_cases hle : SCI18_HI ≤ m
    · have hleb : bleInt SCI18_HI m = true := by rw [bleInt_eq]; exact decide_eq_true hle
      simp only [hleb, ↓reduceIte]
      have hcm_nn : 0 ≤ ceilDiv m 10 := by
        have h1 := self_le_ceilDiv_mul m (by norm_num : (0 : ℤ) < 10)
        lia
      have ⟨hm', hv'⟩ := ih (ceilDiv m 10) (e + 1) hcm_nn
      refine ⟨hm', le_trans ?_ hv'⟩
      have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
      have hc : (m : ℝ) ≤ (ceilDiv m 10 : ℝ) * 10 := by
        exact_mod_cast self_le_ceilDiv_mul m (by norm_num : (0 : ℤ) < 10)
      rw [zpow_add_one₀ h10.ne']
      calc (m : ℝ) * (10 : ℝ) ^ e
          ≤ ((ceilDiv m 10 : ℝ) * 10) * (10 : ℝ) ^ e :=
            mul_le_mul_of_nonneg_right hc (zpow_nonneg h10.le e)
        _ = (ceilDiv m 10 : ℝ) * ((10 : ℝ) ^ e * 10) := by ring
    · have hleb : bleInt SCI18_HI m = false := by rw [bleInt_eq]; exact decide_eq_false hle
      simp only [hleb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm, le_rfl⟩

theorem normPos_mem {x : ℝ} (_hx0 : 0 ≤ x) (m e : ℤ) (hx : x ≤ (m : ℝ) * (10 : ℝ) ^ e) :
    MemUpper x (normPos m e) := by
  unfold normPos
  by_cases hm0 : m ≤ 0
  · have hm0b : bleInt m 0 = true := by rw [bleInt_eq]; exact decide_eq_true hm0
    simp only [hm0b, ↓reduceIte]
    have hmp : (m : ℝ) * (10 : ℝ) ^ e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm0) (zpow_nonneg (by norm_num) e)
    exact zero_mem (hx.trans hmp)
  · have hm0b : bleInt m 0 = false := by rw [bleInt_eq]; exact decide_eq_false hm0
    have hm_pos : 0 ≤ m := by lia
    simp only [hm0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : m < OrdS18
    · have hltb : bltInt m OrdS18 = true := by rw [bltInt_eq]; exact decide_eq_true hlt
      simp only [hltb, ↓reduceIte]
      obtain ⟨hm', hv'⟩ := upLoop_val 64 m e hm_pos
      exact ⟨hm', by rw [hv']; exact hx⟩
    · have hltb : bltInt m OrdS18 = false := by rw [bltInt_eq]; exact decide_eq_false hlt
      simp only [hltb, Bool.false_eq_true, ↓reduceIte]
      by_cases hge : SCI18_HI ≤ m
      · have hgeb : bleInt SCI18_HI m = true := by rw [bleInt_eq]; exact decide_eq_true hge
        simp only [hgeb, ↓reduceIte]
        obtain ⟨hm', hv'⟩ := downLoop_mem 400 m e hm_pos
        exact ⟨hm', hx.trans hv'⟩
      · have hgeb : bleInt SCI18_HI m = false := by rw [bleInt_eq]; exact decide_eq_false hge
        simp only [hgeb, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hm_pos, hx⟩

theorem ofNat_mem (n : ℕ) : MemUpper (n : ℝ) (ofNat n) := by
  unfold ofNat; exact normPos_mem (Nat.cast_nonneg n) n 0 (by simp)

theorem ofS18_mem {x : ℝ} (hx0 : 0 ≤ x) {v : ℤ} (hx : x ≤ (v : ℝ) / (OrdS18 : ℝ)) :
    MemUpper x (ofS18 v) := by
  unfold ofS18
  refine normPos_mem hx0 v (-18) ?_
  rw [show (-18 : ℤ) = -((18 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    ← S18_real_eq_pow]
  exact hx

theorem mul_mem {x y : ℝ} {a b : SciHi18} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (ha : MemUpper x a) (hb : MemUpper y b) : MemUpper (x * y) (mul a b) := by
  unfold mul
  by_cases hzero : a.mant = 0 ∨ b.mant = 0
  · have hzb : (a.mant == 0 || b.mant == 0) = true := by
      rcases hzero with h | h <;> simp [h]
    simp only [hzb, ↓reduceIte]
    have hxy0 : x * y ≤ 0 := by
      rcases hzero with h | h
      · have hxEq : x = 0 := le_antisymm (by simpa [SciHi18.val, h] using ha.2) hx0
        simp [hxEq]
      · have hyEq : y = 0 := le_antisymm (by simpa [SciHi18.val, h] using hb.2) hy0
        simp [hyEq]
    exact zero_mem hxy0
  · push Not at hzero
    have hzb : (a.mant == 0 || b.mant == 0) = false := by
      simp [beq_false_of_ne hzero.1, beq_false_of_ne hzero.2]
    simp only [hzb, Bool.false_eq_true, ↓reduceIte]
    have h10 : (10 : ℝ) ≠ 0 := by norm_num
    have hxy_le : x * y ≤ ((a.mant * b.mant : ℤ) : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10) := by
      calc x * y ≤ a.val * b.val := mul_le_mul ha.2 hb.2 hy0 (val_nonneg ha.1)
        _ = ((a.mant * b.mant : ℤ) : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10) := by
            unfold val; push_cast; rw [zpow_add₀ h10]; ring
    by_cases hge : SCI18_HI ≤ a.mant * b.mant
    · have hgeb : bleInt SCI18_HI (a.mant * b.mant) = true := by rw [bleInt_eq]; exact decide_eq_true hge
      simp only [hgeb, ↓reduceIte]
      refine normPos_mem (mul_nonneg hx0 hy0) (ceilDiv (a.mant * b.mant) OrdS18) (a.exp10 + b.exp10 + 18) ?_
      have hcd : ((a.mant * b.mant : ℤ) : ℝ) ≤ (ceilDiv (a.mant * b.mant) OrdS18 : ℝ) * (OrdS18 : ℝ) := by
        exact_mod_cast self_le_ceilDiv_mul (a.mant * b.mant) S18_pos
      have hpow18 : (10 : ℝ) ^ (a.exp10 + b.exp10 + 18) = (OrdS18 : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10) := by
        rw [zpow_add₀ h10, show (18 : ℤ) = ((18 : ℕ) : ℤ) from rfl, zpow_natCast, ← S18_real_eq_pow]; ring
      rw [hpow18]
      calc x * y ≤ ((a.mant * b.mant : ℤ) : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10) := hxy_le
        _ ≤ ((ceilDiv (a.mant * b.mant) OrdS18 : ℝ) * (OrdS18 : ℝ)) * (10 : ℝ) ^ (a.exp10 + b.exp10) :=
            mul_le_mul_of_nonneg_right hcd (zpow_nonneg (by norm_num) _)
        _ = (ceilDiv (a.mant * b.mant) OrdS18 : ℝ) * ((OrdS18 : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10)) := by ring
    · have hgeb : bleInt SCI18_HI (a.mant * b.mant) = false := by rw [bleInt_eq]; exact decide_eq_false hge
      simp only [hgeb, Bool.false_eq_true, ↓reduceIte]
      exact normPos_mem (mul_nonneg hx0 hy0) (a.mant * b.mant) (a.exp10 + b.exp10) hxy_le

theorem mulNat_mem (c : ℕ) {x : ℝ} {a : SciHi18} (hx0 : 0 ≤ x) (ha : MemUpper x a) :
    MemUpper ((c : ℝ) * x) (mulNat c a) := by
  unfold mulNat
  by_cases hzero : c = 0 ∨ a.mant = 0
  · have hzb : (c == 0 || a.mant == 0) = true := by
      rcases hzero with h | h <;> simp [h]
    simp only [hzb, ↓reduceIte]
    have hle : (c : ℝ) * x ≤ 0 := by
      rcases hzero with h | h
      · simp [h]
      · have hxEq : x = 0 := le_antisymm (by simpa [SciHi18.val, h] using ha.2) hx0
        simp [hxEq]
    exact zero_mem hle
  · push Not at hzero
    have hzb : (c == 0 || a.mant == 0) = false := by
      simp [beq_false_of_ne hzero.1, beq_false_of_ne hzero.2]
    simp only [hzb, Bool.false_eq_true, ↓reduceIte]
    refine normPos_mem (mul_nonneg (Nat.cast_nonneg c) hx0) ((c : ℤ) * a.mant) a.exp10 ?_
    have hle := mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg (α := ℝ) c)
    unfold val at hle; push_cast; linarith

theorem divNatCeil_mem {x : ℝ} {a : SciHi18} {d : ℕ} (hx0 : 0 ≤ x) (hd : 0 < d)
    (ha : MemUpper x a) : MemUpper (x / (d : ℝ)) (divNatCeil a d) := by
  unfold divNatCeil
  by_cases ha0 : a.mant = 0
  · simp only [ha0, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    have hxEq : x = 0 := le_antisymm (by simpa [SciHi18.val, ha0] using ha.2) hx0
    exact zero_mem (by simp [hxEq])
  · have hzb : (a.mant == 0 || d == 0) = false := by
      simp [beq_false_of_ne ha0, beq_false_of_ne hd.ne']
    simp only [hzb, Bool.false_eq_true, ↓reduceIte]
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    refine normPos_mem (div_nonneg hx0 hdR.le) (ceilDiv a.mant d) a.exp10 ?_
    have hcd : (a.mant : ℝ) / (d : ℝ) ≤ (ceilDiv a.mant d : ℝ) := by
      rw [div_le_iff₀ hdR]; exact_mod_cast self_le_ceilDiv_mul a.mant (by exact_mod_cast hd : (0 : ℤ) < d)
    calc x / (d : ℝ) ≤ a.val / (d : ℝ) := div_le_div_of_nonneg_right ha.2 hdR.le
      _ = ((a.mant : ℝ) / (d : ℝ)) * (10 : ℝ) ^ a.exp10 := by unfold val; ring
      _ ≤ (ceilDiv a.mant d : ℝ) * (10 : ℝ) ^ a.exp10 :=
          mul_le_mul_of_nonneg_right hcd (zpow_nonneg (by norm_num) _)

private theorem addOrdered_mem {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    {am ae bm be : ℤ} (hbe : be ≤ ae)
    (hx : x ≤ (am : ℝ) * (10 : ℝ) ^ ae) (hy : y ≤ (bm : ℝ) * (10 : ℝ) ^ be) :
    MemUpper (x + y) (addOrdered am ae bm be) := by
  unfold addOrdered
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  have hpow_ae : (0 : ℝ) ≤ (10 : ℝ) ^ ae := zpow_nonneg h10.le ae
  by_cases hcond : 21 ≤ ae - be ∧ bm ≤ POW10_21
  · have hcb : (bleInt 21 (ae - be) && bleInt bm POW10_21) = true := by
      simp [bleInt_eq, hcond.1, hcond.2]
    simp only [hcb, ↓reduceIte]
    refine normPos_mem (add_nonneg hx0 hy0) (am + 1) ae ?_
    have hsub_le : (bm : ℝ) * (10 : ℝ) ^ be ≤ (1 : ℝ) * (10 : ℝ) ^ ae := by
      have h1 : (10 : ℝ) ^ be = (10 : ℝ) ^ ae * (10 : ℝ) ^ (be - ae) := by
        rw [← zpow_add₀ h10.ne']; congr 1; ring
      have h2 : (10 : ℝ) ^ (be - ae) ≤ (10 : ℝ) ^ (-21 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by lia)
      have hbmR : (bm : ℝ) ≤ (10 : ℝ) ^ (21 : ℤ) := by
        have := hcond.2; rw [POW10_21_eq] at this; exact_mod_cast this
      have hprod_le : (bm : ℝ) * (10 : ℝ) ^ (be - ae) ≤ 1 := by
        by_cases hbm_nn : 0 ≤ (bm : ℝ)
        · calc (bm : ℝ) * (10 : ℝ) ^ (be - ae)
              ≤ (10 : ℝ) ^ (21 : ℤ) * (10 : ℝ) ^ (-21 : ℤ) :=
                mul_le_mul hbmR h2 (zpow_nonneg h10.le _) (by positivity)
            _ = 1 := by rw [← zpow_add₀ h10.ne']; simp
        · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hbm_nn) (zpow_nonneg h10.le _)) zero_le_one
      calc (bm : ℝ) * (10 : ℝ) ^ be = ((bm : ℝ) * (10 : ℝ) ^ (be - ae)) * (10 : ℝ) ^ ae := by rw [h1]; ring
        _ ≤ 1 * (10 : ℝ) ^ ae := mul_le_mul_of_nonneg_right hprod_le hpow_ae
    push_cast; linarith
  · have hcb : (bleInt 21 (ae - be) && bleInt bm POW10_21) = false := by
      rw [Bool.and_eq_false_iff, bleInt_eq, bleInt_eq, decide_eq_false_iff_not, decide_eq_false_iff_not]
      tauto
    simp only [hcb, Bool.false_eq_true, ↓reduceIte]
    refine normPos_mem (add_nonneg hx0 hy0) (am + ceilDiv bm (pow10Int (ae - be).toNat)) ae ?_
    set sh : ℕ := (ae - be).toNat
    have hsh_eq : (sh : ℤ) = ae - be := Int.toNat_of_nonneg (by lia)
    have hp_pos : (0 : ℤ) < pow10Int sh := pow10Int_pos sh
    have hpR_pos : (0 : ℝ) < (pow10Int sh : ℝ) := by exact_mod_cast hp_pos
    have hcd : (bm : ℝ) / (pow10Int sh : ℝ) ≤ (ceilDiv bm (pow10Int sh) : ℝ) := by
      rw [div_le_iff₀ hpR_pos]; exact_mod_cast self_le_ceilDiv_mul bm hp_pos
    have hpow_rel : (10 : ℝ) ^ be = (10 : ℝ) ^ ae / (pow10Int sh : ℝ) := by
      rw [pow10Int_real, ← zpow_natCast, hsh_eq, ← zpow_sub₀ h10.ne']; congr 1; ring
    have hy_le : y ≤ (ceilDiv bm (pow10Int sh) : ℝ) * (10 : ℝ) ^ ae := by
      calc y ≤ (bm : ℝ) * ((10 : ℝ) ^ ae / (pow10Int sh : ℝ)) := by rw [← hpow_rel]; exact hy
        _ = ((bm : ℝ) / (pow10Int sh : ℝ)) * (10 : ℝ) ^ ae := by ring
        _ ≤ (ceilDiv bm (pow10Int sh) : ℝ) * (10 : ℝ) ^ ae := mul_le_mul_of_nonneg_right hcd hpow_ae
    push_cast; linarith

/-- Unconditional outward addition soundness on `SciHi18`! -/
theorem add_mem {x y : ℝ} {a b : SciHi18} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (ha : MemUpper x a) (hb : MemUpper y b) :
    MemUpper (x + y) (add a b) := by
  unfold add
  by_cases ha0 : a.mant = 0
  · simp only [ha0, beq_self_eq_true, ↓reduceIte]
    have hxEq : x = 0 := le_antisymm (by simpa [SciHi18.val, ha0] using ha.2) hx0
    simpa [hxEq] using hb
  · simp only [beq_false_of_ne ha0, Bool.false_eq_true, ↓reduceIte]
    by_cases hb0 : b.mant = 0
    · simp only [hb0, beq_self_eq_true, ↓reduceIte]
      have hyEq : y = 0 := le_antisymm (by simpa [SciHi18.val, hb0] using hb.2) hy0
      simpa [hyEq] using ha
    · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : b.exp10 ≤ a.exp10
      · have hleb : bleInt b.exp10 a.exp10 = true := by rw [bleInt_eq]; exact decide_eq_true hle
        simp only [hleb, ↓reduceIte]
        exact addOrdered_mem hx0 hy0 hle ha.2 hb.2
      · have hleb : bleInt b.exp10 a.exp10 = false := by rw [bleInt_eq]; exact decide_eq_false hle
        simp only [hleb, Bool.false_eq_true, ↓reduceIte]
        rw [add_comm]
        exact addOrdered_mem hy0 hx0 (by lia) hb.2 ha.2

/-- Unconditional soundness of `SciHi18.leSciHi`! -/
theorem leSciHi_sound {a : SciHi18} {b : SciHi} (h : a.leSciHi b = true) (ha0 : 0 ≤ a.mant) :
    0 ≤ b.mant ∧ a.val ≤ b.val := by
  unfold leSciHi at h
  by_cases ha_le0 : a.mant ≤ 0
  · have hb_le : bleInt a.mant 0 = true := by rw [bleInt_eq]; exact decide_eq_true ha_le0
    simp only [hb_le, ↓reduceIte, bleInt_eq, decide_eq_true_eq] at h
    have haEq : a.mant = 0 := by lia
    refine ⟨h, ?_⟩
    simp only [SciHi18.val, haEq, Int.cast_zero, zero_mul]
    exact mul_nonneg (by exact_mod_cast h) (zpow_nonneg (by norm_num) _)
  · have hb_le : bleInt a.mant 0 = false := by rw [bleInt_eq]; exact decide_eq_false ha_le0
    simp only [hb_le, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbm : b.mant ≤ 0
    · have hbm_b : bleInt b.mant 0 = true := by rw [bleInt_eq]; exact decide_eq_true hbm
      simp only [hbm_b, ↓reduceIte] at h
      exact absurd h Bool.false_ne_true
    · have hbm_b : bleInt b.mant 0 = false := by rw [bleInt_eq]; exact decide_eq_false hbm
      simp only [hbm_b, Bool.false_eq_true, ↓reduceIte] at h
      have hbm_pos : 1 ≤ b.mant := by lia
      have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
      refine ⟨by lia, ?_⟩
      by_cases hexp : a.exp10 ≤ b.exp10
      · have hexpb : bleInt a.exp10 b.exp10 = true := by rw [bleInt_eq]; exact decide_eq_true hexp
        simp only [hexpb, ↓reduceIte] at h
        set sh : ℕ := (b.exp10 - a.exp10).toNat
        have hsh_eq : (sh : ℤ) = b.exp10 - a.exp10 := Int.toNat_of_nonneg (by lia)
        have hpow_rel : (10 : ℝ) ^ b.exp10 = (10 : ℝ) ^ a.exp10 * (10 : ℝ) ^ sh := by
          rw [← zpow_natCast, hsh_eq, ← zpow_add₀ h10.ne']; congr 1; ring
        unfold SciHi18.val SciHi.val
        rw [hpow_rel]
        by_cases h40 : sh > 40
        · simp only [h40, ↓reduceIte, bleInt_eq, decide_eq_true_eq] at h
          have h1 : (a.mant : ℝ) ≤ (10 : ℝ) ^ (40 : ℕ) := by rw [POW10_40_eq] at h; exact_mod_cast h
          have h2 : (10 : ℝ) ^ (40 : ℕ) ≤ (10 : ℝ) ^ sh := pow_le_pow_right₀ (by norm_num) (by lia)
          have h3 : (1 : ℝ) ≤ (b.mant : ℝ) := by exact_mod_cast hbm_pos
          have ha_le_pow : (a.mant : ℝ) ≤ (b.mant : ℝ) * (10 : ℝ) ^ sh := by nlinarith [pow_nonneg h10.le sh]
          calc (a.mant : ℝ) * (10 : ℝ) ^ a.exp10
              ≤ ((b.mant : ℝ) * (10 : ℝ) ^ sh) * (10 : ℝ) ^ a.exp10 :=
                mul_le_mul_of_nonneg_right ha_le_pow (zpow_nonneg h10.le _)
            _ = (b.mant : ℝ) * ((10 : ℝ) ^ a.exp10 * (10 : ℝ) ^ sh) := by ring
        · simp only [h40, ↓reduceIte, bleInt_eq, decide_eq_true_eq] at h
          have hR : (a.mant : ℝ) ≤ (b.mant : ℝ) * (10 : ℝ) ^ sh := by
            have := (Int.cast_le (R := ℝ)).mpr h; simpa [pow10Int_real] using this
          calc (a.mant : ℝ) * (10 : ℝ) ^ a.exp10
              ≤ ((b.mant : ℝ) * (10 : ℝ) ^ sh) * (10 : ℝ) ^ a.exp10 :=
                mul_le_mul_of_nonneg_right hR (zpow_nonneg h10.le _)
            _ = (b.mant : ℝ) * ((10 : ℝ) ^ a.exp10 * (10 : ℝ) ^ sh) := by ring
      · have hexpb : bleInt a.exp10 b.exp10 = false := by rw [bleInt_eq]; exact decide_eq_false hexp
        simp only [hexpb, Bool.false_eq_true, ↓reduceIte] at h
        set sh : ℕ := (a.exp10 - b.exp10).toNat
        have hsh_eq : (sh : ℤ) = a.exp10 - b.exp10 := Int.toNat_of_nonneg (by lia)
        by_cases h40 : sh > 40
        · simp [h40] at h
        · simp only [h40, ↓reduceIte, bleInt_eq, decide_eq_true_eq] at h
          have hpow_rel : (10 : ℝ) ^ a.exp10 = (10 : ℝ) ^ b.exp10 * (10 : ℝ) ^ sh := by
            rw [← zpow_natCast, hsh_eq, ← zpow_add₀ h10.ne']; congr 1; ring
          have hR : (a.mant : ℝ) * (10 : ℝ) ^ sh ≤ (b.mant : ℝ) := by
            have := (Int.cast_le (R := ℝ)).mpr h; simpa [pow10Int_real] using this
          unfold SciHi18.val SciHi.val
          rw [hpow_rel]
          calc (a.mant : ℝ) * ((10 : ℝ) ^ b.exp10 * (10 : ℝ) ^ sh)
              = ((a.mant : ℝ) * (10 : ℝ) ^ sh) * (10 : ℝ) ^ b.exp10 := by ring
            _ ≤ (b.mant : ℝ) * (10 : ℝ) ^ b.exp10 :=
                mul_le_mul_of_nonneg_right hR (zpow_nonneg h10.le _)

theorem memUpper_to_sciHi {x : ℝ} {a : SciHi18} {b : SciHi}
    (ha : MemUpper x a) (hle : a.leSciHi b = true) : SciHi.MemUpper x b := by
  obtain ⟨hb0, hval⟩ := leSciHi_sound hle ha.1
  exact ⟨hb0, ha.2.trans hval⟩

end SciHi18

/-- Unconditional soundness of `leS18SciHi`. -/
theorem leS18SciHi_sound {v : ℤ} {b : SciHi} (h : leS18SciHi v b = true) (hv0 : 0 ≤ v) :
    0 ≤ b.mant ∧ (v : ℝ) / (OrdS18 : ℝ) ≤ b.val := by
  unfold leS18SciHi at h
  by_cases hv : v ≤ 0
  · simp only [bleInt_eq, decide_eq_true hv, ↓reduceIte, decide_eq_true_eq] at h
    have hvEq : v = 0 := by lia
    refine ⟨h, ?_⟩
    simp only [hvEq, Int.cast_zero, zero_div]
    exact mul_nonneg (by exact_mod_cast h) (zpow_nonneg (by norm_num) _)
  · simp only [bleInt_eq, decide_eq_false hv, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbm : b.mant ≤ 0
    · simp only [decide_eq_true hbm, ↓reduceIte] at h
      exact absurd h Bool.false_ne_true
    · simp only [decide_eq_false hbm, Bool.false_eq_true, ↓reduceIte] at h
      have hbm_pos : 1 ≤ b.mant := by lia
      have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
      refine ⟨by lia, ?_⟩
      set sh := b.exp10 + 18
      have hs18_inv : (v : ℝ) / (OrdS18 : ℝ) = (v : ℝ) * (10 : ℝ) ^ (-18 : ℤ) := by
        rw [show (-18 : ℤ) = -((18 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
          ← S18_real_eq_pow]
      rw [hs18_inv]; unfold SciHi.val
      by_cases hsh0 : 0 ≤ sh
      · simp only [decide_eq_true hsh0, ↓reduceIte] at h
        set shN : ℕ := sh.toNat
        have hshN : (shN : ℤ) = sh := Int.toNat_of_nonneg hsh0
        have hpow_rel : (10 : ℝ) ^ b.exp10 = (10 : ℝ) ^ (-18 : ℤ) * (10 : ℝ) ^ shN := by
          rw [← zpow_natCast, hshN, ← zpow_add₀ h10.ne']; congr 1; dsimp [sh]; ring
        rw [hpow_rel]
        by_cases h40 : 40 ≤ sh
        · simp only [decide_eq_true h40, ↓reduceIte, decide_eq_true_eq] at h
          have h1 : (v : ℝ) ≤ (10 : ℝ) ^ (40 : ℕ) := by rw [POW10_40_eq] at h; exact_mod_cast h
          have h2 : (10 : ℝ) ^ (40 : ℕ) ≤ (10 : ℝ) ^ shN := pow_le_pow_right₀ (by norm_num) (by lia)
          have h3 : (1 : ℝ) ≤ (b.mant : ℝ) := by exact_mod_cast hbm_pos
          have hv_le : (v : ℝ) ≤ (b.mant : ℝ) * (10 : ℝ) ^ shN :=
            calc (v : ℝ) ≤ (10 : ℝ) ^ (40 : ℕ) := h1
              _ ≤ (10 : ℝ) ^ shN := h2
              _ = 1 * (10 : ℝ) ^ shN := (one_mul _).symm
              _ ≤ (b.mant : ℝ) * (10 : ℝ) ^ shN := mul_le_mul_of_nonneg_right h3 (pow_nonneg h10.le shN)
          calc (v : ℝ) * (10 : ℝ) ^ (-18 : ℤ)
              ≤ ((b.mant : ℝ) * (10 : ℝ) ^ shN) * (10 : ℝ) ^ (-18 : ℤ) :=
                mul_le_mul_of_nonneg_right hv_le (zpow_nonneg h10.le _)
            _ = (b.mant : ℝ) * ((10 : ℝ) ^ (-18 : ℤ) * (10 : ℝ) ^ shN) := by ring
        · simp only [decide_eq_false h40, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
          have hR : (v : ℝ) ≤ (b.mant : ℝ) * (10 : ℝ) ^ shN := by
            have := (Int.cast_le (R := ℝ)).mpr h; simpa [pow10Int_real] using this
          calc (v : ℝ) * (10 : ℝ) ^ (-18 : ℤ)
              ≤ ((b.mant : ℝ) * (10 : ℝ) ^ shN) * (10 : ℝ) ^ (-18 : ℤ) :=
                mul_le_mul_of_nonneg_right hR (zpow_nonneg h10.le _)
            _ = (b.mant : ℝ) * ((10 : ℝ) ^ (-18 : ℤ) * (10 : ℝ) ^ shN) := by ring
      · simp only [decide_eq_false hsh0, Bool.false_eq_true, ↓reduceIte] at h
        set negSh : ℕ := (-sh).toNat
        have hnegSh : (negSh : ℤ) = -sh := Int.toNat_of_nonneg (by lia)
        by_cases h40 : negSh > 40
        · simp only [h40, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
        · simp only [h40, ↓reduceIte, decide_eq_true_eq] at h
          have hpow_rel : (10 : ℝ) ^ (-18 : ℤ) = (10 : ℝ) ^ b.exp10 * (10 : ℝ) ^ negSh := by
            rw [← zpow_natCast, hnegSh, ← zpow_add₀ h10.ne']; congr 1; dsimp [sh]; ring
          have hR : (v : ℝ) * (10 : ℝ) ^ negSh ≤ (b.mant : ℝ) := by
            have := (Int.cast_le (R := ℝ)).mpr h; simpa [pow10Int_real] using this
          rw [hpow_rel]
          calc (v : ℝ) * ((10 : ℝ) ^ b.exp10 * (10 : ℝ) ^ negSh)
              = ((v : ℝ) * (10 : ℝ) ^ negSh) * (10 : ℝ) ^ b.exp10 := by ring
            _ ≤ (b.mant : ℝ) * (10 : ℝ) ^ b.exp10 :=
                mul_le_mul_of_nonneg_right hR (zpow_nonneg h10.le _)

/-! ### Certified Exponential Lower Bound `expPosLo20_sound` -/

private theorem expTaylorLoLoop_le :
    ∀ (f num d j tNum tDen acc : ℕ), 0 < d → 0 < j → 0 < tDen →
      (tNum : ℝ) / (tDen : ℝ) = (EXP_PREC : ℝ) * ((num : ℝ) / (d : ℝ)) ^ (j - 1) / ((j - 1).factorial : ℝ) →
      (acc : ℝ) ≤ (EXP_PREC : ℝ) * ∑ i ∈ Finset.range j, ((num : ℝ) / (d : ℝ)) ^ i / (i.factorial : ℝ) →
      (expTaylorLoLoop f num d j tNum tDen acc : ℝ) ≤
        (EXP_PREC : ℝ) * ∑ i ∈ Finset.range (j + f), ((num : ℝ) / (d : ℝ)) ^ i / (i.factorial : ℝ)
  | 0, _, _, _, _, _, _, _, _, _, _, hacc => by simpa [expTaylorLoLoop] using hacc
  | f + 1, num, d, j, tNum, tDen, acc, hd, hj, htDen, hterm, hacc => by
    unfold expTaylorLoLoop
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have htDenR : (0 : ℝ) < (tDen : ℝ) := Nat.cast_pos.mpr htDen
    have hnDen_pos : 0 < tDen * (d * j) := mul_pos htDen (mul_pos hd hj)
    have hnDenR : (0 : ℝ) < ((tDen * (d * j) : ℕ) : ℝ) := Nat.cast_pos.mpr hnDen_pos
    have hnext_term :
        ((tNum * num : ℕ) : ℝ) / ((tDen * (d * j) : ℕ) : ℝ) =
          (EXP_PREC : ℝ) * ((num : ℝ) / (d : ℝ)) ^ j / (j.factorial : ℝ) := by
      have hj_eq : j = (j - 1) + 1 := by lia
      have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
        have hjR' : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast hj_eq.symm
        conv_lhs => rw [hj_eq]
        rw [Nat.factorial_succ]; push_cast; rw [hjR']
      have hpow : ((num : ℝ) / (d : ℝ)) ^ j = ((num : ℝ) / (d : ℝ)) ^ (j - 1) * ((num : ℝ) / (d : ℝ)) := by
        conv_lhs => rw [hj_eq]; rw [pow_succ]
      rw [hpow, hfac]
      have hfrac : ((tNum * num : ℕ) : ℝ) / ((tDen * (d * j) : ℕ) : ℝ) =
          ((tNum : ℝ) / (tDen : ℝ)) * ((num : ℝ) / (d : ℝ)) / (j : ℝ) := by
        push_cast; field_simp [htDenR.ne', hdR.ne', hjR.ne']
      rw [hfrac, hterm]; ring
    have hdiv_le : ((tNum * num / (tDen * (d * j)) : ℕ) : ℝ) ≤
        (EXP_PREC : ℝ) * ((num : ℝ) / (d : ℝ)) ^ j / (j.factorial : ℝ) := by
      rw [← hnext_term, le_div_iff₀ hnDenR]
      exact_mod_cast Nat.div_mul_le_self (tNum * num) (tDen * (d * j))
    have hacc' : ((acc + tNum * num / (tDen * (d * j)) : ℕ) : ℝ) ≤
        (EXP_PREC : ℝ) * ∑ i ∈ Finset.range (j + 1), ((num : ℝ) / (d : ℝ)) ^ i / (i.factorial : ℝ) := by
      rw [Finset.sum_range_succ, mul_add, ← mul_div_assoc]
      push_cast; linarith
    have ih := expTaylorLoLoop_le f num d (j + 1) (tNum * num) (tDen * (d * j))
      (acc + tNum * num / (tDen * (d * j))) hd (Nat.succ_pos j) hnDen_pos
      (by simpa using hnext_term) hacc'
    have hidx : j + 1 + f = j + (f + 1) := by lia
    rwa [hidx] at ih

private theorem expTaylorLoLoop_ge_acc :
    ∀ (f num d j tNum tDen acc : ℕ), acc ≤ expTaylorLoLoop f num d j tNum tDen acc
  | 0, _, _, _, _, _, _ => le_rfl
  | f + 1, num, d, j, _tNum, _tDen, acc =>
    le_trans (Nat.le_add_right acc _) (expTaylorLoLoop_ge_acc f num d (j + 1) _ _ _)

private theorem expDownFloorLoop_sound :
    ∀ (f : ℕ) (m e : ℤ), 0 < m →
      0 < (expDownFloorLoop f m e).1 ∧
      ((expDownFloorLoop f m e).1 : ℝ) * (10 : ℝ) ^ (expDownFloorLoop f m e).2 ≤
        (m : ℝ) * (10 : ℝ) ^ e
  | 0, m, e, hm => ⟨hm, le_rfl⟩
  | f + 1, m, e, hm => by
    unfold expDownFloorLoop
    by_cases hge : EXP_NORM_HI ≤ m
    · have hgeb : bleInt EXP_NORM_HI m = true := by rw [bleInt_eq]; exact decide_eq_true hge
      simp only [hgeb, ↓reduceIte]
      have hm10_pos : 0 < m / 10 := by
        have hhi : (10 : ℤ) ≤ EXP_NORM_HI := by decide
        lia
      obtain ⟨hpos', hle'⟩ := expDownFloorLoop_sound f (m / 10) (e + 1) hm10_pos
      refine ⟨hpos', le_trans hle' ?_⟩
      have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
      have hed : ((m / 10 : ℤ) : ℝ) * 10 ≤ (m : ℝ) := by
        exact_mod_cast ediv_mul_le_self m (by norm_num : (0 : ℤ) < 10)
      rw [zpow_add_one₀ h10.ne']
      calc ((m / 10 : ℤ) : ℝ) * ((10 : ℝ) ^ e * 10)
          = (((m / 10 : ℤ) : ℝ) * 10) * (10 : ℝ) ^ e := by ring
        _ ≤ (m : ℝ) * (10 : ℝ) ^ e := mul_le_mul_of_nonneg_right hed (zpow_nonneg h10.le e)
    · have hgeb : bleInt EXP_NORM_HI m = false := by rw [bleInt_eq]; exact decide_eq_false hge
      simp only [hgeb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm, le_rfl⟩

private theorem expSquareLoLoop_sound :
    ∀ (k : ℕ) (m e : ℤ) (y : ℝ), EXP_PREC ≤ m → 0 ≤ y → (m : ℝ) * (10 : ℝ) ^ e ≤ y →
      0 < (expSquareLoLoop k m e).1 ∧
      ((expSquareLoLoop k m e).1 : ℝ) * (10 : ℝ) ^ (expSquareLoLoop k m e).2 ≤ y ^ (2 ^ k)
  | 0, m, e, y, hm, _, hle => by
    simp only [expSquareLoLoop, pow_zero, pow_one]
    exact ⟨lt_of_lt_of_le EXP_PREC_pos hm, hle⟩
  | k + 1, m, e, y, hm, hy, hle => by
    unfold expSquareLoLoop
    have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
    have hm1_ge : EXP_PREC ≤ (m * m) / EXP_PREC := by
      have hsq : EXP_PREC * EXP_PREC ≤ m * m := by nlinarith [EXP_PREC_pos]
      exact (Int.le_ediv_iff_mul_le EXP_PREC_pos).mpr hsq
    have hm1_pos : 0 < (m * m) / EXP_PREC := lt_of_lt_of_le EXP_PREC_pos hm1_ge
    have hsq_le : (((m * m) / EXP_PREC : ℤ) : ℝ) * (10 : ℝ) ^ (2 * e + 22) ≤ y ^ 2 := by
      have hed : (((m * m) / EXP_PREC : ℤ) : ℝ) * (EXP_PREC : ℝ) ≤ ((m * m : ℤ) : ℝ) := by
        exact_mod_cast ediv_mul_le_self (m * m) EXP_PREC_pos
      have hepR : (EXP_PREC : ℝ) = (10 : ℝ) ^ (22 : ℤ) := by rw [EXP_PREC_eq_pow]; norm_num
      have hpow2 : (10 : ℝ) ^ (2 * e + 22) = (10 : ℝ) ^ (22 : ℤ) * ((10 : ℝ) ^ e) ^ 2 := by
        rw [zpow_add₀ h10.ne', two_mul, zpow_add₀ h10.ne', sq]; ring
      have h1 : (((m * m) / EXP_PREC : ℤ) : ℝ) * (10 : ℝ) ^ (2 * e + 22) ≤ ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 := by
        rw [hpow2, ← hepR]
        calc (((m * m) / EXP_PREC : ℤ) : ℝ) * ((EXP_PREC : ℝ) * ((10 : ℝ) ^ e) ^ 2)
            = ((((m * m) / EXP_PREC : ℤ) : ℝ) * (EXP_PREC : ℝ)) * ((10 : ℝ) ^ e) ^ 2 := by ring
          _ ≤ ((m * m : ℤ) : ℝ) * ((10 : ℝ) ^ e) ^ 2 :=
              mul_le_mul_of_nonneg_right hed (sq_nonneg _)
          _ = ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 := by push_cast; ring
      have h2 : ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 ≤ y ^ 2 := by
        have hmR : 0 ≤ (m : ℝ) * (10 : ℝ) ^ e :=
          mul_nonneg (by exact_mod_cast (lt_of_lt_of_le EXP_PREC_pos hm).le) (zpow_nonneg h10.le e)
        nlinarith
      exact h1.trans h2
    -- Note `expDownFloorLoop` preserves `EXP_PREC ≤ m2` since `EXP_NORM_HI / 10 = EXP_PREC`!
    have hdown_ge : ∀ (f : ℕ) (a b : ℤ), EXP_PREC ≤ a → EXP_PREC ≤ (expDownFloorLoop f a b).1 := by
      intro f
      induction f with
      | zero => intro a b ha; exact ha
      | succ f ih =>
        intro a b ha
        unfold expDownFloorLoop
        by_cases hge : EXP_NORM_HI ≤ a
        · simp only [bleInt_eq, decide_eq_true hge, ↓reduceIte]
          apply ih
          have heq : EXP_NORM_HI = EXP_PREC * 10 := by decide
          lia
        · simp only [bleInt_eq, decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]; exact ha
    set m1 := (m * m) / EXP_PREC
    set e1 := 2 * e + 22
    obtain ⟨_, hdown_le⟩ := expDownFloorLoop_sound 40 m1 e1 hm1_pos
    have hm2_ge : EXP_PREC ≤ (expDownFloorLoop 40 m1 e1).1 := hdown_ge 40 m1 e1 hm1_ge
    obtain ⟨hpos', hle'⟩ := expSquareLoLoop_sound k (expDownFloorLoop 40 m1 e1).1
      (expDownFloorLoop 40 m1 e1).2 (y ^ 2) hm2_ge (sq_nonneg y) (hdown_le.trans hsq_le)
    refine ⟨hpos', ?_⟩
    rw [← pow_mul, ← pow_succ'] at hle'
    exact hle'

/-- **Certified Exponential Lower Bound (`expPosLo20_sound`)**:
    For every `num : ℕ` and `den > 0`, `(m, e) := expPosLo20 num den` satisfies
    `0 < m` and `(m : ℝ) * 10 ^ e ≤ Real.exp (num / den)`. -/
theorem expPosLo20_sound (num : ℕ) {den : ℕ} (hden : 0 < den) :
    let r := expPosLo20 num den
    0 < r.1 ∧ (r.1 : ℝ) * (10 : ℝ) ^ r.2 ≤ Real.exp ((num : ℝ) / (den : ℝ)) := by
  unfold expPosLo20
  simp only [beq_false_of_ne hden.ne', Bool.false_eq_true, ↓reduceIte]
  by_cases hnum : num = 0
  · subst hnum
    simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_zero, zero_div, Real.exp_zero]
    refine ⟨EXP_PREC_pos, ?_⟩
    have hep : (EXP_PREC : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by rw [EXP_PREC_eq_pow]; norm_num
    rw [hep, show (-22 : ℤ) = -((22 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (by positivity)]
  · simp only [beq_false_of_ne hnum, Bool.false_eq_true, ↓reduceIte]
    set k := expHalvingsLoop 24 num den 1 0
    set d := den * (Nat.pow 2 k)
    have hd_pos : 0 < d := mul_pos hden (pow_pos two_pos k)
    set pNat : ℕ := EXP_PREC.toNat
    have hpNat_eq : (pNat : ℤ) = EXP_PREC := Int.toNat_of_nonneg EXP_PREC_pos.le
    have hpNat_R : (pNat : ℝ) = (EXP_PREC : ℝ) := by exact_mod_cast hpNat_eq
    set tSum : ℕ := expTaylorLoLoop 19 num d 1 pNat 1 pNat
    have htSum_ge : EXP_PREC ≤ (tSum : ℤ) := by
      have := expTaylorLoLoop_ge_acc 19 num d 1 pNat 1 pNat
      rw [← hpNat_eq]; exact_mod_cast this
    have htSum_le : (tSum : ℝ) ≤ (EXP_PREC : ℝ) * Real.exp ((num : ℝ) / (d : ℝ)) := by
      have h1 := expTaylorLoLoop_le 19 num d 1 pNat 1 pNat hd_pos one_pos one_pos
        (by simp [hpNat_R]) (by simp [hpNat_R])
      have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (num : ℝ) / (d : ℝ) by positivity) (1 + 19)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by exact_mod_cast EXP_PREC_pos.le))
    have htSum_scaled : ((tSum : ℤ) : ℝ) * (10 : ℝ) ^ (-22 : ℤ) ≤ Real.exp ((num : ℝ) / (d : ℝ)) := by
      have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
      have hep : (EXP_PREC : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by rw [EXP_PREC_eq_pow]; norm_num
      have hinv : (10 : ℝ) ^ (-22 : ℤ) = ((EXP_PREC : ℝ))⁻¹ := by
        rw [hep, show (-22 : ℤ) = -((22 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
      rw [Int.cast_natCast, hinv, ← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast EXP_PREC_pos)]
      linarith
    obtain ⟨hpos, hle⟩ := expSquareLoLoop_sound k (tSum : ℤ) (-22) (Real.exp ((num : ℝ) / (d : ℝ)))
      htSum_ge (Real.exp_pos _).le htSum_scaled
    refine ⟨hpos, le_trans hle ?_⟩
    rw [← Real.exp_nat_mul]
    apply le_of_eq; congr 1
    have h2k_ne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    have hden_ne : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
    dsimp [d]; push_cast; field_simp [h2k_ne, hden_ne]

/-! ### Outward Comparison Corollaries (`checkRatExpNegLeSci`, `checkBetaZeroBound`, `checkQPrimBase`) -/

private lemma cross_pow10_decide_le {lhs rhs : ℤ} {sh : ℤ} (hrhs_pos : 0 < rhs)
    (h : (if decide (0 ≤ sh) = true then
            if decide (60 ≤ sh) = true then decide (lhs ≤ SciHi18.POW10_60)
            else decide (lhs ≤ rhs * pow10Int sh.toNat)
          else
            let negSh := (-sh).toNat
            if negSh > 60 then false
            else decide (lhs * pow10Int negSh ≤ rhs)) = true) :
    (lhs : ℝ) ≤ (rhs : ℝ) * (10 : ℝ) ^ sh := by
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  have hrhs1 : (1 : ℝ) ≤ (rhs : ℝ) := by exact_mod_cast (show 1 ≤ rhs by lia)
  by_cases hsh0 : 0 ≤ sh
  · simp only [decide_eq_true hsh0, ↓reduceIte] at h
    set shN : ℕ := sh.toNat
    have hshN : (shN : ℤ) = sh := Int.toNat_of_nonneg hsh0
    rw [← hshN, zpow_natCast]
    by_cases h60 : 60 ≤ sh
    · simp only [decide_eq_true h60, ↓reduceIte, decide_eq_true_eq] at h
      have h1 : (lhs : ℝ) ≤ (10 : ℝ) ^ (60 : ℕ) := by rw [POW10_60_eq] at h; exact_mod_cast h
      have h2 : (10 : ℝ) ^ (60 : ℕ) ≤ (10 : ℝ) ^ shN := pow_le_pow_right₀ (by norm_num) (by lia)
      calc (lhs : ℝ) ≤ (10 : ℝ) ^ (60 : ℕ) := h1
        _ ≤ (10 : ℝ) ^ shN := h2
        _ = 1 * (10 : ℝ) ^ shN := (one_mul _).symm
        _ ≤ (rhs : ℝ) * (10 : ℝ) ^ shN := mul_le_mul_of_nonneg_right hrhs1 (pow_nonneg h10.le shN)
    · simp only [decide_eq_false h60, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
      have := (Int.cast_le (R := ℝ)).mpr h
      simpa [pow10Int_real] using this
  · simp only [decide_eq_false hsh0, Bool.false_eq_true, ↓reduceIte] at h
    set negSh : ℕ := (-sh).toNat
    have hnegSh : (negSh : ℤ) = -sh := Int.toNat_of_nonneg (by lia)
    by_cases h60 : negSh > 60
    · simp only [h60, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
    · simp only [h60, ↓reduceIte, decide_eq_true_eq] at h
      have hR : (lhs : ℝ) * (10 : ℝ) ^ negSh ≤ (rhs : ℝ) := by
        have := (Int.cast_le (R := ℝ)).mpr h; simpa [pow10Int_real] using this
      have hpow_neg : (10 : ℝ) ^ sh = ((10 : ℝ) ^ negSh)⁻¹ := by
        rw [show sh = -(negSh : ℤ) by lia, zpow_neg, zpow_natCast]
      rw [hpow_neg, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h10 negSh)]
      exact hR

private lemma cross_pow10_le {lhs rhs : ℤ} {sh : ℤ} (hrhs_pos : 0 < rhs)
    (h : (if bleInt 0 sh then
            if bleInt 60 sh then bleInt lhs SciHi18.POW10_60
            else bleInt lhs (rhs * pow10Int sh.toNat)
          else
            let negSh := (-sh).toNat
            if negSh > 60 then false
            else bleInt (lhs * pow10Int negSh) rhs) = true) :
    (lhs : ℝ) ≤ (rhs : ℝ) * (10 : ℝ) ^ sh := by
  simp only [bleInt_eq] at h
  exact cross_pow10_decide_le hrhs_pos h

theorem checkRatExpNegLeSci_sound {rNum rDen eNum eDen : ℕ} {target : SciHi}
    (h : checkRatExpNegLeSci rNum rDen eNum eDen target = true) :
    SciHi.MemUpper (((rNum : ℝ) / (rDen : ℝ)) * Real.exp (-((eNum : ℝ) / (eDen : ℝ)))) target := by
  unfold checkRatExpNegLeSci at h
  by_cases hr0 : rNum = 0
  · subst hr0
    simp only [beq_self_eq_true, ↓reduceIte, bleInt_eq, decide_eq_true_eq] at h
    exact ⟨h, by simp; exact mul_nonneg (by exact_mod_cast h) (zpow_nonneg (by norm_num) _)⟩
  · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbad : rDen = 0 ∨ eDen = 0 ∨ target.mant ≤ 0
    · have hbb : (rDen == 0 || eDen == 0 || bleInt target.mant 0) = true := by
        rcases hbad with h1 | h2 | h3
        · simp [h1]
        · simp [h2]
        · simp [bleInt_eq, h3]
      simp only [hbb, ↓reduceIte] at h
      exact absurd h Bool.false_ne_true
    · push Not at hbad
      rcases hbad with ⟨hrDen_ne, heDen_ne, ht_pos⟩
      have hbb : (rDen == 0 || eDen == 0 || bleInt target.mant 0) = false := by
        simp [beq_false_of_ne hrDen_ne, beq_false_of_ne heDen_ne, bleInt_eq, decide_eq_false (by lia : ¬ target.mant ≤ 0)]
      simp only [hbb, Bool.false_eq_true, ↓reduceIte] at h
      have hrDen_pos : 0 < rDen := Nat.pos_of_ne_zero hrDen_ne
      have heDen_pos : 0 < eDen := Nat.pos_of_ne_zero heDen_ne
      have hexp_s := expPosLo20_sound eNum heDen_pos
      generalize expPosLo20 eNum eDen = me at hexp_s h
      rcases me with ⟨m, e⟩
      rcases hexp_s with ⟨hm_pos, hexp_le⟩
      have hm_nle : bleInt m 0 = false := by rw [bleInt_eq]; exact decide_eq_false (by lia)
      simp only [hm_nle, Bool.false_eq_true, ↓reduceIte] at h
      have hrhs_pos : 0 < target.mant * (rDen : ℤ) * m :=
        mul_pos (mul_pos ht_pos (Int.natCast_pos.mpr hrDen_pos)) hm_pos
      have hcross := cross_pow10_le hrhs_pos h
      refine ⟨by lia, ?_⟩
      have hrDenR : (0 : ℝ) < (rDen : ℝ) := Nat.cast_pos.mpr hrDen_pos
      have hm_pow_pos : (0 : ℝ) < (m : ℝ) * (10 : ℝ) ^ e :=
        mul_pos (by exact_mod_cast hm_pos) (zpow_pos (by norm_num) e)
      have h10 : (10 : ℝ) ≠ 0 := by norm_num
      have hinv_exp : Real.exp (-((eNum : ℝ) / (eDen : ℝ))) ≤ ((m : ℝ) * (10 : ℝ) ^ e)⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ hm_pow_pos hexp_le
      have hstep : ((rNum : ℝ) / (rDen : ℝ)) * ((m : ℝ) * (10 : ℝ) ^ e)⁻¹ ≤ target.val := by
        have hrewL : ((rNum : ℝ) / (rDen : ℝ)) * ((m : ℝ) * (10 : ℝ) ^ e)⁻¹ =
            (rNum : ℝ) / ((rDen : ℝ) * ((m : ℝ) * (10 : ℝ) ^ e)) := by
          rw [← div_eq_mul_inv, div_div]
        rw [hrewL, div_le_iff₀ (mul_pos hrDenR hm_pow_pos)]
        unfold SciHi.val
        have hrew : (target.mant : ℝ) * (10 : ℝ) ^ target.exp10 * ((rDen : ℝ) * ((m : ℝ) * (10 : ℝ) ^ e)) =
            ((target.mant * (rDen : ℤ) * m : ℤ) : ℝ) * (10 : ℝ) ^ (target.exp10 + e) := by
          push_cast; rw [zpow_add₀ h10]; ring
        rw [hrew]; exact_mod_cast hcross
      exact (mul_le_mul_of_nonneg_left hinv_exp (div_nonneg (Nat.cast_nonneg _) hrDenR.le)).trans hstep

theorem checkRatExpNegLeScale_sound {rNum rDen eNum eDen : ℕ} {targetHi : ℤ}
    (h : checkRatExpNegLeScale rNum rDen eNum eDen targetHi = true) :
    0 ≤ targetHi ∧
    ((rNum : ℝ) / (rDen : ℝ)) * Real.exp (-((eNum : ℝ) / (eDen : ℝ))) ≤ (targetHi : ℝ) / (SCALE : ℝ) := by
  have hm := checkRatExpNegLeSci_sound h
  refine ⟨hm.1, ?_⟩
  have hval : (SciHi.mk targetHi (-10)).val = (targetHi : ℝ) / (SCALE : ℝ) := by
    unfold SciHi.val
    rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    congr 1; rw [SCALE_eq_pow]; norm_num
  rw [← hval]; exact hm.2

private lemma exp_sub_one_ge_dLo {m e : ℤ} {x : ℝ}
    (hexp : (m : ℝ) * (10 : ℝ) ^ e ≤ Real.exp x)
    (hdLo_pos : 0 < (if bleInt 0 e then m - 1 else
      let negE := (-e).toNat; if negE > 25 then 0 else m - pow10Int negE)) :
    let dLo : ℤ := if bleInt 0 e then m - 1 else
      let negE := (-e).toNat; if negE > 25 then 0 else m - pow10Int negE
    (dLo : ℝ) * (10 : ℝ) ^ e ≤ Real.exp x - 1 := by
  intro dLo
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  by_cases he0 : 0 ≤ e
  · have hdLo_eq : dLo = m - 1 := by simp [dLo, bleInt_eq, he0]
    rw [hdLo_eq]
    have hpow_ge : (1 : ℝ) ≤ (10 : ℝ) ^ e := one_le_zpow₀ (by norm_num) he0
    push_cast; linarith
  · have hdLo_eq : dLo = (let negE := (-e).toNat; if negE > 25 then 0 else m - pow10Int negE) := by
      simp [dLo, bleInt_eq, decide_eq_false he0]
    set negE : ℕ := (-e).toNat
    have hnegE : (negE : ℤ) = -e := Int.toNat_of_nonneg (by lia)
    by_cases h25 : negE > 25
    · exfalso
      have h0 : dLo = 0 := by simp [hdLo_eq, negE, h25]
      change 0 < dLo at hdLo_pos; lia
    · have hd : dLo = m - pow10Int negE := by simp [hdLo_eq, negE, h25]
      rw [hd]
      have hpow_mul : (pow10Int negE : ℝ) * (10 : ℝ) ^ e = 1 := by
        rw [pow10Int_real, ← zpow_natCast, hnegE, ← zpow_add₀ h10.ne']; simp
      push_cast; linarith

theorem checkRatInvExpSubOneLeScale_sound {rNum rDen eNum eDen : ℕ} {targetHi : ℤ}
    (h : checkRatInvExpSubOneLeScale rNum rDen eNum eDen targetHi = true) :
    0 ≤ targetHi ∧
    ((rNum : ℝ) / (rDen : ℝ)) * (1 / (Real.exp ((eNum : ℝ) / (eDen : ℝ)) - 1)) ≤
      (targetHi : ℝ) / (SCALE : ℝ) := by
  unfold checkRatInvExpSubOneLeScale at h
  by_cases hr0 : rNum = 0
  · subst hr0
    simp only [beq_self_eq_true, ↓reduceIte, bleInt_eq, decide_eq_true_eq] at h
    exact ⟨h, by simp; exact div_nonneg (by exact_mod_cast h) SCALE_real_pos.le⟩
  · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbad : rDen = 0 ∨ eDen = 0 ∨ targetHi ≤ 0
    · have hbb : (rDen == 0 || eDen == 0 || bleInt targetHi 0) = true := by
        rcases hbad with h1 | h2 | h3
        · simp [h1]
        · simp [h2]
        · simp [bleInt_eq, h3]
      simp only [hbb, ↓reduceIte] at h
      exact absurd h Bool.false_ne_true
    · push Not at hbad
      rcases hbad with ⟨hrDen_ne, heDen_ne, ht_pos⟩
      have hbb : (rDen == 0 || eDen == 0 || bleInt targetHi 0) = false := by
        simp [beq_false_of_ne hrDen_ne, beq_false_of_ne heDen_ne, bleInt_eq,
          decide_eq_false (by lia : ¬ targetHi ≤ 0)]
      simp only [hbb, Bool.false_eq_true, ↓reduceIte] at h
      have hrDen_pos : 0 < rDen := Nat.pos_of_ne_zero hrDen_ne
      have heDen_pos : 0 < eDen := Nat.pos_of_ne_zero heDen_ne
      have hexp_s := expPosLo20_sound eNum heDen_pos
      generalize expPosLo20 eNum eDen = me at hexp_s h
      rcases me with ⟨m, e⟩
      rcases hexp_s with ⟨hm_pos, hexp_le⟩
      have hm_nle : bleInt m 0 = false := by rw [bleInt_eq]; exact decide_eq_false (by lia)
      simp only [hm_nle, Bool.false_eq_true, ↓reduceIte] at h
      set dLo : ℤ := if bleInt 0 e then m - 1 else
        let negE := (-e).toNat; if negE > 25 then 0 else m - pow10Int negE
      by_cases hd0 : dLo ≤ 0
      · simp only [bleInt_eq, decide_eq_true hd0, ↓reduceIte] at h
        exact absurd h Bool.false_ne_true
      · have hd_pos : 0 < dLo := not_le.mp hd0
        simp only [bleInt_eq, decide_eq_false hd0, Bool.false_eq_true, ↓reduceIte] at h
        have hrhs_pos : 0 < targetHi * (rDen : ℤ) * dLo :=
          mul_pos (mul_pos ht_pos (Int.natCast_pos.mpr hrDen_pos)) hd_pos
        have hcross := cross_pow10_decide_le hrhs_pos h
        have hsub_ge : (dLo : ℝ) * (10 : ℝ) ^ e ≤ Real.exp ((eNum : ℝ) / (eDen : ℝ)) - 1 :=
          exp_sub_one_ge_dLo hexp_le hd_pos
        have hdPow_pos : (0 : ℝ) < (dLo : ℝ) * (10 : ℝ) ^ e :=
          mul_pos (by exact_mod_cast hd_pos) (zpow_pos (by norm_num) e)
        have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
        have hrDenR : (0 : ℝ) < (rDen : ℝ) := Nat.cast_pos.mpr hrDen_pos
        refine ⟨by lia, ?_⟩
        have hinv : 1 / (Real.exp ((eNum : ℝ) / (eDen : ℝ)) - 1) ≤ 1 / ((dLo : ℝ) * (10 : ℝ) ^ e) :=
          one_div_le_one_div_of_le hdPow_pos hsub_ge
        have hstep : ((rNum : ℝ) / (rDen : ℝ)) * (1 / ((dLo : ℝ) * (10 : ℝ) ^ e)) ≤
            (targetHi : ℝ) / (SCALE : ℝ) := by
          rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (mul_pos hrDenR hdPow_pos) SCALE_real_pos]
          have hsc : (SCALE : ℝ) = (10 : ℝ) ^ (10 : ℤ) := by rw [SCALE_eq_pow]; norm_num
          have hcross' : (rNum : ℝ) * (10 : ℝ) ^ (10 : ℤ) ≤
              ((targetHi * (rDen : ℤ) * dLo : ℤ) : ℝ) * (10 : ℝ) ^ e := by
            have h1 : (10 : ℝ) ^ (e - 10) * (10 : ℝ) ^ (10 : ℤ) = (10 : ℝ) ^ e := by
              rw [← zpow_add₀ h10.ne']; congr 1; ring
            have hm := mul_le_mul_of_nonneg_right hcross (zpow_nonneg h10.le (10 : ℤ))
            push_cast at hm ⊢
            linarith [show ((targetHi : ℝ) * (rDen : ℝ) * (dLo : ℝ)) * (10 : ℝ) ^ (e - 10) * (10 : ℝ) ^ (10 : ℤ) =
              ((targetHi : ℝ) * (rDen : ℝ) * (dLo : ℝ)) * (10 : ℝ) ^ e by rw [mul_assoc, h1]]
          rw [hsc]; push_cast at hcross'; linarith
        exact (mul_le_mul_of_nonneg_left hinv (div_nonneg (Nat.cast_nonneg _) hrDenR.le)).trans hstep

theorem checkBetaZeroBound_sound {logNum logDen minNum minDen : ℕ} {valHi : ℤ}
    (h : checkBetaZeroBound logNum logDen minNum minDen valHi = true) :
    0 ≤ valHi ∧
    betaZeroBoundReal ((logNum : ℝ) / (logDen : ℝ)) ((minNum : ℝ) / (minDen : ℝ)) ≤
      (valHi : ℝ) / (SCALE : ℝ) := by
  unfold checkBetaZeroBound at h
  by_cases h0 : logDen = 0 ∨ minDen = 0
  · have hb : (logDen == 0 || minDen == 0) = true := by
      rcases h0 with h1 | h2
      · simp [h1]
      · simp [h2]
    simp only [hb, ↓reduceIte] at h
    exact absurd h Bool.false_ne_true
  · push Not at h0
    rcases h0 with ⟨hld_ne, hmd_ne⟩
    have hld_pos : 0 < logDen := Nat.pos_of_ne_zero hld_ne
    have hmd_pos : 0 < minDen := Nat.pos_of_ne_zero hmd_ne
    simp only [beq_false_of_ne hld_ne, beq_false_of_ne hmd_ne, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h35 : 3 * SCALE ≤ 5 * valHi
    · have h35b : bleInt (3 * SCALE) (5 * valHi) = true := by rw [bleInt_eq]; exact decide_eq_true h35
      simp only [h35b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      set diffNum : ℤ :=
        386 * (logDen : ℤ) * valHi - (100 * (logNum : ℤ) - 115 * (logDen : ℤ)) * SCALE
      by_cases hd0 : diffNum ≤ 0
      · have hdb : bleInt diffNum 0 = true := by rw [bleInt_eq]; exact decide_eq_true hd0
        simp only [hdb, ↓reduceIte] at h
        exact absurd h Bool.false_ne_true
      · have hd_pos : 0 < diffNum := not_le.mp hd0
        have hdb : bleInt diffNum 0 = false := by rw [bleInt_eq]; exact decide_eq_false hd0
        simp only [hdb, Bool.false_eq_true, ↓reduceIte] at h
        have hexp_s := expPosLo20_sound minNum (mul_pos two_pos hmd_pos)
        generalize expPosLo20 minNum (2 * minDen) = me at hexp_s h
        rcases me with ⟨m, e⟩
        rcases hexp_s with ⟨hm_pos, hexp_le⟩
        have hm_nle : bleInt m 0 = false := by rw [bleInt_eq]; exact decide_eq_false (not_le.mpr hm_pos)
        simp only [hm_nle, Bool.false_eq_true, ↓reduceIte] at h
        have hrhs_pos : 0 < 5 * diffNum * m := mul_pos (mul_pos (by norm_num) hd_pos) hm_pos
        have hcross := cross_pow10_le hrhs_pos h
        have hv_nn : 0 ≤ valHi := by
          have h0 : 0 ≤ 5 * valHi := le_trans (mul_nonneg (by decide) SCALE_pos.le) h35
          linarith
        refine ⟨hv_nn, ?_⟩
        unfold betaZeroBoundReal
        apply max_le
        · rw [div_le_div_iff₀ (by norm_num) SCALE_real_pos]
          have : ((3 * SCALE : ℤ) : ℝ) ≤ ((5 * valHi : ℤ) : ℝ) := Int.cast_le.mpr h35
          push_cast at this; linarith
        · have hldR : (0 : ℝ) < (logDen : ℝ) := Nat.cast_pos.mpr hld_pos
          have hmdR : (0 : ℝ) < (minDen : ℝ) := Nat.cast_pos.mpr hmd_pos
          have hmPow_pos : (0 : ℝ) < (m : ℝ) * (10 : ℝ) ^ e :=
            mul_pos (by exact_mod_cast hm_pos) (zpow_pos (by norm_num) e)
          have hexp_eq : (minNum : ℝ) / ((2 * minDen : ℕ) : ℝ) = ((minNum : ℝ) / (minDen : ℝ)) / 2 := by
            push_cast; field_simp [hmdR.ne']
          rw [hexp_eq] at hexp_le
          have hinv_exp : Real.exp (-((minNum : ℝ) / (minDen : ℝ)) / 2) ≤ ((m : ℝ) * (10 : ℝ) ^ e)⁻¹ := by
            rw [show -((minNum : ℝ) / (minDen : ℝ)) / 2 = -(((minNum : ℝ) / (minDen : ℝ)) / 2) by ring,
              Real.exp_neg]
            exact inv_anti₀ hmPow_pos hexp_le
          have hdiff_eq : (diffNum : ℝ) / (386 * (logDen : ℝ) * (SCALE : ℝ)) =
              (valHi : ℝ) / (SCALE : ℝ) - ((50 / 193 : ℝ) * ((logNum : ℝ) / (logDen : ℝ)) - 115 / 386) := by
            dsimp [diffNum]; push_cast; field_simp [hldR.ne', SCALE_real_pos.ne']; ring
          have h35_le : (3 / 5 : ℝ) * ((m : ℝ) * (10 : ℝ) ^ e)⁻¹ ≤
              (diffNum : ℝ) / (386 * (logDen : ℝ) * (SCALE : ℝ)) := by
            rw [← div_eq_mul_inv, div_div,
              div_le_div_iff₀ (mul_pos (by norm_num) hmPow_pos) (mul_pos (mul_pos (by norm_num) hldR) SCALE_real_pos)]
            have hcrossR : (1158 : ℝ) * (logDen : ℝ) * (SCALE : ℝ) ≤
                5 * (diffNum : ℝ) * ((m : ℝ) * (10 : ℝ) ^ e) := by
              push_cast at hcross; linarith
            linarith
          linarith
    · simp only [bleInt_eq, decide_eq_false h35, Bool.not_false, ↓reduceIte] at h
      exact absurd h Bool.false_ne_true

theorem checkQPrimBase_sound {pPower j stepInv : ℕ} {valHi : ℤ}
    (hpPow : pPower = 1 ∨ pPower = 2)
    (h : checkQPrimBase pPower j stepInv valHi = true) :
    0 ≤ valHi ∧ 0 < stepInv ∧ 2 ≤ j ∧
    qPrimBaseReal pPower (binLo stepInv j) (binHi stepInv j) ≤ (valHi : ℝ) / (SCALE : ℝ) := by
  unfold checkQPrimBase at h
  by_cases hbad : stepInv = 0 ∨ j < 2 ∨ valHi < 0
  · have hbb : (stepInv == 0 || decide (j < 2) || bltInt valHi 0) = true := by
      rcases hbad with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [bltInt_eq, h3]
    simp only [hbb, ↓reduceIte] at h
    exact absurd h Bool.false_ne_true
  · push Not at hbad
    rcases hbad with ⟨hsi_ne, hj2, hv_nn⟩
    have hsi_pos : 0 < stepInv := Nat.pos_of_ne_zero hsi_ne
    have hbb : (stepInv == 0 || decide (j < 2) || bltInt valHi 0) = false := by
      simp [beq_false_of_ne hsi_ne, show ¬ j < 2 by lia, bltInt_eq, decide_eq_false (by lia : ¬ valHi < 0)]
    simp only [hbb, Bool.false_eq_true, ↓reduceIte] at h
    set diffNum : ℤ :=
      3088 * (stepInv : ℤ) * valHi - (800 * ((pPower : ℤ) * (j : ℤ)) - 193 * (stepInv : ℤ)) * SCALE
    by_cases hd0 : diffNum ≤ 0
    · have hdb : bleInt diffNum 0 = true := by rw [bleInt_eq]; exact decide_eq_true hd0
      simp only [hdb, ↓reduceIte] at h
      exact absurd h Bool.false_ne_true
    · have hd_pos : 0 < diffNum := not_le.mp hd0
      have hdb : bleInt diffNum 0 = false := by rw [bleInt_eq]; exact decide_eq_false hd0
      simp only [hdb, Bool.false_eq_true, ↓reduceIte] at h
      have hexp_s := expPosLo20_sound (j - 1) hsi_pos
      generalize expPosLo20 (j - 1) stepInv = me at hexp_s h
      rcases me with ⟨m, e⟩
      rcases hexp_s with ⟨hm_pos, hexp_le⟩
      have hm_nle : bleInt m 0 = false := by rw [bleInt_eq]; exact decide_eq_false (not_le.mpr hm_pos)
      simp only [hm_nle, Bool.false_eq_true, ↓reduceIte] at h
      set dLo : ℤ := if bleInt 0 e then m - 1 else
        let negE := (-e).toNat; if negE > 25 then 0 else m - pow10Int negE
      by_cases hdLo0 : dLo ≤ 0
      · have hdLb : bleInt dLo 0 = true := by rw [bleInt_eq]; exact decide_eq_true hdLo0
        simp only [hdLb, ↓reduceIte] at h
        exact absurd h Bool.false_ne_true
      · have hdLo_pos : 0 < dLo := not_le.mp hdLo0
        have hdLb : bleInt dLo 0 = false := by rw [bleInt_eq]; exact decide_eq_false hdLo0
        simp only [hdLb, Bool.false_eq_true, ↓reduceIte] at h
        refine ⟨hv_nn, hsi_pos, hj2, ?_⟩
        unfold qPrimBaseReal
        apply max_le (div_nonneg (by exact_mod_cast hv_nn) SCALE_real_pos.le)
        have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi_pos
        have hlo_eq : binLo stepInv j = ((j - 1 : ℕ) : ℝ) / (stepInv : ℝ) := rfl
        have hhi_eq : binHi stepInv j = (j : ℝ) / (stepInv : ℝ) := rfl
        rw [hlo_eq, hhi_eq]
        have hsub_ge : (dLo : ℝ) * (10 : ℝ) ^ e ≤ Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)) - 1 :=
          exp_sub_one_ge_dLo hexp_le hdLo_pos
        have hmPow_pos : (0 : ℝ) < (m : ℝ) * (10 : ℝ) ^ e :=
          mul_pos (by exact_mod_cast hm_pos) (zpow_pos (by norm_num) e)
        have hdPow_pos : (0 : ℝ) < (dLo : ℝ) * (10 : ℝ) ^ e :=
          mul_pos (by exact_mod_cast hdLo_pos) (zpow_pos (by norm_num) e)
        have hdiff_eq : (diffNum : ℝ) / (3088 * (stepInv : ℝ) * (SCALE : ℝ)) =
            (valHi : ℝ) / (SCALE : ℝ) -
              ((50 / 193 : ℝ) * ((pPower : ℝ) * ((j : ℝ) / (stepInv : ℝ))) - 1 / 16) := by
          dsimp [diffNum]; push_cast; field_simp [hsiR.ne', SCALE_real_pos.ne']; ring
        have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
        set t : ℝ := ((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)
        have h1me_pos : 0 < 1 - Real.exp (-t) := by
          have h1lt : 1 < Real.exp t := by linarith
          have hlt1 : Real.exp (-t) < 1 := by rw [Real.exp_neg]; exact inv_lt_one_of_one_lt₀ h1lt
          linarith
        rcases hpPow with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte] at h
          have hrhs_pos : 0 < 5 * diffNum * dLo := mul_pos (mul_pos (by norm_num) hd_pos) hdLo_pos
          have hcross := cross_pow10_le hrhs_pos h
          have hfrac_eq : Real.exp (-((1 : ℕ) : ℝ) * t) / (1 - Real.exp (-t)) = 1 / (Real.exp t - 1) := by
            have hne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
            have hsub_ne : Real.exp t - 1 ≠ 0 := by linarith
            simp only [Nat.cast_one, neg_mul, one_mul, Real.exp_neg]
            field_simp [hne, hsub_ne]
          have hpole_le : (3 / 5 : ℝ) * (Real.exp (-((1 : ℕ) : ℝ) * t) / (1 - Real.exp (-t))) ≤
              (diffNum : ℝ) / (3088 * (stepInv : ℝ) * (SCALE : ℝ)) := by
            rw [hfrac_eq]
            have h1 := one_div_le_one_div_of_le hdPow_pos hsub_ge
            have h2 : (3 / 5 : ℝ) * (1 / ((dLo : ℝ) * (10 : ℝ) ^ e)) ≤
                (diffNum : ℝ) / (3088 * (stepInv : ℝ) * (SCALE : ℝ)) := by
              rw [div_mul_div_comm, mul_one,
                div_le_div_iff₀ (mul_pos (by norm_num) hdPow_pos) (mul_pos (mul_pos (by norm_num) hsiR) SCALE_real_pos)]
              have hcrossR : (9264 : ℝ) * (stepInv : ℝ) * (SCALE : ℝ) ≤
                  5 * (diffNum : ℝ) * ((dLo : ℝ) * (10 : ℝ) ^ e) := by
                push_cast at hcross; linarith
              linarith
            exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h2
          have : -(((1 : ℕ) : ℝ) * t) = -((1 : ℕ) : ℝ) * t := by ring
          rw [this, mul_div_assoc]; linarith
        · simp only [beq_iff_eq, OfNat.ofNat_ne_one, ↓reduceIte] at h
          have hrhs_pos : 0 < 5 * diffNum * m * dLo :=
            mul_pos (mul_pos (mul_pos (by norm_num) hd_pos) hm_pos) hdLo_pos
          have hcross := cross_pow10_le hrhs_pos h
          have hfrac_eq : Real.exp (-((2 : ℕ) : ℝ) * t) / (1 - Real.exp (-t)) =
              1 / (Real.exp t * (Real.exp t - 1)) := by
            have hne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
            have hsub_ne : Real.exp t - 1 ≠ 0 := by linarith
            have hexp2 : Real.exp (-((2 : ℕ) : ℝ) * t) = (Real.exp t)⁻¹ * (Real.exp t)⁻¹ := by
              rw [show -((2 : ℕ) : ℝ) * t = (-t) + (-t) by push_cast; ring, Real.exp_add, Real.exp_neg]
            rw [hexp2, Real.exp_neg]
            field_simp [hne, hsub_ne]
          have hprod_ge : ((m : ℝ) * (10 : ℝ) ^ e) * ((dLo : ℝ) * (10 : ℝ) ^ e) ≤
              Real.exp t * (Real.exp t - 1) :=
            mul_le_mul hexp_le hsub_ge hdPow_pos.le (Real.exp_pos t).le
          have hpole_le : (3 / 5 : ℝ) * (Real.exp (-((2 : ℕ) : ℝ) * t) / (1 - Real.exp (-t))) ≤
              (diffNum : ℝ) / (3088 * (stepInv : ℝ) * (SCALE : ℝ)) := by
            rw [hfrac_eq]
            have h1 := one_div_le_one_div_of_le (mul_pos hmPow_pos hdPow_pos) hprod_ge
            have h2 : (3 / 5 : ℝ) * (1 / (((m : ℝ) * (10 : ℝ) ^ e) * ((dLo : ℝ) * (10 : ℝ) ^ e))) ≤
                (diffNum : ℝ) / (3088 * (stepInv : ℝ) * (SCALE : ℝ)) := by
              rw [div_mul_div_comm, mul_one,
                div_le_div_iff₀ (mul_pos (by norm_num) (mul_pos hmPow_pos hdPow_pos))
                  (mul_pos (mul_pos (by norm_num) hsiR) SCALE_real_pos)]
              have hpow2 : (10 : ℝ) ^ (2 * e) = (10 : ℝ) ^ e * (10 : ℝ) ^ e := by
                rw [two_mul, zpow_add₀ h10.ne']
              have hcrossR : (9264 : ℝ) * (stepInv : ℝ) * (SCALE : ℝ) ≤
                  5 * (diffNum : ℝ) * (m : ℝ) * (dLo : ℝ) * ((10 : ℝ) ^ e * (10 : ℝ) ^ e) := by
                rw [← hpow2]; push_cast at hcross; linarith
              linarith
            exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h2
          have : -(((2 : ℕ) : ℝ) * t) = -((2 : ℕ) : ℝ) * t := by ring
          rw [this, mul_div_assoc]; linarith

theorem checkBetaZeroTabRange_sound {grid : SharedPrimeGrid} {maxK : ℕ}
    (h : checkBetaZeroTabRange grid maxK = true) :
    ∀ k ≤ maxK, 0 ≤ grid.betaZeroTab.get k ∧
      betaZeroBoundReal ((k : ℝ) / (grid.stepInv : ℝ)) ((k : ℝ) / (grid.stepInv : ℝ)) ≤
        (grid.betaZeroTab.get k : ℝ) / (SCALE : ℝ) := by
  have hgo : ∀ (rem start : ℕ), checkBetaZeroTabRange.go grid rem start = true →
      ∀ k, start ≤ k → k < start + rem →
        0 ≤ grid.betaZeroTab.get k ∧
        betaZeroBoundReal ((k : ℝ) / (grid.stepInv : ℝ)) ((k : ℝ) / (grid.stepInv : ℝ)) ≤
          (grid.betaZeroTab.get k : ℝ) / (SCALE : ℝ) := by
    intro rem
    induction rem with
    | zero => intro start _ k h1 h2; lia
    | succ r ih =>
      intro start hstep k h1 h2
      unfold checkBetaZeroTabRange.go at hstep
      simp only [Bool.and_eq_true] at hstep
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact checkBetaZeroBound_sound hstep.1
      · exact ih (start + 1) hstep.2 k (by lia) (by lia)
  intro k hk
  exact hgo (maxK + 1) 0 h k (Nat.zero_le k) (by lia)

theorem checkGridQuadBinsRange_sound {grid : SharedPrimeGrid} {maxJ : ℕ}
    (h : checkGridQuadBinsRange grid maxJ = true) :
    ∀ j, 1 ≤ j → j ≤ maxJ →
      ∃ box : PrimeBinData, grid.bins.get j = some box ∧ PrimeBinQuadValid grid.stepInv j box := by
  have hgo : ∀ (rem start : ℕ), checkGridQuadBinsRange.go grid rem start = true →
      ∀ j, start ≤ j → j < start + rem →
        ∃ box : PrimeBinData, grid.bins.get j = some box ∧ PrimeBinQuadValid grid.stepInv j box := by
    intro rem
    induction rem with
    | zero => intro start _ j h1 h2; lia
    | succ r ih =>
      intro start hstep j h1 h2
      unfold checkGridQuadBinsRange.go at hstep
      simp only [Bool.and_eq_true] at hstep
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · cases hget : grid.bins.get start with
        | none => simp [hget] at hstep
        | some box =>
          simp only [hget, Bool.and_eq_true] at hstep
          refine ⟨box, rfl, ?_⟩
          have hm1 := (checkBetaZeroBound_sound hstep.1.1.1).2
          have hm2 := (checkBetaZeroBound_sound hstep.1.1.2).2
          refine ⟨hm1, ?_, ?_, ?_⟩
          · have h1 : ((2 * start : ℕ) : ℝ) / (grid.stepInv : ℝ) = 2 * binHi grid.stepInv start := by
              unfold binHi; push_cast; ring
            have h2 : ((2 * (start - 1) : ℕ) : ℝ) / (grid.stepInv : ℝ) = 2 * binLo grid.stepInv start := by
              unfold binLo; push_cast; ring
            rwa [h1, h2] at hm2
          · intro hj2
            have hp1 : checkQPrimBase 1 start grid.stepInv box.qPrim1NoExtraHi = true := by
              have := hstep.1.2; simp [hj2] at this; exact this.1
            exact (checkQPrimBase_sound (Or.inl rfl) hp1).2.2.2
          · intro hj2
            have hp2 : checkQPrimBase 2 start grid.stepInv box.qPrim2NoExtraHi = true := by
              have := hstep.1.2; simp [hj2] at this; exact this.2
            exact (checkQPrimBase_sound (Or.inr rfl) hp2).2.2.2
      · exact ih (start + 1) hstep.2 j (by lia) (by lia)
  intro j hj1 hj2
  exact hgo maxJ 1 h j hj1 (by lia)

/-! ### `oddPrimes52` Primality, Strict Order, Completeness (`≤ 241`), and Certified `log` Bounds -/

private def isSmallPrime241 (p : ℕ) : Bool :=
  Nat.ble 2 p && (List.range 16).all fun d => Nat.blt d 2 || Nat.blt p (d * d) || (p % d != 0)

private lemma isSmallPrime241_iff {p : ℕ} (hp241 : p ≤ 241) :
    isSmallPrime241 p = true ↔ p.Prime := by
  unfold isSmallPrime241
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Nat.ble_eq, Nat.blt_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hp2, hdiv⟩
    rw [Nat.prime_def_lt']
    refine ⟨hp2, fun d hd2 hdp hd => ?_⟩
    rcases hd with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      rcases eq_or_ne k 0 with rfl | hne
      · simp at hk; lia
      · exact Nat.pos_of_ne_zero hne
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by lia
      subst hk1; simp at hk; lia
    set m := min d k
    have hm2 : 2 ≤ m := le_min hd2 hk2
    have hm_sq : m * m ≤ p := by
      have h1 : m ≤ d := min_le_left d k
      have h2 : m ≤ k := min_le_right d k
      calc m * m ≤ d * k := Nat.mul_le_mul h1 h2
        _ = p := hk.symm
    have hm16 : m < 16 := by nlinarith
    have hm_dvd : m ∣ p := by
      rcases min_cases d k with ⟨heq, _⟩ | ⟨heq, _⟩
      · dsimp only [m]; rw [heq]; exact ⟨k, hk⟩
      · dsimp only [m]; rw [heq]; exact ⟨d, by rw [mul_comm]; exact hk⟩
    have hmod0 : p % m = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
    rcases hdiv m hm16 with (hlt2 | hsq) | hne0
    · lia
    · lia
    · exact hne0 hmod0
  · intro hpr
    refine ⟨hpr.two_le, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl (Or.inl hd2)
    · by_cases hsq : p < d * d
      · exact Or.inl (Or.inr hsq)
      · right
        intro hmod0
        have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod0
        rcases hpr.eq_one_or_self_of_dvd d hdvd with h1 | hEq
        · lia
        · subst hEq; nlinarith

theorem oddPrimes52_length : oddPrimes52.length = 52 := by decide +kernel

theorem oddPrimes52_prime_and_ge3 : ∀ p ∈ oddPrimes52, p.Prime ∧ 3 ≤ p := by
  have hchk : oddPrimes52.all (fun p => Nat.ble p 241 && isSmallPrime241 p && Nat.ble 3 p) = true := by decide +kernel
  intro p hp
  have h1 := List.all_eq_true.mp hchk p hp
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  exact ⟨(isSmallPrime241_iff h1.1.1).mp h1.1.2, h1.2⟩

theorem oddPrimes52_pairwise_lt : oddPrimes52.Pairwise (· < ·) := by
  decide +kernel

theorem oddPrimes52_nodup : oddPrimes52.Nodup :=
  oddPrimes52_pairwise_lt.imp (fun h => ne_of_lt h)

theorem oddPrimes52_complete_le_241 :
    ∀ p ≤ 241, p.Prime → 3 ≤ p → p ∈ oddPrimes52 := by
  have hchk : (List.range 242).all
      (fun p => !(isSmallPrime241 p && Nat.ble 3 p) || oddPrimes52.contains p) = true := by decide +kernel
  intro p hp hpr hp3
  have h1 := List.all_eq_true.mp hchk p (List.mem_range.mpr (by lia))
  have hsp : isSmallPrime241 p = true := (isSmallPrime241_iff hp).mpr hpr
  have h3 : Nat.ble 3 p = true := Nat.ble_eq.mpr hp3
  simp only [hsp, h3, Bool.and_self, Bool.not_true, Bool.false_or, List.contains_eq_mem,
    decide_eq_true_eq] at h1
  exact h1

theorem oddPrimes52_getD_prime_ge3 {i : ℕ} (hi : i < 52) :
    (oddPrimes52.getD i 3).Prime ∧ 3 ≤ oddPrimes52.getD i 3 := by
  have hmem : oddPrimes52.getD i 3 ∈ oddPrimes52 := by
    have hlt : i < oddPrimes52.length := by rw [oddPrimes52_length]; exact hi
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  exact oddPrimes52_prime_and_ge3 _ hmem

theorem oddPrimes52_getD_strictMono {i j : ℕ} (hi : i < j) (hj : j < 52) :
    oddPrimes52.getD i 3 < oddPrimes52.getD j 3 := by
  have hi' : i < oddPrimes52.length := by rw [oddPrimes52_length]; lia
  have hj' : j < oddPrimes52.length := by rw [oddPrimes52_length]; exact hj
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
  exact List.pairwise_iff_getElem.mp oddPrimes52_pairwise_lt i j hi' hj' hi

theorem oddPrimes52_getD_inj {i j : ℕ} (hi : i < 52) (hj : j < 52) (hne : i ≠ j) :
    oddPrimes52.getD i 3 ≠ oddPrimes52.getD j 3 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_lt (oddPrimes52_getD_strictMono hlt hj)
  · exact ne_of_gt (oddPrimes52_getD_strictMono hgt hi)

private theorem checkLogOddPrimes52Aux_sound :
    ∀ (ps : List ℕ) (his : List ℤ),
      checkLogOddPrimes52Aux ps his = true →
      ps.length = his.length ∧
      ∀ i, i < ps.length →
        0 < his.getD i 0 ∧
        (ps.getD i 3 : ℝ) ≤ Real.exp ((his.getD i 0 : ℝ) / (OrdS18 : ℝ))
  | [], [], _ => ⟨rfl, fun i hi => by simp at hi⟩
  | p :: ps, hi :: his, h => by
    unfold checkLogOddPrimes52Aux at h
    by_cases hhi0 : hi ≤ 0
    · simp [bleInt_eq, hhi0] at h
    · have hhi_pos : 0 < hi := by lia
      simp only [bleInt_eq, decide_eq_false hhi0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      obtain ⟨hlen, hrec⟩ := checkLogOddPrimes52Aux_sound ps his h.2
      refine ⟨by simp [hlen], ?_⟩
      intro i hi_lt
      cases i with
      | zero =>
        simp only [List.getD_cons_zero]
        refine ⟨hhi_pos, ?_⟩
        have hs18_pos : 0 < OrdS18.toNat := by decide
        have hs18_eq : (OrdS18.toNat : ℤ) = OrdS18 := by decide
        have hhi_eq : (hi.toNat : ℤ) = hi := Int.toNat_of_nonneg hhi_pos.le
        have hexp_s := expPosLo20_sound hi.toNat hs18_pos
        generalize expPosLo20 hi.toNat OrdS18.toNat = me at hexp_s h
        rcases me with ⟨m, e⟩
        rcases hexp_s with ⟨hm_pos, hexp_le⟩
        have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
        have hle_m : (p : ℝ) ≤ (m : ℝ) * (10 : ℝ) ^ e := by
          have hok := h.1
          by_cases he0 : 0 ≤ e
          · simp only [decide_eq_true he0, ↓reduceIte, decide_eq_true_eq] at hok
            have heN : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he0
            have hR : (p : ℝ) ≤ (m : ℝ) * (10 : ℝ) ^ e.toNat := by
              have := (Int.cast_le (R := ℝ)).mpr hok; simpa [pow10Int_real] using this
            rwa [← zpow_natCast, heN] at hR
          · simp only [decide_eq_false he0, Bool.false_eq_true, ↓reduceIte] at hok
            set negE := (-e).toNat
            have hnegE : (negE : ℤ) = -e := Int.toNat_of_nonneg (by lia)
            by_cases h30 : negE > 30
            · simp [h30] at hok
            · simp only [h30, ↓reduceIte, decide_eq_true_eq] at hok
              have hR : (p : ℝ) * (10 : ℝ) ^ negE ≤ (m : ℝ) := by
                have := (Int.cast_le (R := ℝ)).mpr hok; simpa [pow10Int_real] using this
              have hpow_neg : (10 : ℝ) ^ e = ((10 : ℝ) ^ negE)⁻¹ := by
                rw [show e = -(negE : ℤ) by lia, zpow_neg, zpow_natCast]
              rw [hpow_neg, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h10 negE)]
              exact hR
        have hcast : ((hi.toNat : ℝ) / (OrdS18.toNat : ℝ)) = (hi : ℝ) / (OrdS18 : ℝ) := by
          rw [show (hi.toNat : ℝ) = (hi : ℝ) by exact_mod_cast hhi_eq,
              show (OrdS18.toNat : ℝ) = (OrdS18 : ℝ) by exact_mod_cast hs18_eq]
        rw [← hcast]
        exact hle_m.trans hexp_le
      | succ k =>
        simp only [List.getD_cons_succ]
        exact hrec k (Nat.lt_of_succ_lt_succ hi_lt)
  | [], _ :: _, h => by simp [checkLogOddPrimes52Aux] at h
  | _ :: _, [], h => by simp [checkLogOddPrimes52Aux] at h

/-- Certified `10^18`-precision upper bound on `Real.log (oddPrimes52[i])` for all `i < 52`,
    proved directly from `checkLogOddPrimes52_ok` (`by decide +kernel`). -/
theorem log_oddPrimes52_le {i : ℕ} (hi : i < 52) :
    0 < logOddPrimes52Hi18.getD i 0 ∧
    Real.log (oddPrimes52.getD i 3 : ℝ) ≤ (logOddPrimes52Hi18.getD i 0 : ℝ) / (OrdS18 : ℝ) := by
  have ⟨_, hbd⟩ := checkLogOddPrimes52Aux_sound oddPrimes52 logOddPrimes52Hi18 checkLogOddPrimes52_ok
  have hi' : i < oddPrimes52.length := by rw [oddPrimes52_length]; exact hi
  obtain ⟨hpos, hexp⟩ := hbd i hi'
  have hp_pos : (0 : ℝ) < (oddPrimes52.getD i 3 : ℝ) :=
    Nat.cast_pos.mpr (oddPrimes52_getD_prime_ge3 hi).1.pos
  exact ⟨hpos, (Real.log_le_iff_le_exp hp_pos).mpr hexp⟩

end BuchstabSwitchingK2.FiniteSlabs
