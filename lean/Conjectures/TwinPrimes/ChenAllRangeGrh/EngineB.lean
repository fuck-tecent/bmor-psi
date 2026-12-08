import Conjectures.TwinPrimes.ChenAllRangeGrh.EngineA

namespace MidZoneNatLib
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperMass ChenSections.UpperSupportProof
open SwitchedMainTermProto SwitchedFold19Proto Low25NatLibProto
open MidZoneSwarDp MidZoneBinBounds MidZoneSwCell
open scoped Classical
theorem sixLogxBoxNat8_sound {rLo64 rHi64 cHi64 lo64 hi64 uHi64 : ℕ}
    (hr16 : 1024 ≤ rLo64) (hrr : rLo64 ≤ rHi64) (hhi : 0 < hi64) (hru : rLo64 ≤ uHi64) :
    sixLogxTripleBoxUB ((rLo64 : ℝ) / 64) ((rHi64 : ℝ) / 64) ((cHi64 : ℝ) / 64)
        ((lo64 : ℝ) / 64) ((hi64 : ℝ) / 64) ((uHi64 : ℝ) / 64) ≤
      (sixLogxBoxNat8 rLo64 rHi64 cHi64 lo64 hi64 uHi64 : ℝ) / (S8 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  have hS_rel : (S12 : ℝ) = (S8 : ℝ) * 10000 := by unfold S12 S8; norm_num
  have hhi_pos : (0 : ℝ) < (hi64 : ℝ) := by exact_mod_cast hhi
  set uMin64 := max rLo64 (lo64 - cHi64)
  have huMin16 : 1024 ≤ uMin64 := hr16.trans (le_max_left _ _)
  have huMin_pos : (0 : ℝ) < (uMin64 : ℝ) := by exact_mod_cast (show 0 < uMin64 by omega)
  have huMin_eq : max ((rLo64 : ℝ) / 64) ((lo64 : ℝ) / 64 - (cHi64 : ℝ) / 64) = (uMin64 : ℝ) / 64 := by
    by_cases hlc : cHi64 ≤ lo64
    · have hsub : (lo64 : ℝ) / 64 - (cHi64 : ℝ) / 64 = ((lo64 - cHi64 : ℕ) : ℝ) / 64 := by
        rw [Nat.cast_sub hlc]; ring
      rw [hsub]; dsimp only [uMin64]
      by_cases hm : rLo64 ≤ lo64 - cHi64
      · have hmR : (rLo64 : ℝ) / 64 ≤ ((lo64 - cHi64 : ℕ) : ℝ) / 64 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hm) (by norm_num)
        rw [max_eq_right hmR, Nat.max_eq_right hm]
      · have hmN : lo64 - cHi64 ≤ rLo64 := by omega
        have hmR : ((lo64 - cHi64 : ℕ) : ℝ) / 64 ≤ (rLo64 : ℝ) / 64 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hmN) (by norm_num)
        rw [max_eq_left hmR, Nat.max_eq_left hmN]
    · have h0 : lo64 - cHi64 = 0 := by omega
      have hneg : (lo64 : ℝ) / 64 - (cHi64 : ℝ) / 64 ≤ (rLo64 : ℝ) / 64 := by
        have h1 : (lo64 : ℝ) ≤ (cHi64 : ℝ) := by exact_mod_cast (show lo64 ≤ cHi64 by omega)
        have h2 : (0 : ℝ) ≤ (rLo64 : ℝ) := Nat.cast_nonneg rLo64
        linarith
      dsimp only [uMin64]; rw [h0, Nat.max_zero, max_eq_left hneg]
  unfold sixLogxBoxNat8 sixLogxTripleBoxUB
  rw [ite_eq_right (by omega : ¬ (uHi64 < rLo64))]
  dsimp only
  rw [huMin_eq]

  have hmain : 1 + ((cHi64 : ℝ) / 64) / ((uMin64 : ℝ) / 64) ≤
      ((S12 + divCeil (cHi64 * S12) uMin64 : ℕ) : ℝ) / (S12 : ℝ) := by
    rw [Nat.cast_add, add_div, div_self hS12.ne']
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := cHi64 * S12) (b := uMin64) (by omega)) hS12.le
    refine add_le_add le_rfl ((le_of_eq ?_).trans hc)
    push_cast; field_simp [huMin_pos.ne', hS12.ne']
  obtain ⟨hpRem, hqRem⟩ := pqRemMid12_sound huMin16
  have hremP : 6 * ((hi64 : ℝ) / 64) * (P_rem_ub ((uMin64 : ℝ) / 64) * max 0 (1 - ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64))) ≤
      ((if uMin64 < hi64 then divCeil (6 * pRemMid12 uMin64 * (hi64 - uMin64)) 64 else 0 : ℕ) : ℝ) / (S12 : ℝ) := by
    by_cases hlt : uMin64 < hi64
    · rw [ite_eq_left hlt]
      have h1m : max 0 (1 - ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) = ((hi64 - uMin64 : ℕ) : ℝ) / (hi64 : ℝ) := by
        have hnn : 0 ≤ 1 - ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64) := by
          have : (uMin64 : ℝ) ≤ (hi64 : ℝ) := by exact_mod_cast hlt.le
          rw [sub_nonneg, div_le_one (by positivity)]; linarith
        rw [max_eq_right hnn, Nat.cast_sub hlt.le]; field_simp [hhi_pos.ne']
      rw [h1m]
      have h1 : 6 * ((hi64 : ℝ) / 64) * (P_rem_ub ((uMin64 : ℝ) / 64) * (((hi64 - uMin64 : ℕ) : ℝ) / (hi64 : ℝ))) =
          P_rem_ub ((uMin64 : ℝ) / 64) * (6 * ((hi64 - uMin64 : ℕ) : ℝ) / 64) := by field_simp [hhi_pos.ne']
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_right hpRem (by positivity : (0 : ℝ) ≤ 6 * ((hi64 - uMin64 : ℕ) : ℝ) / 64)
      refine h2.trans ?_
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 6 * pRemMid12 uMin64 * (hi64 - uMin64)) (b := 64) (by decide)) hS12.le
      refine (le_of_eq ?_).trans hc; push_cast; ring
    · rw [ite_eq_right hlt]
      have hge : (hi64 : ℝ) ≤ (uMin64 : ℝ) := by exact_mod_cast (show hi64 ≤ uMin64 by omega)
      have h0 : max 0 (1 - ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) = 0 :=
        max_eq_left (by rw [sub_nonpos, one_le_div (by positivity)]; linarith)
      rw [h0, mul_zero, mul_zero, Nat.cast_zero, zero_div]
  have hremQ : 6 * ((hi64 : ℝ) / 64) * (Q_rem_ub ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) ≤
      ((6 * qRemMid12 uMin64 : ℕ) : ℝ) / (S12 : ℝ) := by
    have hrew : 6 * ((hi64 : ℝ) / 64) * (Q_rem_ub ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) =
        6 * Q_rem_ub ((uMin64 : ℝ) / 64) := by field_simp [hhi_pos.ne']
    rw [hrew, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hqRem (by norm_num)
  have hsub : (((6 * lo64 * twinPrefixBoxNat12 rLo64 rHi64 uMin64 uHi64 hi64) / 64 : ℕ) : ℝ) / (S12 : ℝ) ≤
      6 * ((lo64 : ℝ) / 64) * twinPrefixBoxLB ((rLo64 : ℝ) / 64) ((rHi64 : ℝ) / 64) ((uMin64 : ℝ) / 64) ((uHi64 : ℝ) / 64) ((hi64 : ℝ) / 64) := by
    have hf := div_le_div_of_nonneg_right (divFloor_sound (a := 6 * lo64 * twinPrefixBoxNat12 rLo64 rHi64 uMin64 uHi64 hi64) (b := 64) (by decide)) hS12.le
    refine hf.trans ?_
    have hp := twinPrefixBoxNat12_sound (uMin64 := uMin64) (uHi64 := uHi64) hr16 hrr hhi
    have hm := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 6 * ((lo64 : ℝ) / 64))
    refine (le_of_eq ?_).trans hm; push_cast; ring
  set main12 := S12 + divCeil (cHi64 * S12) uMin64
  set remP12 := if uMin64 < hi64 then divCeil (6 * pRemMid12 uMin64 * (hi64 - uMin64)) 64 else 0
  set remQ12 := 6 * qRemMid12 uMin64
  set sub12 := (6 * lo64 * twinPrefixBoxNat12 rLo64 rHi64 uMin64 uHi64 hi64) / 64
  have htot12 : (1 + ((cHi64 : ℝ) / 64) / ((uMin64 : ℝ) / 64)) +
        6 * ((hi64 : ℝ) / 64) * (P_rem_ub ((uMin64 : ℝ) / 64) * max 0 (1 - ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) +
          Q_rem_ub ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) -
        6 * ((lo64 : ℝ) / 64) * twinPrefixBoxLB ((rLo64 : ℝ) / 64) ((rHi64 : ℝ) / 64) ((uMin64 : ℝ) / 64) ((uHi64 : ℝ) / 64) ((hi64 : ℝ) / 64) ≤
      ((main12 + remP12 + remQ12 - sub12 : ℕ) : ℝ) / (S12 : ℝ) := by
    have hdist : 6 * ((hi64 : ℝ) / 64) * (P_rem_ub ((uMin64 : ℝ) / 64) * max 0 (1 - ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) +
          Q_rem_ub ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) =
        6 * ((hi64 : ℝ) / 64) * (P_rem_ub ((uMin64 : ℝ) / 64) * max 0 (1 - ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64))) +
        6 * ((hi64 : ℝ) / 64) * (Q_rem_ub ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) := by ring
    rw [hdist]
    have hsub_cast : ((main12 + remP12 + remQ12 : ℕ) : ℝ) - (sub12 : ℝ) ≤ ((main12 + remP12 + remQ12 - sub12 : ℕ) : ℝ) := by
      by_cases hle : sub12 ≤ main12 + remP12 + remQ12
      · rw [Nat.cast_sub hle]
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
        have : ((main12 + remP12 + remQ12 : ℕ) : ℝ) ≤ (sub12 : ℝ) := by exact_mod_cast (show main12 + remP12 + remQ12 ≤ sub12 by omega)
        linarith
    have hdiv_sub : ((main12 : ℝ) + (remP12 : ℝ) + (remQ12 : ℝ) - (sub12 : ℝ)) / (S12 : ℝ) ≤
        ((main12 + remP12 + remQ12 - sub12 : ℕ) : ℝ) / (S12 : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hS12.le
      push_cast at hsub_cast; exact hsub_cast
    have hadd_div : ((main12 : ℝ) + (remP12 : ℝ) + (remQ12 : ℝ) - (sub12 : ℝ)) / (S12 : ℝ) =
        (main12 : ℝ) / (S12 : ℝ) + (remP12 : ℝ) / (S12 : ℝ) + (remQ12 : ℝ) / (S12 : ℝ) - (sub12 : ℝ) / (S12 : ℝ) := by ring
    linarith
  have hceil8 : ((main12 + remP12 + remQ12 - sub12 : ℕ) : ℝ) / (S12 : ℝ) ≤
      (divCeil (main12 + remP12 + remQ12 - sub12) 10000 : ℝ) / (S8 : ℝ) := by
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := main12 + remP12 + remQ12 - sub12) (b := 10000) (by decide)) hS8.le
    refine (le_of_eq ?_).trans hc; rw [hS_rel]; ring
  exact max_le (by positivity) (htot12.trans hceil8)
theorem sixLogxFullNat8_sound {cHi64 uMin64 hi64 : ℕ}
    (hu16 : 1024 ≤ uMin64) (huhi : uMin64 ≤ hi64) :
    (1 + ((cHi64 : ℝ) / 64) / ((uMin64 : ℝ) / 64)) +
      6 * ((hi64 : ℝ) / 64) * (P_rem_ub ((uMin64 : ℝ) / 64) * (1 - ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) +
        Q_rem_ub ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) ≤
      (sixLogxFullNat8 cHi64 uMin64 hi64 : ℝ) / (S8 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  have hS_rel : (S12 : ℝ) = (S8 : ℝ) * 10000 := by unfold S12 S8; norm_num
  have huMin_pos : (0 : ℝ) < (uMin64 : ℝ) := by exact_mod_cast (show 0 < uMin64 by omega)
  have hhi_pos : (0 : ℝ) < (hi64 : ℝ) := by exact_mod_cast (show 0 < hi64 by omega)
  have hmain : 1 + ((cHi64 : ℝ) / 64) / ((uMin64 : ℝ) / 64) ≤
      ((S12 + divCeil (cHi64 * S12) uMin64 : ℕ) : ℝ) / (S12 : ℝ) := by
    rw [Nat.cast_add, add_div, div_self hS12.ne']
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := cHi64 * S12) (b := uMin64) (by omega)) hS12.le
    refine add_le_add le_rfl ((le_of_eq ?_).trans hc)
    push_cast; field_simp [huMin_pos.ne', hS12.ne']
  obtain ⟨hpRem, hqRem⟩ := pqRemMid12_sound hu16
  have hremP : 6 * ((hi64 : ℝ) / 64) * (P_rem_ub ((uMin64 : ℝ) / 64) * (1 - ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64))) ≤
      ((if uMin64 < hi64 then divCeil (6 * pRemMid12 uMin64 * (hi64 - uMin64)) 64 else 0 : ℕ) : ℝ) / (S12 : ℝ) := by
    by_cases hlt : uMin64 < hi64
    · rw [ite_eq_left hlt]
      have h1m : 1 - ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64) = ((hi64 - uMin64 : ℕ) : ℝ) / (hi64 : ℝ) := by
        rw [Nat.cast_sub hlt.le]; field_simp [hhi_pos.ne']
      rw [h1m]
      have h1 : 6 * ((hi64 : ℝ) / 64) * (P_rem_ub ((uMin64 : ℝ) / 64) * (((hi64 - uMin64 : ℕ) : ℝ) / (hi64 : ℝ))) =
          P_rem_ub ((uMin64 : ℝ) / 64) * (6 * ((hi64 - uMin64 : ℕ) : ℝ) / 64) := by field_simp [hhi_pos.ne']
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_right hpRem (by positivity : (0 : ℝ) ≤ 6 * ((hi64 - uMin64 : ℕ) : ℝ) / 64)
      refine h2.trans ?_
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 6 * pRemMid12 uMin64 * (hi64 - uMin64)) (b := 64) (by decide)) hS12.le
      refine (le_of_eq ?_).trans hc; push_cast; ring
    · rw [ite_eq_right hlt]
      have heq : uMin64 = hi64 := by omega
      subst heq; rw [div_self (by positivity), sub_self, mul_zero, mul_zero, Nat.cast_zero, zero_div]
  have hremQ : 6 * ((hi64 : ℝ) / 64) * (Q_rem_ub ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) ≤
      ((6 * qRemMid12 uMin64 : ℕ) : ℝ) / (S12 : ℝ) := by
    have hrew : 6 * ((hi64 : ℝ) / 64) * (Q_rem_ub ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) =
        6 * Q_rem_ub ((uMin64 : ℝ) / 64) := by field_simp [hhi_pos.ne']
    rw [hrew, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hqRem (by norm_num)
  unfold sixLogxFullNat8; dsimp only
  set main12 := S12 + divCeil (cHi64 * S12) uMin64
  set remP12 := if uMin64 < hi64 then divCeil (6 * pRemMid12 uMin64 * (hi64 - uMin64)) 64 else 0
  set remQ12 := 6 * qRemMid12 uMin64
  have hdist : 6 * ((hi64 : ℝ) / 64) * (P_rem_ub ((uMin64 : ℝ) / 64) * (1 - ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) +
        Q_rem_ub ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) =
      6 * ((hi64 : ℝ) / 64) * (P_rem_ub ((uMin64 : ℝ) / 64) * (1 - ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64))) +
      6 * ((hi64 : ℝ) / 64) * (Q_rem_ub ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) := by ring
  have hsum12 : (1 + ((cHi64 : ℝ) / 64) / ((uMin64 : ℝ) / 64)) +
      6 * ((hi64 : ℝ) / 64) * (P_rem_ub ((uMin64 : ℝ) / 64) * (1 - ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) +
        Q_rem_ub ((uMin64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) ≤
      ((main12 + remP12 + remQ12 : ℕ) : ℝ) / (S12 : ℝ) := by
    rw [hdist, Nat.cast_add, Nat.cast_add, add_div, add_div]; linarith
  have hceil8 : ((main12 + remP12 + remQ12 : ℕ) : ℝ) / (S12 : ℝ) ≤
      (divCeil (main12 + remP12 + remQ12) 10000 : ℝ) / (S8 : ℝ) := by
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := main12 + remP12 + remQ12) (b := 10000) (by decide)) hS8.le
    refine (le_of_eq ?_).trans hc; rw [hS_rel]; ring
  exact hsum12.trans hceil8
def twinPrefixBoxPreNat12 (rLo64 rHi64 pkA pkB qkA qkB uMin64 uHi64 hi64 : ℕ) : ℕ :=
  if uHi64 < rLo64 ∨ uHi64 < uMin64 ∨ hi64 < uHi64 ∨ rLo64 + 191 < uHi64 then 0
  else
    let e1 := expLB64 (uHi64 - rLo64)
    let e2 := expUB64 (uMin64 - rHi64)
    let plain := min (cubicLB12 pkA pkB e1) (cubicLB12 pkA pkB e2)
    let logged := min (cubicLB12 qkA qkB e1) (cubicLB12 qkA qkB e2)
    let t1 := (plain * (hi64 - uHi64)) / hi64
    let t2 := (logged * 64) / hi64
    t1 + t2
def sixLogxBoxPreNat8 (rLo64 rHi64 pkA pkB qkA qkB cHi64 lo64 hi64 uHi64 : ℕ) : ℕ :=
  if uHi64 < rLo64 then 0
  else
    let uMin64 := max rLo64 (lo64 - cHi64)
    let main12 := S12 + divCeil (cHi64 * S12) uMin64
    let pRem := pRemMid12 uMin64
    let qRem := qRemMid12 uMin64
    let remP12 := if uMin64 < hi64 then divCeil (6 * pRem * (hi64 - uMin64)) 64 else 0
    let remQ12 := 6 * qRem
    let pref12 := twinPrefixBoxPreNat12 rLo64 rHi64 pkA pkB qkA qkB uMin64 uHi64 hi64
    let sub12 := (6 * lo64 * pref12) / 64
    divCeil (main12 + remP12 + remQ12 - sub12) 10000
theorem sixLogxBoxPreNat8_eq (rLo64 rHi64 cHi64 lo64 hi64 uHi64 : ℕ) :
    sixLogxBoxPreNat8 rLo64 rHi64 (normPkLoBoxNat12 rLo64 rHi64) (normPkHi2BoxNat12 rLo64)
      (normQkLo1BoxNat12 rLo64) (normQkHi2BoxNat12 rLo64) cHi64 lo64 hi64 uHi64 =
    sixLogxBoxNat8 rLo64 rHi64 cHi64 lo64 hi64 uHi64 := rfl
end MidZoneNatLib
namespace MidZoneStreamCheck
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof ChenSections.UpperMass
open SwitchedMainTermProto SwitchedFold19Proto SwitchedCertCoreProto
open Low25NatLibProto MidZoneSwarDp MidZoneSwarSound MidZoneBinBounds MidZoneNatLib
open scoped Classical
theorem cut_72_eq : CellSpec.cut 72 = 90 := by
  rw [SmallArithmetic.gridCut_eq (k := 72) (by decide) (by decide)]
  decide +kernel
noncomputable def primeDensityPos (p : ℕ) : ℝ := if 2 < p then primeDensity p else 0
noncomputable def g_q1Pos (p : ℕ) : ℝ := if 2 < p then g_q1 p else 0
theorem primeDensityPos_nonneg (p : ℕ) : 0 ≤ primeDensityPos p := by
  unfold primeDensityPos
  split_ifs with h
  · unfold primeDensity
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast h
    exact div_nonneg zero_le_one (by linarith)
  · exact le_rfl
theorem g_q1Pos_nonneg (p : ℕ) : 0 ≤ g_q1Pos p := by
  unfold g_q1Pos
  split_ifs with h
  · unfold g_q1
    have hp : (2 : ℝ) < (p : ℝ) := by exact_mod_cast h
    exact div_nonneg (by positivity) (by linarith)
  · exact le_rfl
theorem sieveProduct_congr_g {g1 g2 : ℕ → ℝ} :
    ∀ (ps : List ℕ), (∀ p ∈ ps, g1 p = g2 p) → sieveProduct g1 ps = sieveProduct g2 ps := by
  intro ps; induction ps with
  | nil => intro _; rfl
  | cons p rest ih =>
    intro h; simp only [sieveProduct, h p List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
theorem gapColumn_congr_g (deg : ℕ → ℕ) {g1 g2 : ℕ → ℝ} (K : ℕ) :
    ∀ (ps : List ℕ) (st : Option (Bool × ℕ)),
      (∀ p ∈ ps, g1 p = g2 p) → gapColumn deg g1 K ps st = gapColumn deg g2 K ps st := by
  intro ps; induction ps with
  | nil => intro st _; cases st <;> rfl
  | cons p rest ih =>
    intro st h
    have hp := h p List.mem_cons_self
    have hr := fun q hq => h q (List.mem_cons_of_mem _ hq)
    cases st with
    | none => simp only [gapColumn, hp, ih none hr]
    | some us =>
      rcases us with ⟨u, s⟩
      simp only [gapColumn, hp, ih _ hr]
private theorem wordWeight_congr_g {g1 g2 : ℕ → ℝ} {w : List ℕ}
    (h : ∀ p ∈ w, g1 p = g2 p) : wordWeight g1 w = wordWeight g2 w := by
  unfold wordWeight; rw [List.map_congr_left h]
theorem tailMD_congr_g (deg : ℕ → ℕ) (K : ℕ) {g1 g2 : ℕ → ℝ}
    (Φ Ψ : Bool → ℕ → ℝ) (u : Bool) (s : List ℕ) (ws : List (List ℕ))
    (h : ∀ w ∈ ws, ∀ p ∈ w, g1 p = g2 p) :
    tailMassSum deg K g1 Φ u s ws = tailMassSum deg K g2 Φ u s ws ∧
    tailLogSum deg K g1 Φ Ψ u s ws = tailLogSum deg K g2 Φ Ψ u s ws := by
  unfold tailMassSum tailLogSum
  constructor <;> congr 1 <;> refine List.map_congr_left fun w hw => ?_
  · rw [wordWeight_congr_g (h w hw)]
  · rw [wordWeight_congr_g (h w hw)]
private theorem sublistWeightSum_congr_g {g1 g2 : ℕ → ℝ} :
    ∀ (Bs : List ℕ) (r : ℕ), (∀ p ∈ Bs, g1 p = g2 p) → sublistWeightSum g1 Bs r = sublistWeightSum g2 Bs r := by
  intro Bs; induction Bs with
  | nil => intro r _; cases r <;> rfl
  | cons p rest ih =>
    intro r h
    cases r with
    | zero => rfl
    | succ m =>
      simp only [sublistWeightSum, h p List.mem_cons_self,
        ih (m + 1) (fun q hq => h q (List.mem_cons_of_mem _ hq)),
        ih m (fun q hq => h q (List.mem_cons_of_mem _ hq))]
theorem gapBinSound_congr_g {deg : ℕ → ℕ} {g1 g2 : ℕ → ℝ} {K : ℕ} {sp : SwarGapSpec} {Bs : List ℕ}
    (hc : ∀ p ∈ Bs, g1 p = g2 p) (h : GapBinSound deg g1 K sp Bs) :
    GapBinSound deg g2 K sp Bs := by
  have hsp := sieveProduct_congr_g Bs hc
  refine ⟨fun p hp => by rw [← hc p hp]; exact h.1 p hp, h.2.1,
    fun r hr => by rw [← sublistWeightSum_congr_g Bs r hc, ← hsp]; exact h.2.2.1 r hr,
    fun k hk => by
      have hsum : (∑ r ∈ Finset.Ico (sp.rCap + 1) (k / sp.j + 2), sublistWeightSum g2 Bs r / sieveProduct g2 Bs) =
          ∑ r ∈ Finset.Ico (sp.rCap + 1) (k / sp.j + 2), sublistWeightSum g1 Bs r / sieveProduct g1 Bs :=
        Finset.sum_congr rfl fun r _ => by rw [sublistWeightSum_congr_g Bs r hc, hsp]
      rw [hsum]; exact h.2.2.2 k hk⟩
theorem mdBinSound_congr_g {deg : ℕ → ℕ} {g1 g2 : ℕ → ℝ} {E : ℝ} {K : ℕ} {sp : SwarMDSpec} {Bs : List ℕ}
    (hc : ∀ p ∈ Bs, g1 p = g2 p) (h : MDBinSound deg g1 E K sp Bs) :
    MDBinSound deg g2 E K sp Bs := by
  refine ⟨h.1, fun r hr => by rw [← sublistWeightSum_congr_g Bs r hc]; exact h.2.1 r hr,
    fun k hk => by
      have hsum : (∑ r ∈ Finset.Ico (sp.rCap + 1) (k / sp.j + 1), sublistWeightSum g2 Bs r / E ^ (r * sp.j)) =
          ∑ r ∈ Finset.Ico (sp.rCap + 1) (k / sp.j + 1), sublistWeightSum g1 Bs r / E ^ (r * sp.j) :=
        Finset.sum_congr rfl fun r _ => by rw [sublistWeightSum_congr_g Bs r hc]
      rw [hsum]; exact h.2.2 k hk⟩
noncomputable def exactDeg (step16 p : ℕ) : ℕ :=
  Nat.ceil (Real.log (p : ℝ) / ((step16 : ℝ) / 16))
theorem exactDeg_mono {step16 a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    exactDeg step16 a ≤ exactDeg step16 b := by
  unfold exactDeg
  exact Nat.ceil_mono (div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)) (by positivity))
theorem sievePrimes_pairwise_gt (z : ℕ) :
    (sievePrimes z).Pairwise (· > ·) := by
  unfold sievePrimes
  rw [List.pairwise_reverse]
  have hr : (List.range (z + 1)).Pairwise (· < ·) := List.pairwise_lt_range
  exact hr.filter _
theorem exactDeg_sievePrimes_anti (step16 z : ℕ) :
    ((sievePrimes z).map (exactDeg step16)).Pairwise (· ≥ ·) := by
  rw [List.pairwise_map]
  refine (sievePrimes_pairwise_gt z).imp_of_mem fun {a b} ha hb hab => ?_
  have hb_pos : 0 < b := (mem_sievePrimes.mp hb).2.pos
  exact exactDeg_mono hb_pos (Nat.le_of_lt hab)
theorem exactDeg_log_le {step16 p : ℕ} (hstep : 0 < step16) :
    Real.log (p : ℝ) ≤ (exactDeg step16 p : ℝ) * ((step16 : ℝ) / 16) := by
  have hpos : (0 : ℝ) < (step16 : ℝ) / 16 := by
    have : (0 : ℝ) < (step16 : ℝ) := by exact_mod_cast hstep
    linarith
  exact (div_le_iff₀ hpos).mp (Nat.le_ceil _)
theorem exactDeg_eq_of_subcut {step16 j kA kB p : ℕ}
    (hstep : 0 < step16) (hj : 0 < j)
    (hA_ge : (j - 1) * step16 ≤ kA) (hB_le : kB ≤ j * step16)
    (hpA : CellSpec.cut kA < p) (hpB : p ≤ CellSpec.cut kB) :
    exactDeg step16 p = j := by
  have hstepR : (0 : ℝ) < (step16 : ℝ) / 16 := by
    have : (0 : ℝ) < (step16 : ℝ) := by exact_mod_cast hstep
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlo_exp : Real.exp ((kA : ℝ) / 16) < (p : ℝ) := by
    have hfl : Real.exp ((kA : ℝ) / 16) < ((CellSpec.cut kA + 1 : ℕ) : ℝ) := by
      unfold CellSpec.cut; push_cast; exact Nat.lt_floor_add_one _
    have hp1 : ((CellSpec.cut kA + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpA
    linarith
  have hhi_exp : (p : ℝ) ≤ Real.exp ((kB : ℝ) / 16) := by
    have hfl : (CellSpec.cut kB : ℝ) ≤ Real.exp ((kB : ℝ) / 16) := by
      unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le
    exact (by exact_mod_cast hpB : (p : ℝ) ≤ (CellSpec.cut kB : ℝ)).trans hfl
  have hlog_gt : ((j - 1 : ℕ) : ℝ) < Real.log (p : ℝ) / ((step16 : ℝ) / 16) := by
    rw [lt_div_iff₀ hstepR]
    have h1 : ((j - 1 : ℕ) : ℝ) * ((step16 : ℝ) / 16) ≤ (kA : ℝ) / 16 := by
      have hnat : (((j - 1) * step16 : ℕ) : ℝ) ≤ (kA : ℝ) := by exact_mod_cast hA_ge
      rw [Nat.cast_mul] at hnat
      linarith
    have h2 : (kA : ℝ) / 16 < Real.log (p : ℝ) := (Real.lt_log_iff_exp_lt hp_pos).mpr hlo_exp
    linarith
  have hlog_le : Real.log (p : ℝ) / ((step16 : ℝ) / 16) ≤ (j : ℝ) := by
    rw [div_le_iff₀ hstepR]
    have h1 : Real.log (p : ℝ) ≤ (kB : ℝ) / 16 := (Real.log_le_iff_le_exp hp_pos).mpr hhi_exp
    have h2 : (kB : ℝ) / 16 ≤ (j : ℝ) * ((step16 : ℝ) / 16) := by
      have : (kB : ℝ) ≤ ((j * step16 : ℕ) : ℝ) := by exact_mod_cast hB_le
      push_cast at this; linarith
    linarith
  have hce_le : exactDeg step16 p ≤ j := Nat.ceil_le.mpr hlog_le
  have hce_gt : j - 1 < exactDeg step16 p := by
    by_contra hle
    have h1 : exactDeg step16 p ≤ j - 1 := by omega
    have h2 : Real.log (p : ℝ) / ((step16 : ℝ) / 16) ≤ ((j - 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast h1)
    linarith
  omega
theorem exactDeg_le_of_le_cut {step16 j p : ℕ}
    (hstep : 0 < step16) (hp0 : 0 < p) (hp : p ≤ CellSpec.cut (j * step16)) :
    exactDeg step16 p ≤ j := by
  have hstepR : (0 : ℝ) < (step16 : ℝ) / 16 := by
    have : (0 : ℝ) < (step16 : ℝ) := by exact_mod_cast hstep
    linarith
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hfl : (CellSpec.cut (j * step16) : ℝ) ≤ Real.exp (((j * step16 : ℕ) : ℝ) / 16) := by
    unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le
  have hlog : Real.log (p : ℝ) ≤ (j : ℝ) * ((step16 : ℝ) / 16) := by
    have h1 := (Real.log_le_iff_le_exp hpR).mpr ((by exact_mod_cast hp : (p : ℝ) ≤ _).trans hfl)
    push_cast at h1; linarith
  exact Nat.ceil_le.mpr ((div_le_iff₀ hstepR).mpr hlog)
theorem checkSingleDeg_sound {step16 p j : ℕ} (h : checkSingleDeg step16 p j = true) :
    exactDeg step16 p = j := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  simp only [checkSingleDeg, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hstep, hp2⟩, hj1⟩, hlo⟩, hhi⟩ := h
  have hstepR : (0 : ℝ) < (step16 : ℝ) / 16 := by
    have : (0 : ℝ) < (step16 : ℝ) := by exact_mod_cast hstep
    linarith
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hloR : (1 : ℝ) < (p : ℝ) * Real.exp (-(((j - 1 : ℕ) : ℝ) * ((step16 : ℝ) / 16))) := by
    have h1 : (S12 : ℝ) < (p : ℝ) * (expLB64 (4 * (j - 1) * step16) : ℝ) := by exact_mod_cast hlo
    have h2 : (1 : ℝ) < (p : ℝ) * ((expLB64 (4 * (j - 1) * step16) : ℝ) / (S12 : ℝ)) := by
      rw [← mul_div_assoc, one_lt_div hS12]; exact h1
    have hlb := expLB64_sound (4 * (j - 1) * step16)
    have harg : -((4 * (j - 1) * step16 : ℕ) : ℝ) / 64 = -(((j - 1 : ℕ) : ℝ) * ((step16 : ℝ) / 16)) := by
      push_cast; ring
    rw [harg] at hlb
    exact h2.trans_le (mul_le_mul_of_nonneg_left hlb hpR.le)
  have hhiR : (p : ℝ) * Real.exp (-((j : ℝ) * ((step16 : ℝ) / 16))) ≤ 1 := by
    have h1 : (p : ℝ) * (expUB64 (4 * j * step16) : ℝ) ≤ (S12 : ℝ) := by exact_mod_cast hhi
    have h2 : (p : ℝ) * ((expUB64 (4 * j * step16) : ℝ) / (S12 : ℝ)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hS12]; exact h1
    have hub := expUB64_sound (4 * j * step16)
    have harg : -((4 * j * step16 : ℕ) : ℝ) / 64 = -((j : ℝ) * ((step16 : ℝ) / 16)) := by
      push_cast; ring
    rw [harg] at hub
    exact (mul_le_mul_of_nonneg_left hub hpR.le).trans h2
  have hgt : ((j - 1 : ℕ) : ℝ) < Real.log (p : ℝ) / ((step16 : ℝ) / 16) := by
    rw [lt_div_iff₀ hstepR, Real.lt_log_iff_exp_lt hpR]
    rw [Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos _)] at hloR
    exact hloR
  have hle : Real.log (p : ℝ) / ((step16 : ℝ) / 16) ≤ (j : ℝ) := by
    rw [div_le_iff₀ hstepR, Real.log_le_iff_le_exp hpR]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hhiR
    exact hhiR
  have hce_le : exactDeg step16 p ≤ j := Nat.ceil_le.mpr hle
  have hce_gt : j - 1 < exactDeg step16 p := by
    by_contra hc
    have h1 : exactDeg step16 p ≤ j - 1 := by omega
    have h2 : Real.log (p : ℝ) / ((step16 : ℝ) / 16) ≤ ((j - 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast h1)
    linarith
  omega
theorem checkSmallDeg19_sound {step16 : ℕ} (h : checkSmallDeg19 step16 = true) :
    ∀ p ∈ SwitchedFold19Proto.smallPs19, exactDeg step16 p = smallDeg19 step16 p := by
  have hall := List.all_eq_true.mp h
  intro p hp
  have hp' : p ∈ [3, 5, 7, 11, 13, 17, 19] := by
    unfold SwitchedFold19Proto.smallPs19 at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    tauto
  exact checkSingleDeg_sound (hall p hp')
theorem head19_congr_deg {deg1 deg2 : ℕ → ℕ}
    (hcongr : ∀ p ∈ SwitchedFold19Proto.smallPs19, deg1 p = deg2 p) (W : ℕ → ℝ) (u : Bool) (rem : ℕ) :
    headMass19 deg1 W u rem = headMass19 deg2 W u rem ∧
    headDeg19 deg1 W u rem = headDeg19 deg2 W u rem := by
  have hsw : SwitchedFold19Proto.smallWords19 deg1 u rem = SwitchedFold19Proto.smallWords19 deg2 u rem := by
    unfold SwitchedFold19Proto.smallWords19
    have hgate : ∀ (ps : List ℕ) (u' : Bool) (s : List ℕ),
        (∀ p ∈ ps, deg1 p = deg2 p) → (∀ p ∈ s, deg1 p = deg2 p) →
        retainedWords (SwitchedFold19Proto.binGateRem deg1 rem) u' ps s =
        retainedWords (SwitchedFold19Proto.binGateRem deg2 rem) u' ps s := by
      intro ps
      induction ps with
      | nil => intro _ _ _ _; rfl
      | cons p rest ih =>
        intro u' s hps hs
        have hp := hps p List.mem_cons_self
        have hbg : SwitchedFold19Proto.binGateRem deg1 rem s p =
            SwitchedFold19Proto.binGateRem deg2 rem s p := by
          unfold SwitchedFold19Proto.binGateRem
          rw [List.map_congr_left hs, hp]
        simp only [retainedWords, hbg]
        congr 1
        · exact ih u' s (fun q hq => hps q (List.mem_cons_of_mem _ hq)) hs
        · split_ifs
          · congr 1
            exact ih (!u') (p :: s) (fun q hq => hps q (List.mem_cons_of_mem _ hq)) fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hqs
              · exact hp
              · exact hs q hqs
          · rfl
    exact hgate _ u [] hcongr (fun _ h => nomatch h)
  have hfc : ∀ r2, SwitchedFold19Proto.foldedCoeff19 deg1 u rem r2 =
      SwitchedFold19Proto.foldedCoeff19 deg2 u rem r2 := fun r2 => by
    unfold SwitchedFold19Proto.foldedCoeff19; rw [hsw]
  have hdsum : ∀ r2 ∈ SwitchedFold19Proto.M19.divisors,
      SwitchedFold19Proto.degSum deg1 r2 = SwitchedFold19Proto.degSum deg2 r2 := fun r2 hr2 => by
    unfold SwitchedFold19Proto.degSum
    refine Finset.sum_congr rfl fun p hp => ?_
    have hdvd : p ∣ SwitchedFold19Proto.M19 :=
      (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hr2)
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hmem : p ∈ SwitchedFold19Proto.smallPs19 := by
      have hM : SwitchedFold19Proto.M19 = 3 * 5 * 7 * 11 * 13 * 17 * 19 := by decide
      rw [hM] at hdvd
      simp only [hp_pr.dvd_mul] at hdvd
      have hcases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
        rcases hdvd with (((((h3 | h5) | h7) | h11) | h13) | h17) | h19
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide)).mp h3)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide)).mp h5))
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide)).mp h7)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide)).mp h11))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide)).mp h13)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide)).mp h17))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide)).mp h19))))))
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [SwitchedFold19Proto.smallPs19]
    exact hcongr p hmem
  constructor
  · unfold headMass19
    exact Finset.sum_congr rfl fun r2 _ => by rw [hfc r2]
  · unfold headDeg19
    exact Finset.sum_congr rfl fun r2 hr2 => by rw [hfc r2, hdsum r2 hr2]
theorem expSmallPosUB12_sound {x12 : ℕ} (hx : x12 ≤ S12) :
    Real.exp ((x12 : ℝ) / (S12 : ℝ)) ≤ (expSmallPosUB12 x12 : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  set x : ℝ := (x12 : ℝ) / (S12 : ℝ)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by dsimp [x]; rw [div_le_one hS12]; exact_mod_cast hx
  have hbd := Real.exp_bound' hx0 hx1 (n := 8) (by decide)
  have hcl : ∀ (a b : ℝ) (na nb : ℕ), 0 ≤ b → a ≤ (na : ℝ) / (S12 : ℝ) → b ≤ (nb : ℝ) / (S12 : ℝ) →
      a * b ≤ (divCeil (na * nb) S12 : ℝ) / (S12 : ℝ) := fun a b na nb hb ha hnb => by
    have h1 := mul_le_mul ha hnb hb (by positivity)
    have h2 := div_le_div_of_nonneg_right (divCeil_sound (a := na * nb) (b := S12) (by unfold S12; decide)) hS12.le
    refine h1.trans (le_trans (le_of_eq ?_) h2); push_cast; ring
  have hdiv : ∀ (a : ℝ) (na d : ℕ), 0 < d → a ≤ (na : ℝ) / (S12 : ℝ) →
      a / (d : ℝ) ≤ (divCeil na d : ℝ) / (S12 : ℝ) := fun a na d hd ha => by
    have h1 := div_le_div_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ (d : ℝ))
    have h2 := div_le_div_of_nonneg_right (divCeil_sound (a := na) (b := d) hd) hS12.le
    exact h1.trans (by rw [div_right_comm]; exact h2)
  unfold expSmallPosUB12; dsimp only
  set x2 := divCeil (x12 * x12) S12
  set x3 := divCeil (x2 * x12) S12
  set x4 := divCeil (x3 * x12) S12
  set x5 := divCeil (x4 * x12) S12
  set x6 := divCeil (x5 * x12) S12
  set x7 := divCeil (x6 * x12) S12
  set x8 := divCeil (x7 * x12) S12
  have p2 : x ^ 2 ≤ (x2 : ℝ) / (S12 : ℝ) := by rw [sq]; exact hcl x x x12 x12 hx0 le_rfl le_rfl
  have p3 : x ^ 3 ≤ (x3 : ℝ) / (S12 : ℝ) := by rw [show x ^ 3 = x ^ 2 * x by ring]; exact hcl _ _ x2 x12 hx0 p2 le_rfl
  have p4 : x ^ 4 ≤ (x4 : ℝ) / (S12 : ℝ) := by rw [show x ^ 4 = x ^ 3 * x by ring]; exact hcl _ _ x3 x12 hx0 p3 le_rfl
  have p5 : x ^ 5 ≤ (x5 : ℝ) / (S12 : ℝ) := by rw [show x ^ 5 = x ^ 4 * x by ring]; exact hcl _ _ x4 x12 hx0 p4 le_rfl
  have p6 : x ^ 6 ≤ (x6 : ℝ) / (S12 : ℝ) := by rw [show x ^ 6 = x ^ 5 * x by ring]; exact hcl _ _ x5 x12 hx0 p5 le_rfl
  have p7 : x ^ 7 ≤ (x7 : ℝ) / (S12 : ℝ) := by rw [show x ^ 7 = x ^ 6 * x by ring]; exact hcl _ _ x6 x12 hx0 p6 le_rfl
  have p8 : x ^ 8 ≤ (x8 : ℝ) / (S12 : ℝ) := by rw [show x ^ 8 = x ^ 7 * x by ring]; exact hcl _ _ x7 x12 hx0 p7 le_rfl
  have d2 := hdiv _ x2 2 (by decide) p2
  have d3 := hdiv _ x3 6 (by decide) p3
  have d4 := hdiv _ x4 24 (by decide) p4
  have d5 := hdiv _ x5 120 (by decide) p5
  have d6 := hdiv _ x6 720 (by decide) p6
  have d7 := hdiv _ x7 5040 (by decide) p7
  have d8 := hdiv _ x8 20000 (by decide) p8
  norm_num [Finset.sum_range_succ, Nat.factorial] at hbd
  simp only [Nat.cast_add, add_div, div_self hS12.ne']
  have hrem : x ^ 8 * (9 / 322560 : ℝ) ≤ x ^ 8 / 20000 := by
    have : 0 ≤ x ^ 8 := pow_nonneg hx0 8
    linarith
  norm_num only [Nat.cast_ofNat] at d2 d3 d4 d5 d6 d7 d8
  linarith
theorem expSmallPosLB12_sound (x12 : ℕ) :
    (expSmallPosLB12 x12 : ℝ) / (S12 : ℝ) ≤ Real.exp ((x12 : ℝ) / (S12 : ℝ)) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  set x : ℝ := (x12 : ℝ) / (S12 : ℝ)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hsum := Real.sum_le_exp_of_nonneg hx0 7
  have hfl : ∀ (a b : ℝ) (na nb : ℕ), 0 ≤ a → 0 ≤ b →
      (na : ℝ) / (S12 : ℝ) ≤ a → (nb : ℝ) / (S12 : ℝ) ≤ b →
      (((na * nb) / S12 : ℕ) : ℝ) / (S12 : ℝ) ≤ a * b := fun a b na nb _ _ ha hnb => by
    have h1 := div_le_div_of_nonneg_right (divFloor_sound (a := na * nb) (b := S12) (by unfold S12; decide)) hS12.le
    refine h1.trans (le_trans (le_of_eq ?_) (mul_le_mul ha hnb (by positivity) (by positivity)))
    push_cast; ring
  have hdiv : ∀ (a : ℝ) (na d : ℕ), 0 < d → (na : ℝ) / (S12 : ℝ) ≤ a →
      ((na / d : ℕ) : ℝ) / (S12 : ℝ) ≤ a / (d : ℝ) := fun a na d hd ha => by
    have h1 := div_le_div_of_nonneg_right (divFloor_sound (a := na) (b := d) hd) hS12.le
    exact h1.trans (by rw [div_right_comm]; exact div_le_div_of_nonneg_right ha (by positivity))
  unfold expSmallPosLB12; dsimp only
  set x2 := (x12 * x12) / S12
  set x3 := (x2 * x12) / S12
  set x4 := (x3 * x12) / S12
  set x5 := (x4 * x12) / S12
  set x6 := (x5 * x12) / S12
  have p2 : (x2 : ℝ) / (S12 : ℝ) ≤ x ^ 2 := by rw [sq]; exact hfl x x x12 x12 hx0 hx0 le_rfl le_rfl
  have p3 : (x3 : ℝ) / (S12 : ℝ) ≤ x ^ 3 := by rw [show x ^ 3 = x ^ 2 * x by ring]; exact hfl _ _ x2 x12 (pow_nonneg hx0 2) hx0 p2 le_rfl
  have p4 : (x4 : ℝ) / (S12 : ℝ) ≤ x ^ 4 := by rw [show x ^ 4 = x ^ 3 * x by ring]; exact hfl _ _ x3 x12 (pow_nonneg hx0 3) hx0 p3 le_rfl
  have p5 : (x5 : ℝ) / (S12 : ℝ) ≤ x ^ 5 := by rw [show x ^ 5 = x ^ 4 * x by ring]; exact hfl _ _ x4 x12 (pow_nonneg hx0 4) hx0 p4 le_rfl
  have p6 : (x6 : ℝ) / (S12 : ℝ) ≤ x ^ 6 := by rw [show x ^ 6 = x ^ 5 * x by ring]; exact hfl _ _ x5 x12 (pow_nonneg hx0 5) hx0 p5 le_rfl
  have d2 := hdiv _ x2 2 (by decide) p2
  have d3 := hdiv _ x3 6 (by decide) p3
  have d4 := hdiv _ x4 24 (by decide) p4
  have d5 := hdiv _ x5 120 (by decide) p5
  have d6 := hdiv _ x6 720 (by decide) p6
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
  simp only [Nat.cast_add, add_div, div_self hS12.ne']
  norm_num only [Nat.cast_ofNat] at d2 d3 d4 d5 d6
  linarith
theorem cardDivExpRH12_sound (H : ChenMidRange.GRH) {kA kB : ℕ}
    (h272 : 272 ≤ kA) (hAB : kA < kB) :
    ((primeBinList (CellSpec.cut kA) (CellSpec.cut kB)).length : ℝ) / Real.exp ((kB : ℝ) / 16) ≤
      (cardDivExpRH12 kA kB : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hA24 := SwitchedPrincipalBridgeProto.cut_ge_24M h272
  have hAB_cut : CellSpec.cut kA ≤ CellSpec.cut kB := by
    unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hAB.le) (by norm_num)))
  have hcard := primeBinList_card_rh H (A := CellSpec.cut kA) (B := CellSpec.cut kB) (by omega) hAB_cut
  have hA_R : (24154952 : ℝ) ≤ (CellSpec.cut kA : ℝ) := by exact_mod_cast hA24
  have hexpB_pos : 0 < Real.exp ((kB : ℝ) / 16) := Real.exp_pos _
  have hB_exp : (CellSpec.cut kB : ℝ) ≤ Real.exp ((kB : ℝ) / 16) := by
    unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le
  have hA_exp_lb : (999999 / 1000000 : ℝ) * Real.exp ((kA : ℝ) / 16) ≤ (CellSpec.cut kA : ℝ) := by
    have hgt : Real.exp ((kA : ℝ) / 16) - 1 < (CellSpec.cut kA : ℝ) := by
      unfold CellSpec.cut; linarith [Nat.lt_floor_add_one (Real.exp ((kA : ℝ) / 16))]
    have hex : (24154952 : ℝ) ≤ Real.exp ((kA : ℝ) / 16) :=
      hA_R.trans (by unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le)
    linarith
  have hlogA_lb : ((1000 * kA - 1 : ℕ) : ℝ) / 16000 ≤ Real.log (CellSpec.cut kA : ℝ) := by
    have hbd := SwitchedPrincipalBridgeProto.cut_log_bounds (k := kA) (by omega)
    have hex : (24154952 : ℝ) ≤ Real.exp ((kA : ℝ) / 16) :=
      hA_R.trans (by unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le)
    have h2e : 2 / Real.exp ((kA : ℝ) / 16) ≤ 1 / 16000 := by
      rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]; linarith
    rw [Nat.cast_sub (by omega : 1 ≤ 1000 * kA)]; push_cast; linarith [hbd.1]
  have hlogA_pos : 0 < Real.log (CellSpec.cut kA : ℝ) := by
    have : (1 : ℝ) ≤ ((1000 * kA - 1 : ℕ) : ℝ) / 16000 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 1000 * kA)]; push_cast
      have : (272 : ℝ) ≤ (kA : ℝ) := by exact_mod_cast h272
      linarith
    linarith
  have hlogB_ub : Real.log (CellSpec.cut kB : ℝ) ≤ (kB : ℝ) / 16 :=
    (SwitchedPrincipalBridgeProto.cut_log_bounds (k := kB) (by omega)).2
  have heDiff : (expLB64 (4 * (kB - kA)) : ℝ) / (S12 : ℝ) ≤ Real.exp (-((kB - kA : ℕ) : ℝ) / 16) := by
    have heq : -((kB - kA : ℕ) : ℝ) / 16 = -((4 * (kB - kA) : ℕ) : ℝ) / 64 := by push_cast; ring
    rw [heq]; exact expLB64_sound _
  have heBh : Real.exp (-(kB : ℝ) / 32) ≤ (expUB64 (2 * kB) : ℝ) / (S12 : ℝ) := by
    have heq : -(kB : ℝ) / 32 = -((2 * kB : ℕ) : ℝ) / 64 := by push_cast; ring
    rw [heq]; exact expUB64_sound _
  unfold cardDivExpRH12; dsimp only
  generalize expLB64 (4 * (kB - kA)) = eDiff at heDiff ⊢
  generalize expUB64 (2 * kB) = eBh at heBh ⊢
  set subDiff := (eDiff * 999999) / 1000000
  set oneMinus := S12 - min S12 subDiff
  have ht1 : (((CellSpec.cut kB : ℝ) - (CellSpec.cut kA : ℝ)) / Real.log (CellSpec.cut kA : ℝ)) /
      Real.exp ((kB : ℝ) / 16) ≤ (divCeil (16000 * oneMinus) (1000 * kA - 1) : ℝ) / (S12 : ℝ) := by
    have hrat : ((CellSpec.cut kB : ℝ) - (CellSpec.cut kA : ℝ)) / Real.exp ((kB : ℝ) / 16) ≤
        (oneMinus : ℝ) / (S12 : ℝ) := by
      have hdiff_lb : (subDiff : ℝ) / (S12 : ℝ) ≤ (999999 / 1000000 : ℝ) * Real.exp (-((kB - kA : ℕ) : ℝ) / 16) := by
        have hfl := div_le_div_of_nonneg_right (divFloor_sound (a := eDiff * 999999) (b := 1000000) (by decide)) hS12.le
        exact hfl.trans ((le_of_eq (by push_cast; ring)).trans
          (mul_le_mul_of_nonneg_left heDiff (by norm_num : (0 : ℝ) ≤ 999999 / 1000000)))
      have hAB_r : (999999 / 1000000 : ℝ) * Real.exp (-((kB - kA : ℕ) : ℝ) / 16) ≤
          (CellSpec.cut kA : ℝ) / Real.exp ((kB : ℝ) / 16) := by
        rw [le_div_iff₀ hexpB_pos, mul_assoc, ← Real.exp_add]
        have hsum : -((kB - kA : ℕ) : ℝ) / 16 + (kB : ℝ) / 16 = (kA : ℝ) / 16 := by
          rw [Nat.cast_sub hAB.le]; ring
        rw [hsum]; exact hA_exp_lb
      have hnum : ((CellSpec.cut kB : ℝ) - (CellSpec.cut kA : ℝ)) / Real.exp ((kB : ℝ) / 16) ≤
          1 - (subDiff : ℝ) / (S12 : ℝ) := by
        rw [sub_div]
        have hB1 : (CellSpec.cut kB : ℝ) / Real.exp ((kB : ℝ) / 16) ≤ 1 := (div_le_one hexpB_pos).mpr hB_exp
        linarith
      by_cases hleS : S12 ≤ subDiff
      · have : (1 : ℝ) ≤ (subDiff : ℝ) / (S12 : ℝ) := (one_le_div hS12).mpr (by exact_mod_cast hleS)
        exact (by linarith : ((CellSpec.cut kB : ℝ) - (CellSpec.cut kA : ℝ)) / Real.exp ((kB : ℝ) / 16) ≤ 0).trans (by positivity)
      · have hmin : min S12 subDiff = subDiff := Nat.min_eq_right (by omega)
        have hsub : (oneMinus : ℝ) / (S12 : ℝ) = 1 - (subDiff : ℝ) / (S12 : ℝ) := by
          dsimp only [oneMinus]; rw [hmin, Nat.cast_sub (by omega : subDiff ≤ S12), sub_div, div_self hS12.ne']
        rw [hsub]; exact hnum
    have hden_pos : (0 : ℝ) < ((1000 * kA - 1 : ℕ) : ℝ) / 16000 :=
      div_pos (by exact_mod_cast (show 0 < 1000 * kA - 1 by omega)) (by norm_num)
    have hstep : (((CellSpec.cut kB : ℝ) - (CellSpec.cut kA : ℝ)) / Real.log (CellSpec.cut kA : ℝ)) /
        Real.exp ((kB : ℝ) / 16) ≤ ((oneMinus : ℝ) / (S12 : ℝ)) / (((1000 * kA - 1 : ℕ) : ℝ) / 16000) := by
      rw [div_right_comm]
      exact (div_le_div_of_nonneg_right hrat hlogA_pos.le).trans (div_le_div_of_nonneg_left (by positivity) hden_pos hlogA_lb)
    refine hstep.trans ?_
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 16000 * oneMinus) (b := 1000 * kA - 1) (by omega)) hS12.le
    refine (le_of_eq ?_).trans hc
    have hne : ((1000 * kA - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 1000 * kA - 1 ≠ 0 by omega)
    push_cast; field_simp [hne, hS12.ne']
  have ht2 : ((Real.log (CellSpec.cut kB : ℝ) / (8 * Real.pi)) *
        (Real.sqrt (CellSpec.cut kB : ℝ) + Real.sqrt (CellSpec.cut kA : ℝ))) / Real.exp ((kB : ℝ) / 16) ≤
      (divCeil (kB * eBh) 200 : ℝ) / (S12 : ℝ) := by
    have hpi8 : (25 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_d4]
    have hpf : Real.log (CellSpec.cut kB : ℝ) / (8 * Real.pi) ≤ (kB : ℝ) / 400 :=
      (div_le_div_of_nonneg_right hlogB_ub (by positivity)).trans
        ((div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi8).trans_eq (by ring))
    have hsqB : Real.sqrt (CellSpec.cut kB : ℝ) ≤ Real.exp ((kB : ℝ) / 32) := by
      rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
      have : (2 : ℕ) * ((kB : ℝ) / 32) = (kB : ℝ) / 16 := by push_cast; ring
      rw [this]; exact hB_exp
    have hsqA : Real.sqrt (CellSpec.cut kA : ℝ) ≤ Real.sqrt (CellSpec.cut kB : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hAB_cut)
    have hsum_sq : (Real.sqrt (CellSpec.cut kB : ℝ) + Real.sqrt (CellSpec.cut kA : ℝ)) / Real.exp ((kB : ℝ) / 16) ≤
        2 * ((eBh : ℝ) / (S12 : ℝ)) := by
      have h1 : (Real.sqrt (CellSpec.cut kB : ℝ) + Real.sqrt (CellSpec.cut kA : ℝ)) / Real.exp ((kB : ℝ) / 16) ≤
          2 * Real.exp ((kB : ℝ) / 32) / Real.exp ((kB : ℝ) / 16) :=
        div_le_div_of_nonneg_right (by linarith) hexpB_pos.le
      have h2 : 2 * Real.exp ((kB : ℝ) / 32) / Real.exp ((kB : ℝ) / 16) = 2 * Real.exp (-(kB : ℝ) / 32) := by
        rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left heBh (by norm_num))
    have hmul : ((Real.log (CellSpec.cut kB : ℝ) / (8 * Real.pi)) *
          (Real.sqrt (CellSpec.cut kB : ℝ) + Real.sqrt (CellSpec.cut kA : ℝ))) / Real.exp ((kB : ℝ) / 16) ≤
        ((kB : ℝ) / 400) * (2 * ((eBh : ℝ) / (S12 : ℝ))) := by
      rw [mul_div_assoc]
      exact mul_le_mul hpf hsum_sq (by positivity) (by positivity)
    refine hmul.trans ?_
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := kB * eBh) (b := 200) (by decide)) hS12.le
    refine (le_of_eq ?_).trans hc; push_cast; ring
  have hdiv := div_le_div_of_nonneg_right hcard hexpB_pos.le
  rw [add_div] at hdiv
  refine hdiv.trans ?_
  rw [Nat.cast_add]
  have hrhs : ((divCeil (16000 * oneMinus) (1000 * kA - 1) : ℝ) + (divCeil (kB * eBh) 200 : ℝ)) / (S12 : ℝ) =
      (divCeil (16000 * oneMinus) (1000 * kA - 1) : ℝ) / (S12 : ℝ) + (divCeil (kB * eBh) 200 : ℝ) / (S12 : ℝ) := add_div _ _ _
  rw [hrhs]
  exact add_le_add ht1 ht2
private theorem snML_eq (n : ℕ) (k : ℕ → List ℕ) : snML n k = k n := by
  cases n <;> rfl
private theorem snMN_eq (n : ℕ) (k : ℕ → ℕ) : snMN n k = k n := by
  cases n <;> rfl
theorem snMO_eq (n : ℕ) (k : ℕ → Option SwarMDSpec) : snMO n k = k n := by
  cases n <;> rfl
private theorem pow12_step_le {w : ℝ} {w12 pow12 : ℕ} {r : ℕ}
    (hw : 0 ≤ w) (hw_le : w ≤ (w12 : ℝ) / (S12 : ℝ))
    (hp : w ^ r ≤ (pow12 : ℝ) / (S12 : ℝ)) :
    w ^ (r + 1) ≤ (divCeil (pow12 * w12) S12 : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  rw [pow_succ]
  have h1 := mul_le_mul hp hw_le hw (by positivity)
  have h2 := div_le_div_of_nonneg_right (divCeil_sound (a := pow12 * w12) (b := S12) (by unfold S12; decide)) hS12.le
  exact h1.trans ((le_of_eq (by push_cast; ring)).trans h2)
private theorem mkGapCoeffsAux_sound {B_ub V_lb : ℝ} {B_ub12 invV12 : ℕ}
    (hB_nn : 0 ≤ B_ub) (hB_le : B_ub ≤ (B_ub12 : ℝ) / (S12 : ℝ))
    (hV_pos : 0 < V_lb) (hinvV : 1 / V_lb ≤ (invV12 : ℝ) / (S12 : ℝ)) :
    ∀ (rem r pow12 fac : ℕ),
      B_ub ^ r ≤ (pow12 : ℝ) / (S12 : ℝ) → fac = r.factorial →
      ∀ i < rem,
        B_ub ^ (r + i) / (((r + i).factorial : ℝ) * V_lb) ≤
          ((mkGapCoeffsAux B_ub12 invV12 rem r pow12 fac).getD i 0 : ℝ) / (S : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ i hi; omega
  | succ m ih =>
    intro r pow12 fac hpow hfac i hi
    unfold mkGapCoeffsAux
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      have hfac_pos : 0 < fac := by rw [hfac]; exact Nat.factorial_pos r
      have hden_pos : 0 < fac * S12 * S12 := by unfold S12; positivity
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := pow12 * invV12 * S) (b := fac * S12 * S12) hden_pos) hS.le
      have h1 : B_ub ^ r / ((r.factorial : ℝ) * V_lb) = (B_ub ^ r * (1 / V_lb)) / (fac : ℝ) := by
        rw [hfac]; ring
      rw [h1]
      have hmul := mul_le_mul hpow hinvV (by positivity) (by positivity)
      have h2 := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (fac : ℝ))
      refine h2.trans ((le_of_eq ?_).trans hc)
      have hfacR : (fac : ℝ) ≠ 0 := by exact_mod_cast hfac_pos.ne'
      push_cast; field_simp [hS.ne', hS12.ne', hfacR]
    | succ i' =>
      simp only [List.getD_cons_succ]
      have heq : r + (i' + 1) = (r + 1) + i' := by omega
      rw [heq]
      refine ih (r + 1) (divCeil (pow12 * B_ub12) S12) (fac * (r + 1))
        (pow12_step_le hB_nn hB_le hpow) ?_ i' (by omega)
      rw [hfac, Nat.factorial_succ, mul_comm]
private theorem mkGapTail_sound {B_ub V_lb : ℝ} {B_ub12 invV12 : ℕ}
    (hB_nn : 0 ≤ B_ub) (hB_le : B_ub ≤ (B_ub12 : ℝ) / (S12 : ℝ))
    (hV_pos : 0 < V_lb) (hinvV : 1 / V_lb ≤ (invV12 : ℝ) / (S12 : ℝ)) :
    ∀ (rem r pow12 fac : ℕ),
      B_ub ^ r ≤ (pow12 : ℝ) / (S12 : ℝ) → fac = r.factorial →
      2 * (B_ub ^ (r + rem) / (((r + rem).factorial : ℝ) * V_lb)) ≤
        (mkGapSpecFromWt.tailAux B_ub12 invV12 rem r pow12 fac : ℝ) / (S_TAIL : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hST : (0 : ℝ) < (S_TAIL : ℝ) := by rw [S_TAIL_eq_pow2]; positivity
  intro rem
  induction rem with
  | zero =>
    intro r pow12 fac hpow hfac
    simp only [Nat.add_zero, mkGapSpecFromWt.tailAux]
    have hfac_pos : 0 < fac := by rw [hfac]; exact Nat.factorial_pos r
    have hden_pos : 0 < fac * S12 * S12 := by unfold S12; positivity
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 2 * pow12 * invV12 * S_TAIL) (b := fac * S12 * S12) hden_pos) hST.le
    have h1 : 2 * (B_ub ^ r / ((r.factorial : ℝ) * V_lb)) = 2 * ((B_ub ^ r * (1 / V_lb)) / (fac : ℝ)) := by
      rw [hfac]; ring
    rw [h1]
    have hmul := mul_le_mul hpow hinvV (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (fac : ℝ))) (by norm_num : (0 : ℝ) ≤ 2)
    refine h2.trans ((le_of_eq ?_).trans hc)
    have hfacR : (fac : ℝ) ≠ 0 := by exact_mod_cast hfac_pos.ne'
    push_cast; field_simp [hST.ne', hS12.ne', hfacR]
  | succ m ih =>
    intro r pow12 fac hpow hfac
    simp only [mkGapSpecFromWt.tailAux]
    have heq : r + (m + 1) = (r + 1) + m := by omega
    rw [heq]
    exact ih (r + 1) (divCeil (pow12 * B_ub12) S12) (fac * (r + 1))
      (pow12_step_le hB_nn hB_le hpow) (by rw [hfac, Nat.factorial_succ, mul_comm])
theorem mkGapSpecFromWt_sound {deg : ℕ → ℕ} {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p)
    {B_ub V_lb : ℝ} {K j rCap B_ub12 invV12 : ℕ} {Bs : List ℕ}
    (hB_nn : 0 ≤ B_ub) (hV_pos : 0 < V_lb)
    (hdeg : ∀ p ∈ Bs, deg p = j ∧ g p < 1)
    (hrc2 : 2 ≤ rCap)
    (hB : (Bs.map g).sum ≤ B_ub) (hB12 : B_ub ≤ (B_ub12 : ℝ) / (S12 : ℝ))
    (hV : V_lb ≤ sieveProduct g Bs) (hinvV : 1 / V_lb ≤ (invV12 : ℝ) / (S12 : ℝ))
    (hratio : 2 * B_ub12 ≤ (rCap + 2) * S12) :
    GapBinSound deg g K (mkGapSpecFromWt j rCap B_ub12 invV12) Bs := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hratR : B_ub / ((rCap + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 * (B_ub12 : ℝ) ≤ ((rCap + 2 : ℕ) : ℝ) * (S12 : ℝ) := by exact_mod_cast hratio
    have h2 : (B_ub12 : ℝ) / (S12 : ℝ) ≤ ((rCap + 2 : ℕ) : ℝ) / 2 := by
      rw [div_le_div_iff₀ hS12 (by norm_num)]; linarith
    linarith
  refine gapBinSound_of_wt hg hB_nn hV_pos hdeg (Or.inl hrc2) hB hV hratR ?_ ?_
  · intro r hr
    dsimp only [mkGapSpecFromWt] at hr
    have h1 := mkGapCoeffsAux_sound hB_nn hB12 hV_pos hinvV (rCap + 1) 0 S12 1
      (by simp [div_self hS12.ne']) rfl r (by omega)
    simpa [mkGapSpecFromWt] using h1
  · have h1 := mkGapTail_sound hB_nn hB12 hV_pos hinvV (rCap + 1) 0 S12 1
      (by simp [div_self hS12.ne']) rfl
    simpa [mkGapSpecFromWt] using h1
private theorem mkMDCoeffsAux_sound {w : ℝ} {w12 : ℕ}
    (hw_nn : 0 ≤ w) (hw_le : w ≤ (w12 : ℝ) / (S12 : ℝ)) :
    ∀ (rem r pow12 fac : ℕ),
      w ^ r ≤ (pow12 : ℝ) / (S12 : ℝ) → fac = r.factorial →
      ∀ i < rem,
        w ^ (r + i) / ((r + i).factorial : ℝ) ≤
          ((mkMDCoeffsAux w12 rem r pow12 fac).getD i 0 : ℝ) / (S : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ i hi; omega
  | succ m ih =>
    intro r pow12 fac hpow hfac i hi
    unfold mkMDCoeffsAux; simp only [snML_eq]
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      have hfac_pos : 0 < fac := by rw [hfac]; exact Nat.factorial_pos r
      have hden_pos : 0 < fac * S12 := by unfold S12; positivity
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := pow12 * S) (b := fac * S12) hden_pos) hS.le
      rw [← hfac]
      have h2 := div_le_div_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ (fac : ℝ))
      refine h2.trans ((le_of_eq ?_).trans hc)
      have hfacR : (fac : ℝ) ≠ 0 := by exact_mod_cast hfac_pos.ne'
      push_cast; field_simp [hS.ne', hS12.ne', hfacR]
    | succ i' =>
      simp only [List.getD_cons_succ]
      have heq : r + (i' + 1) = (r + 1) + i' := by omega
      rw [heq]
      exact ih (r + 1) (divCeil (pow12 * w12) S12) (fac * (r + 1))
        (pow12_step_le hw_nn hw_le hpow) (by rw [hfac, Nat.factorial_succ, mul_comm]) i' (by omega)
private theorem mkMDTail_sound {w : ℝ} {w12 : ℕ}
    (hw_nn : 0 ≤ w) (hw_le : w ≤ (w12 : ℝ) / (S12 : ℝ)) :
    ∀ (rem r pow12 fac : ℕ),
      w ^ r ≤ (pow12 : ℝ) / (S12 : ℝ) → fac = r.factorial →
      2 * (w ^ (r + rem) / ((r + rem).factorial : ℝ)) ≤
        (mkMDSpecFromWt.tailAux w12 rem r pow12 fac : ℝ) / (S_TAIL : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hST : (0 : ℝ) < (S_TAIL : ℝ) := by rw [S_TAIL_eq_pow2]; positivity
  intro rem
  induction rem with
  | zero =>
    intro r pow12 fac hpow hfac
    simp only [Nat.add_zero, mkMDSpecFromWt.tailAux]
    have hfac_pos : 0 < fac := by rw [hfac]; exact Nat.factorial_pos r
    have hden_pos : 0 < fac * S12 := by unfold S12; positivity
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 2 * pow12 * S_TAIL) (b := fac * S12) hden_pos) hST.le
    rw [← hfac]
    have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ (fac : ℝ))) (by norm_num : (0 : ℝ) ≤ 2)
    refine h2.trans ((le_of_eq ?_).trans hc)
    have hfacR : (fac : ℝ) ≠ 0 := by exact_mod_cast hfac_pos.ne'
    push_cast; field_simp [hST.ne', hS12.ne', hfacR]
  | succ m ih =>
    intro r pow12 fac hpow hfac
    simp only [mkMDSpecFromWt.tailAux, snMN_eq]
    have heq : r + (m + 1) = (r + 1) + m := by omega
    rw [heq]
    exact ih (r + 1) (divCeil (pow12 * w12) S12) (fac * (r + 1))
      (pow12_step_le hw_nn hw_le hpow) (by rw [hfac, Nat.factorial_succ, mul_comm])
theorem mkMDSpecFromWt_sound {deg : ℕ → ℕ} {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p)
    {E : ℝ} {K j rCap w12 : ℕ} {Bs : List ℕ}
    (hE : 0 < E) (hdeg : ∀ p ∈ Bs, deg p = j)
    (hwt : (Bs.map g).sum / E ^ j ≤ (w12 : ℝ) / (S12 : ℝ))
    (hratio : 2 * w12 ≤ (rCap + 2) * S12) :
    MDBinSound deg g E K (mkMDSpecFromWt j rCap w12) Bs := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hw_nn : (0 : ℝ) ≤ (w12 : ℝ) / (S12 : ℝ) := by positivity
  have hratR : ((w12 : ℝ) / (S12 : ℝ)) / ((rCap + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 * (w12 : ℝ) ≤ ((rCap + 2 : ℕ) : ℝ) * (S12 : ℝ) := by exact_mod_cast hratio
    rw [div_le_iff₀ hS12]; linarith
  refine mdBinSound_of_wt hg hE hw_nn hdeg hwt hratR ?_ ?_
  · intro r hr
    dsimp only [mkMDSpecFromWt] at hr
    have h1 := mkMDCoeffsAux_sound hw_nn le_rfl (rCap + 1) 0 S12 1
      (by simp [div_self hS12.ne']) rfl r (by omega)
    simpa [mkMDSpecFromWt] using h1
  · have h1 := mkMDTail_sound hw_nn le_rfl (rCap + 1) 0 S12 1
      (by simp [div_self hS12.ne']) rfl
    simpa [mkMDSpecFromWt] using h1
theorem mkSingleGapSpec_sound {step16 p K : ℕ}
    (hp3 : 3 ≤ p) (hdeg : exactDeg step16 p = findSingleDeg step16 p) :
    GapBinSound (exactDeg step16) primeDensity K (mkSingleGapSpec step16 p) [p] := by
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  have hg1 : primeDensity p < 1 := by
    unfold primeDensity; exact (div_lt_one hp1).mpr (by linarith)
  have h1m : 1 - primeDensity p = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
    unfold primeDensity; field_simp [hp1.ne']; ring
  refine singlePrime_gapBinSound hdeg hg1 rfl ?_ ?_
  · simp only [mkSingleGapSpec, List.getD_cons_zero]
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := (p - 1) * S) (b := p - 2) (by omega)) hS.le
    refine (le_of_eq ?_).trans hc
    rw [h1m, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 2 ≤ p)]
    push_cast; field_simp [hp1.ne', hp2.ne', hS.ne']
  · simp only [mkSingleGapSpec, List.getD_cons_succ, List.getD_cons_zero]
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := S) (b := p - 2) (by omega)) hS.le
    refine (le_of_eq ?_).trans hc
    rw [h1m]; unfold primeDensity
    rw [Nat.cast_sub (by omega : 2 ≤ p)]
    push_cast; field_simp [hp1.ne', hp2.ne', hS.ne']
theorem mkSingleM0Spec_sound {step16 p K : ℕ}
    (hdeg : exactDeg step16 p = findSingleDeg step16 p) :
    MDBinSound (exactDeg step16) (fun _ => (1 : ℝ)) (Real.exp ((step16 : ℝ) / 16)) K
      (mkSingleM0Spec step16 p) [p] := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  set j := findSingleDeg step16 p
  refine singlePrime_mdBinSound (Real.exp_pos _) hdeg rfl ?_ ?_
  · simp [mkSingleM0Spec, div_self hS.ne']
  · simp only [mkSingleM0Spec, List.getD_cons_succ, List.getD_cons_zero]
    have he := expUB64_sound (4 * j * step16)
    have hpow : 1 / (Real.exp ((step16 : ℝ) / 16)) ^ j = Real.exp (-((4 * j * step16 : ℕ) : ℝ) / 64) := by
      rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]; congr 1; push_cast; ring
    rw [hpow]
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := expUB64 (4 * j * step16) * S) (b := S12) (by unfold S12; decide)) hS.le
    exact he.trans ((le_of_eq (by push_cast; field_simp [hS.ne', hS12.ne'])).trans hc)
theorem mkSingleM1Spec_sound {step16 p K : ℕ}
    (hp3 : 3 ≤ p) (hdeg : exactDeg step16 p = findSingleDeg step16 p) :
    MDBinSound (exactDeg step16) g_q1 (Real.exp ((step16 : ℝ) / 32)) K
      (mkSingleM1Spec step16 p) [p] := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  set j := findSingleDeg step16 p
  refine singlePrime_mdBinSound (Real.exp_pos _) hdeg rfl ?_ ?_
  · simp [mkSingleM1Spec, div_self hS.ne']
  · simp only [mkSingleM1Spec, List.getD_cons_succ, List.getD_cons_zero]
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have hgq := g_q1_le_inv_add_sqrt2 hp3
    have ht1 : 1 / ((p : ℝ) - 1) ≤ (divCeil S12 (p - 1) : ℝ) / (S12 : ℝ) := by
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := S12) (b := p - 1) (by omega)) hS12.le
      refine (le_of_eq ?_).trans hc
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; field_simp [hS12.ne', hp1.ne']
    have ht2 : Real.sqrt 2 / Real.sqrt ((p : ℝ) - 1) ≤ (sqrtCeil (divCeil (2 * S12 * S12) (p - 1)) : ℝ) / (S12 : ℝ) := by
      rw [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
      have hrad : 2 / ((p : ℝ) - 1) ≤ (divCeil (2 * S12 * S12) (p - 1) : ℝ) / ((S12 : ℝ) ^ 2) := by
        have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 2 * S12 * S12) (b := p - 1) (by omega)) (sq_nonneg (S12 : ℝ))
        refine (le_of_eq ?_).trans hc
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; push_cast; field_simp [hS12.ne', hp1.ne']
      have hsq := (Real.sqrt_le_sqrt hrad).trans_eq (by rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hS12.le])
      exact hsq.trans (div_le_div_of_nonneg_right (sqrtCeil_sound _) hS12.le)
    have hgp : g_q1 p ≤ ((divCeil S12 (p - 1) + sqrtCeil (divCeil (2 * S12 * S12) (p - 1)) : ℕ) : ℝ) / (S12 : ℝ) := by
      rw [Nat.cast_add, add_div]; linarith
    have he := expUB64_sound (2 * j * step16)
    have hpow : g_q1 p / (Real.exp ((step16 : ℝ) / 32)) ^ j = g_q1 p * Real.exp (-((2 * j * step16 : ℕ) : ℝ) / 64) := by
      rw [← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]; congr 2; push_cast; ring
    rw [hpow]
    have hmul := mul_le_mul hgp he (Real.exp_pos _).le (by positivity)
    set gp12 := divCeil S12 (p - 1) + sqrtCeil (divCeil (2 * S12 * S12) (p - 1))
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := gp12 * expUB64 (2 * j * step16) * S) (b := S12 * S12) (by unfold S12; positivity)) hS.le
    exact hmul.trans ((le_of_eq (by push_cast; field_simp [hS.ne', hS12.ne'])).trans hc)
private def SegsValid (step16 jLim kStart jStart : ℕ) (segs : List BinSeg) : Prop :=
  (∀ s ∈ segs, 0 < s.j ∧ s.j < jLim ∧ (s.j - 1) * step16 ≤ s.kA ∧ s.kA < s.kB ∧ s.kB ≤ s.j * step16 ∧
    (if s.isBitmap then 72 ≤ s.kA ∧ s.kB ≤ 272 else 272 ≤ s.kA)) ∧
  (∀ i (hi : i < segs.length),
    (if i = 0 then kStart else (segs[i - 1]'(by omega)).kB) = (segs[i]'hi).kA ∧
    (if i = 0 then jStart else (segs[i - 1]'(by omega)).j) ≤ (segs[i]'hi).j)
private theorem segsValid_cons {step16 jLim kStart jStart j kA kB : ℕ} {bm : Bool} {tl : List BinSeg}
    (hs : 0 < j ∧ j < jLim ∧ (j - 1) * step16 ≤ kA ∧ kA < kB ∧ kB ≤ j * step16 ∧
      (if bm then 72 ≤ kA ∧ kB ≤ 272 else 272 ≤ kA))
    (hk0 : kStart = kA) (hj0 : jStart ≤ j)
    (htl : SegsValid step16 jLim kB j tl) :
    SegsValid step16 jLim kStart jStart ({ j := j, kA := kA, kB := kB, isBitmap := bm } :: tl) := by
  refine ⟨fun t ht => ?_, fun i hi => ?_⟩
  · rcases List.mem_cons.mp ht with rfl | ht'
    · exact hs
    · exact htl.1 t ht'
  · cases i with
    | zero => exact ⟨hk0, hj0⟩
    | succ i' =>
      have hr := htl.2 i' (by simp at hi; omega)
      cases i' with
      | zero => simpa using hr
      | succ i'' => simpa using hr
private theorem mkBmSegs_valid {step16 jLim j kB : ℕ}
    (hj0 : 0 < j) (hjLim : j < jLim) (hkB_le : kB ≤ j * step16) (hkB272 : kB ≤ 272) :
    ∀ (fuel kA jStart : ℕ) (tl : List BinSeg),
      (j - 1) * step16 ≤ kA → 72 ≤ kA → kA ≤ kB → kB - kA ≤ fuel → jStart ≤ j →
      (kA = kB → SegsValid step16 jLim kB jStart tl) →
      SegsValid step16 jLim kB j tl →
      SegsValid step16 jLim kA jStart (mkBmSegs j kB fuel kA ++ tl) := by
  intro fuel
  induction fuel with
  | zero =>
    intro kA jStart tl _ _ hle hfuel _ heq _
    have hk : kA = kB := by omega
    subst hk; simpa [mkBmSegs] using heq rfl
  | succ m ih =>
    intro kA jStart tl hge h72 hle hfuel hjS heq htl
    simp only [mkBmSegs]
    by_cases hdone : kB ≤ kA
    · rw [ite_eq_left hdone, List.nil_append]
      have hk : kA = kB := by omega
      subst hk; exact heq rfl
    · rw [ite_eq_right hdone, List.cons_append]
      set nxt := min kB (kA + 2)
      refine segsValid_cons ⟨hj0, hjLim, hge, by omega, by omega, by simp [h72, show nxt ≤ 272 by omega]⟩ rfl hjS ?_
      exact ih nxt j tl (by omega) (by omega) (by omega) (by omega) le_rfl (fun _ => htl) htl
private theorem mkBmSegs_exists_end {j kB : ℕ} :
    ∀ (fuel kA : ℕ), kA < kB → kB - kA ≤ fuel →
      ∃ (i : ℕ) (hi : i < (mkBmSegs j kB fuel kA).length),
        ((mkBmSegs j kB fuel kA)[i]'hi).j = j ∧
        ((mkBmSegs j kB fuel kA)[i]'hi).kB = kB := by
  intro fuel
  induction fuel with
  | zero => intro kA hlt hfuel; omega
  | succ m ih =>
    intro kA hlt hfuel
    simp only [mkBmSegs, ite_eq_right (by omega : ¬ kB ≤ kA)]
    set nxt := min kB (kA + 2)
    by_cases hlast : nxt = kB
    · exact ⟨0, by simp, rfl, hlast⟩
    · obtain ⟨i', hi', h1', h2'⟩ := ih nxt (by omega) (by omega)
      exact ⟨i' + 1, by simp; omega, h1', h2'⟩
theorem buildBinSegs_valid {step16 jSeed jMax : ℕ} (hstep : 0 < step16)
    (hseed72 : 72 ≤ jSeed * step16) (_hseed272 : jSeed * step16 ≤ 272) (hjm : jSeed ≤ jMax) :
    let segs := buildBinSegs step16 jSeed jMax
    (∀ s ∈ segs, 0 < s.j ∧ s.j ≤ jMax ∧ (s.j - 1) * step16 ≤ s.kA ∧ s.kA < s.kB ∧ s.kB ≤ s.j * step16 ∧
      (if s.isBitmap then 72 ≤ s.kA ∧ s.kB ≤ 272 else 272 ≤ s.kA)) ∧
    (∀ i (hi : i < segs.length),
      (if i = 0 then jSeed * step16 else (segs[i - 1]'(by omega)).kB) = (segs[i]'hi).kA ∧
      (if i = 0 then jSeed else (segs[i - 1]'(by omega)).j) ≤ (segs[i]'hi).j) := by
  have hgo : ∀ (rem j : ℕ), 0 < j → 72 ≤ (j - 1) * step16 →
      SegsValid step16 (j + rem) ((j - 1) * step16) (j - 1) (buildBinSegs.go step16 rem j) := by
    intro rem
    induction rem with
    | zero =>
      intro j _ _; unfold buildBinSegs.go SegsValid
      exact ⟨(fun _ h => nomatch h), (fun i hi => by simp at hi)⟩
    | succ m ih =>
      intro j hj h72
      have hge1 : (j - 1) * step16 + step16 = j * step16 := by
        have : j - 1 + 1 = j := by omega
        calc (j - 1) * step16 + step16 = (j - 1 + 1) * step16 := by ring
          _ = j * step16 := by rw [this]
      have hrec0 := ih (j + 1) (by omega) (by simp only [Nat.add_sub_cancel]; omega)
      simp only [Nat.add_sub_cancel] at hrec0
      have hrec : SegsValid step16 (j + (m + 1)) (j * step16) j (buildBinSegs.go step16 m (j + 1)) :=
        ⟨fun s hs => by have h := hrec0.1 s hs; exact ⟨h.1, by omega, h.2.2⟩, hrec0.2⟩
      unfold buildBinSegs.go; dsimp only
      split_ifs with h1 h2
      · exact mkBmSegs_valid hj (by omega) le_rfl h1 _ ((j - 1) * step16) (j - 1) _ le_rfl h72 (by omega) le_rfl (by omega) (fun hc => by omega) hrec
      · exact segsValid_cons ⟨hj, by omega, le_rfl, by omega, le_rfl, by simp [h2]⟩ rfl (by omega) hrec
      · have htl272 : SegsValid step16 (j + (m + 1)) 272 j
            ({ j := j, kA := 272, kB := j * step16, isBitmap := false } :: buildBinSegs.go step16 m (j + 1)) :=
          segsValid_cons ⟨hj, by omega, by omega, by omega, le_rfl, by simp⟩ rfl le_rfl hrec
        exact mkBmSegs_valid hj (by omega) (by omega) le_rfl _ ((j - 1) * step16) (j - 1) _ le_rfl h72 (by omega) le_rfl (by omega) (fun hc => by omega) htl272
  have h := hgo (jMax - jSeed) (jSeed + 1) (by omega) (by simpa using hseed72)
  refine ⟨fun s hs => ?_, ?_⟩
  · have hr := h.1 s hs
    exact ⟨hr.1, by omega, hr.2.2⟩
  · simpa [buildBinSegs] using h.2
theorem segDensity_sound (H : ChenMidRange.GRH) {s : BinSeg} {bLB bUB : ℕ}
    (hvalid : s.kA < s.kB ∧ (if s.isBitmap then 72 ≤ s.kA ∧ s.kB ≤ 272 else 272 ≤ s.kA))
    (hcap : s.kB ≤ 2 ^ 25 * s.kA)
    (hlb : segDensityLB12 s = some bLB) (hub : segDensityUB12 s = some bUB) :
    (bLB : ℝ) / (S12 : ℝ) ≤ ((primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)).map primeDensity).sum ∧
    ((primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)).map primeDensity).sum ≤ (bUB : ℝ) / (S12 : ℝ) := by
  unfold segDensityLB12 at hlb
  unfold segDensityUB12 at hub
  cases hbm : s.isBitmap
  · simp only [hbm, Bool.false_eq_true, ↓reduceIte] at hvalid hlb hub
    have h1 := Option.some.inj hlb
    have h2 := Option.some.inj hub
    rw [← h1, ← h2]
    have hrh := densityRH12_sound H (a256 := 16 * s.kA) (b256 := 16 * s.kB) (by omega) (by omega) (by omega)
    simpa only [cut256_mul16] using hrh
  · simp only [hbm, ↓reduceIte] at hvalid hlb hub
    have hbd := bitmapDensity_sound hub hlb
    exact ⟨hbd.2.2.2.1, hbd.2.2.2.2⟩
theorem segToGapSpec_sound (H : ChenMidRange.GRH) {step16 rCap K : ℕ} {s : BinSeg} {sp : SwarGapSpec}
    (hstep : 0 < step16) (hrc2 : 2 ≤ rCap)
    (hvalid : 0 < s.j ∧ (s.j - 1) * step16 ≤ s.kA ∧ s.kA < s.kB ∧ s.kB ≤ s.j * step16 ∧
      (if s.isBitmap then 72 ≤ s.kA ∧ s.kB ≤ 272 else 272 ≤ s.kA))
    (hcap : s.kB ≤ 2 ^ 25 * s.kA)
    (hsp : segToGapSpec rCap s = some sp) :
    GapBinSound (exactDeg step16) primeDensityPos K sp (primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  unfold segToGapSpec at hsp
  cases hdu : segDensityUB12 s with
  | none => simp [hdu] at hsp
  | some bUB =>
    simp only [hdu] at hsp
    generalize haM1_def : (if s.isBitmap = true then SmallArithmetic.gridCut s.kA - 1 else 24154951) = aMinus1 at hsp
    set arg12 := bUB + divCeil bUB aMinus1
    by_cases hchk : arg12 ≤ S12 ∧ 2 * bUB ≤ (rCap + 2) * S12
    · rw [ite_eq_left hchk] at hsp
      have hsp_eq := (Option.some.inj hsp).symm
      subst hsp_eq
      have hA_ge : 90 ≤ CellSpec.cut s.kA := by
        have hk72 : 72 ≤ s.kA := by cases hbm : s.isBitmap <;> simp [hbm] at hvalid <;> omega
        have hm : CellSpec.cut 72 ≤ CellSpec.cut s.kA := by
          unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hk72) (by norm_num)))
        rw [cut_72_eq] at hm; omega
      have hdens : ((primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)).map primeDensity).sum ≤ (bUB : ℝ) / (S12 : ℝ) := by
        unfold segDensityUB12 at hdu
        cases hbm : s.isBitmap
        · simp only [hbm, Bool.false_eq_true, ↓reduceIte] at hdu hvalid
          have hb_eq := Option.some.inj hdu
          rw [← hb_eq]
          have hrh := densityRH12_sound H (a256 := 16 * s.kA) (b256 := 16 * s.kB) (by omega) (by omega) (by omega)
          simpa only [cut256_mul16] using hrh.2
        · simp only [hbm, ↓reduceIte] at hdu hvalid
          exact (bitmapDensityUB12_sound hdu).2.2.2
      have haM1_le : aMinus1 ≤ CellSpec.cut s.kA - 1 := by
        rw [← haM1_def]
        cases hbm : s.isBitmap
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [hbm, Bool.false_eq_true, ↓reduceIte] at hvalid
          have := SwitchedPrincipalBridgeProto.cut_ge_24M hvalid.2.2.2.2; omega
        · simp only [↓reduceIte]
          simp only [hbm, ↓reduceIte] at hvalid
          rw [SmallArithmetic.gridCut_eq (by change 72 ≤ s.kA; omega) (by change s.kA ≤ 272; omega)]
      have haM1_pos : 0 < aMinus1 := by
        rw [← haM1_def]
        cases hbm : s.isBitmap
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]
          simp only [hbm, ↓reduceIte] at hvalid
          rw [← SmallArithmetic.gridCut_eq (by change 72 ≤ s.kA; omega) (by change s.kA ≤ 272; omega)]
          omega
      have harg_le : ((bUB : ℝ) / (S12 : ℝ)) * (1 + 1 / ((CellSpec.cut s.kA : ℝ) - 1)) ≤ (arg12 : ℝ) / (S12 : ℝ) := by
        have hA1 : (aMinus1 : ℝ) ≤ (CellSpec.cut s.kA : ℝ) - 1 := by
          have h1 : (aMinus1 : ℝ) ≤ ((CellSpec.cut s.kA - 1 : ℕ) : ℝ) := by exact_mod_cast haM1_le
          rw [Nat.cast_sub (by omega : 1 ≤ CellSpec.cut s.kA), Nat.cast_one] at h1; exact h1
        have hinv : 1 / ((CellSpec.cut s.kA : ℝ) - 1) ≤ 1 / (aMinus1 : ℝ) :=
          one_div_le_one_div_of_le (by exact_mod_cast haM1_pos) hA1
        have hterm : ((bUB : ℝ) / (S12 : ℝ)) * (1 / ((CellSpec.cut s.kA : ℝ) - 1)) ≤ (divCeil bUB aMinus1 : ℝ) / (S12 : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ (bUB : ℝ) / (S12 : ℝ))
          have hc := div_le_div_of_nonneg_right (divCeil_sound (a := bUB) (b := aMinus1) haM1_pos) hS12.le
          exact h1.trans ((le_of_eq (by ring)).trans hc)
        dsimp only [arg12]; rw [Nat.cast_add, add_div]; linarith
      have hcongr_p : ∀ p ∈ primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB), primeDensityPos p = primeDensity p := fun p hp => by
        have := (mem_primeBinList.mp hp).1; unfold primeDensityPos; rw [ite_eq_left (by omega)]
      have hdens_pos : ((primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)).map primeDensityPos).sum ≤ (bUB : ℝ) / (S12 : ℝ) := by
        rwa [List.map_congr_left hcongr_p]
      have hV_lb : Real.exp (-((arg12 : ℝ) / (S12 : ℝ))) ≤
          sieveProduct primeDensityPos (primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)) := by
        rw [sieveProduct_congr_g _ hcongr_p]
        have h1 := sieveProduct_ge_exp_neg (by omega : 3 ≤ CellSpec.cut s.kA) _
          (fun p hp => (mem_primeBinList.mp hp).1) hdens
        refine (Real.exp_le_exp.mpr ?_).trans h1
        linarith
      have hinvV : 1 / Real.exp (-((arg12 : ℝ) / (S12 : ℝ))) ≤ (expSmallPosUB12 arg12 : ℝ) / (S12 : ℝ) := by
        rw [one_div, ← Real.exp_neg, neg_neg]
        exact expSmallPosUB12_sound hchk.1
      refine mkGapSpecFromWt_sound primeDensityPos_nonneg
        (B_ub := (bUB : ℝ) / (S12 : ℝ)) (V_lb := Real.exp (-((arg12 : ℝ) / (S12 : ℝ))))
        (by positivity) (Real.exp_pos _) (fun p hp => ?_) hrc2 hdens_pos le_rfl hV_lb hinvV hchk.2
      obtain ⟨hpA, hpB, _⟩ := mem_primeBinList.mp hp
      refine ⟨exactDeg_eq_of_subcut hstep hvalid.1 hvalid.2.1 hvalid.2.2.2.1 hpA hpB, ?_⟩
      rw [hcongr_p p hp]; unfold primeDensity
      have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
      exact (div_lt_one (by linarith)).mpr (by linarith)
    · rw [ite_eq_right hchk] at hsp; simp at hsp
theorem segToM0Spec_sound (H : ChenMidRange.GRH) {step16 rCap K : ℕ} {s : BinSeg} {sp : SwarMDSpec}
    (hstep : 0 < step16)
    (hvalid : 0 < s.j ∧ (s.j - 1) * step16 ≤ s.kA ∧ s.kA < s.kB ∧ s.kB ≤ s.j * step16 ∧
      (if s.isBitmap then 72 ≤ s.kA ∧ s.kB ≤ 272 else 272 ≤ s.kA))
    (hsp : segToM0Spec step16 rCap s = some sp) :
    MDBinSound (exactDeg step16) (fun _ => (1 : ℝ)) (Real.exp ((step16 : ℝ) / 16)) K sp
      (primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hdeg : ∀ p ∈ primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB), exactDeg step16 p = s.j := fun p hp => by
    obtain ⟨hpA, hpB, _⟩ := mem_primeBinList.mp hp
    exact exactDeg_eq_of_subcut hstep hvalid.1 hvalid.2.1 hvalid.2.2.2.1 hpA hpB
  have hsum1 : ((primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)).map (fun _ => (1 : ℝ))).sum =
      ((primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)).length : ℝ) := by
    simp
  unfold segToM0Spec at hsp; dsimp only at hsp
  cases hbm : s.isBitmap
  · simp only [hbm, Bool.false_eq_true, ↓reduceIte, snMO_eq] at hvalid hsp
    split_ifs at hsp with hrat
    have hsp_eq := (Option.some.inj hsp).symm; subst hsp_eq
    refine mkMDSpecFromWt_sound (fun _ => zero_le_one) (Real.exp_pos _) hdeg ?_ hrat
    rw [hsum1, ← Real.exp_nat_mul]
    have hpow_le : Real.exp ((s.kB : ℝ) / 16) ≤ Real.exp ((s.j : ℝ) * ((step16 : ℝ) / 16)) := by
      refine Real.exp_le_exp.mpr ?_
      have : (s.kB : ℝ) ≤ ((s.j * step16 : ℕ) : ℝ) := by exact_mod_cast hvalid.2.2.2.1
      push_cast at this; linarith
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.exp_pos _) hpow_le).trans
      (cardDivExpRH12_sound H hvalid.2.2.2.2 hvalid.2.2.1)
  · simp only [hbm, ↓reduceIte] at hvalid hsp
    cases hc : bitmapCard s.kA s.kB with
    | none => simp [hc] at hsp
    | some C =>
      simp only [hc, snMO_eq] at hsp
      split_ifs at hsp with hrat
      have hsp_eq := (Option.some.inj hsp).symm; subst hsp_eq
      have hlen := (bitmapCard_sound hc).2.2.2
      refine mkMDSpecFromWt_sound (fun _ => zero_le_one) (Real.exp_pos _) hdeg ?_ hrat
      rw [hsum1, hlen, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
      have he := expUB64_sound (4 * s.j * step16)
      have harg : -((4 * s.j * step16 : ℕ) : ℝ) / 64 = -((s.j : ℝ) * ((step16 : ℝ) / 16)) := by
        push_cast; ring
      rw [harg] at he
      exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg C)).trans_eq (by rw [Nat.cast_mul, mul_div_assoc])
theorem segToM1Spec_sound (H : ChenMidRange.GRH) {step16 rCap K : ℕ} {s : BinSeg} {sp : SwarMDSpec}
    (hstep : 0 < step16)
    (hvalid : 0 < s.j ∧ (s.j - 1) * step16 ≤ s.kA ∧ s.kA < s.kB ∧ s.kB ≤ s.j * step16 ∧
      (if s.isBitmap then 72 ≤ s.kA ∧ s.kB ≤ 272 else 272 ≤ s.kA))
    (hcap : s.kB ≤ 2 ^ 25 * s.kA)
    (hsp : segToM1Spec step16 rCap s = some sp) :
    MDBinSound (exactDeg step16) g_q1Pos (Real.exp ((step16 : ℝ) / 32)) K sp
      (primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hdeg : ∀ p ∈ primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB), exactDeg step16 p = s.j := fun p hp => by
    obtain ⟨hpA, hpB, _⟩ := mem_primeBinList.mp hp
    exact exactDeg_eq_of_subcut hstep hvalid.1 hvalid.2.1 hvalid.2.2.2.1 hpA hpB
  have hA_ge : 90 ≤ CellSpec.cut s.kA := by
    have hk72 : 72 ≤ s.kA := by cases hbm : s.isBitmap <;> simp [hbm] at hvalid <;> omega
    have hm : CellSpec.cut 72 ≤ CellSpec.cut s.kA := by
      unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hk72) (by norm_num)))
    rw [cut_72_eq] at hm; omega
  have hcongr_g : ∀ p ∈ primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB), g_q1Pos p = g_q1 p := fun p hp => by
    have := (mem_primeBinList.mp hp).1; unfold g_q1Pos; rw [ite_eq_left (by omega)]
  unfold segToM1Spec at hsp; dsimp only at hsp
  cases hbm : s.isBitmap
  · simp only [hbm, Bool.false_eq_true, ↓reduceIte, snMO_eq] at hvalid hsp
    split_ifs at hsp with hrat
    have hsp_eq := (Option.some.inj hsp).symm; subst hsp_eq
    refine mkMDSpecFromWt_sound g_q1Pos_nonneg (Real.exp_pos _) hdeg ?_ hrat
    rw [List.map_congr_left hcongr_g, ← Real.exp_nat_mul]
    have hpow_le : Real.exp ((s.kB : ℝ) / 32) ≤ Real.exp ((s.j : ℝ) * ((step16 : ℝ) / 32)) := by
      refine Real.exp_le_exp.mpr ?_
      have : (s.kB : ℝ) ≤ ((s.j * step16 : ℕ) : ℝ) := by exact_mod_cast hvalid.2.2.2.1
      push_cast at this; linarith
    have hsum_nn : 0 ≤ ((primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)).map g_q1).sum := by
      rw [← List.map_congr_left hcongr_g]
      exact List.sum_nonneg fun x hx => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact g_q1Pos_nonneg q
    exact (div_le_div_of_nonneg_left hsum_nn (Real.exp_pos _) hpow_le).trans
      (gq1DivExpRH12_sound H hvalid.2.2.2.2 hvalid.2.2.1 hcap)
  · simp only [hbm, ↓reduceIte] at hvalid hsp
    cases hdu : bitmapDensityUB12 s.kA s.kB with
    | none => simp [hdu] at hsp
    | some bUB =>
      cases hc : bitmapCard s.kA s.kB with
      | none => simp [hdu, hc] at hsp
      | some C =>
        simp only [hdu, hc, snMO_eq] at hsp
        split_ifs at hsp with hrat
        have hsp_eq := (Option.some.inj hsp).symm; subst hsp_eq
        have hlen := (bitmapCard_sound hc).2.2.2
        have hdens : ((primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)).map primeDensity).sum ≤ (bUB : ℝ) / (S12 : ℝ) :=
          (bitmapDensityUB12_sound hdu).2.2.2
        have hgq := primeBinList_gq1_sum_ub (by omega : 2 ≤ CellSpec.cut s.kA) hdens
        dsimp only at hgq; rw [hlen] at hgq
        have hsq : Real.sqrt (2 * (C : ℝ) * ((bUB : ℝ) / (S12 : ℝ))) ≤ (sqrtCeil (2 * C * bUB * S12) : ℝ) / (S12 : ℝ) := by
          have hrew : 2 * (C : ℝ) * ((bUB : ℝ) / (S12 : ℝ)) = ((2 * C * bUB * S12 : ℕ) : ℝ) / ((S12 : ℝ) ^ 2) := by
            push_cast; field_simp [hS12.ne']
          rw [hrew, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hS12.le]
          exact div_le_div_of_nonneg_right (sqrtCeil_sound _) hS12.le
        have hsum_le : ((primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)).map g_q1Pos).sum ≤
            ((bUB + sqrtCeil (2 * C * bUB * S12) : ℕ) : ℝ) / (S12 : ℝ) := by
          rw [List.map_congr_left hcongr_g, Nat.cast_add, add_div]; linarith
        refine mkMDSpecFromWt_sound g_q1Pos_nonneg (Real.exp_pos _) hdeg ?_ hrat
        rw [← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
        have he := expUB64_sound (2 * s.j * step16)
        have harg : -((2 * s.j * step16 : ℕ) : ℝ) / 64 = -((s.j : ℝ) * ((step16 : ℝ) / 32)) := by
          push_cast; ring
        rw [harg] at he
        set gq12 := bUB + sqrtCeil (2 * C * bUB * S12)
        have hmul := mul_le_mul hsum_le he (Real.exp_pos _).le (by positivity)
        have hcl := div_le_div_of_nonneg_right (divCeil_sound (a := gq12 * expUB64 (2 * s.j * step16)) (b := S12) (by unfold S12; decide)) hS12.le
        exact hmul.trans ((le_of_eq (by push_cast; ring)).trans hcl)
theorem seedVolBoundsLoop_sound :
    ∀ (ps : List ℕ) (vLB vUB : ℕ) (V : ℝ),
      (∀ p ∈ ps, 3 ≤ p) →
      (vLB : ℝ) / (S12 : ℝ) ≤ V → V ≤ (vUB : ℝ) / (S12 : ℝ) →
      let res := seedVolBoundsLoop ps vLB vUB
      (res.1 : ℝ) / (S12 : ℝ) ≤ V * sieveProduct primeDensity ps ∧
      V * sieveProduct primeDensity ps ≤ (res.2 : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  intro ps
  induction ps with
  | nil => intro vLB vUB V _ h1 h2; simpa [seedVolBoundsLoop, sieveProduct] using And.intro h1 h2
  | cons p rest ih =>
    intro vLB vUB V hpr h1 h2
    have hp3 : 3 ≤ p := hpr p List.mem_cons_self
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have hfac : 1 - primeDensity p = ((p - 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      unfold primeDensity
      rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_sub (by omega : 1 ≤ p)]
      push_cast; field_simp [hp1_pos.ne']; ring
    have hfac_nn : 0 ≤ 1 - primeDensity p := by rw [hfac]; positivity
    have hlo : (((vLB * (p - 2)) / (p - 1) : ℕ) : ℝ) / (S12 : ℝ) ≤ V * (1 - primeDensity p) := by
      have hf := div_le_div_of_nonneg_right (divFloor_sound (a := vLB * (p - 2)) (b := p - 1) (by omega)) hS12.le
      rw [hfac]
      exact hf.trans ((le_of_eq (by push_cast; ring)).trans (mul_le_mul_of_nonneg_right h1 (by positivity)))
    have hhi : V * (1 - primeDensity p) ≤ (divCeil (vUB * (p - 2)) (p - 1) : ℝ) / (S12 : ℝ) := by
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := vUB * (p - 2)) (b := p - 1) (by omega)) hS12.le
      rw [hfac]
      exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ((le_of_eq (by push_cast; ring)).trans hc)
    have hrec := ih _ _ (V * (1 - primeDensity p)) (fun q hq => hpr q (List.mem_cons_of_mem _ hq)) hlo hhi
    simpa only [seedVolBoundsLoop, sieveProduct, mul_assoc] using hrec
theorem seedVolBounds_sound {z : ℕ} (hz : z ≤ 1368) :
    let res := seedVolBoundsLoop (fastSievePrimes z) S12 S12
    (res.1 : ℝ) / (S12 : ℝ) ≤ CellSpec.volume z ∧ CellSpec.volume z ≤ (res.2 : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have heq := sievePrimes_eq_fast hz
  have hpr : ∀ p ∈ fastSievePrimes z, 3 ≤ p := fun p hp => by
    rw [← heq] at hp; have := (mem_sievePrimes.mp hp).1.1; omega
  have h := seedVolBoundsLoop_sound (fastSievePrimes z) S12 S12 1 hpr
    (by rw [div_self hS12.ne']) (by rw [div_self hS12.ne'])
  have hV : sieveProduct primeDensity (fastSievePrimes z) = CellSpec.volume z := by
    rw [← heq, sieveProduct_sievePrimes_eq_volume]
  rw [one_mul, hV] at h
  exact h
theorem volJumpRH_sound (H : ChenMidRange.GRH) :
    ∀ (fuel vLB vUB curK targetK resLB resUB : ℕ),
      272 ≤ curK → curK ≤ targetK →
      (vLB : ℝ) / (S12 : ℝ) ≤ CellSpec.volume (CellSpec.cut curK) →
      CellSpec.volume (CellSpec.cut curK) ≤ (vUB : ℝ) / (S12 : ℝ) →
      volJumpRH vLB vUB curK targetK fuel = some (resLB, resUB) →
      (resLB : ℝ) / (S12 : ℝ) ≤ CellSpec.volume (CellSpec.cut targetK) ∧
      CellSpec.volume (CellSpec.cut targetK) ≤ (resUB : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  intro fuel
  induction fuel with
  | zero =>
    intro vLB vUB curK targetK resLB resUB _ hle hVlb hVub h
    simp only [volJumpRH] at h
    split_ifs at h with hdone
    have hk : curK = targetK := by omega
    have hp := Prod.mk.inj (Option.some.inj h)
    rw [← hk, ← hp.1, ← hp.2]
    exact ⟨hVlb, hVub⟩
  | succ m ih =>
    intro vLB vUB curK targetK resLB resUB h272 hle hVlb hVub h
    simp only [volJumpRH] at h
    by_cases hdone : targetK ≤ curK
    · rw [ite_eq_left hdone] at h
      have hk : curK = targetK := by omega
      have hp := Prod.mk.inj (Option.some.inj h)
      rw [← hk, ← hp.1, ← hp.2]
      exact ⟨hVlb, hVub⟩
    · rw [ite_eq_right hdone] at h
      set nxtK := min targetK ((3 * curK) / 2)
      set bLB := densityRH_LB12 (16 * curK) (16 * nxtK)
      set bUB := densityRH_UB12 (16 * curK) (16 * nxtK)
      set arg12 := bUB + divCeil bUB 24154951
      by_cases harg : arg12 ≤ S12
      · rw [show (!(decide (arg12 ≤ S12))) = false by simp [harg], ite_eq_right (by decide)] at h
        have hlt : curK < nxtK := by omega
        have hrh := densityRH12_sound H (a256 := 16 * curK) (b256 := 16 * nxtK) (by omega) (by omega) (by omega)
        rw [cut256_mul16, cut256_mul16] at hrh
        have hA24 := SwitchedPrincipalBridgeProto.cut_ge_24M h272
        have hAB_cut : CellSpec.cut curK ≤ CellSpec.cut nxtK := by
          unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) (by norm_num)))
        have hvstep := volume_step_bounds (by omega : 3 ≤ CellSpec.cut curK) hAB_cut hrh.1 hrh.2
        have harg_le : ((bUB : ℝ) / (S12 : ℝ)) * (1 + 1 / ((CellSpec.cut curK : ℝ) - 1)) ≤ (arg12 : ℝ) / (S12 : ℝ) := by
          have hA1 : (24154951 : ℝ) ≤ (CellSpec.cut curK : ℝ) - 1 := by
            have : (24154952 : ℝ) ≤ (CellSpec.cut curK : ℝ) := by exact_mod_cast hA24
            linarith
          have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 24154951) hA1
          have hterm : ((bUB : ℝ) / (S12 : ℝ)) * (1 / ((CellSpec.cut curK : ℝ) - 1)) ≤ (divCeil bUB 24154951 : ℝ) / (S12 : ℝ) :=
            (mul_le_mul_of_nonneg_left hinv (by positivity)).trans
              ((le_of_eq (by ring)).trans (div_le_div_of_nonneg_right (divCeil_sound (a := bUB) (b := 24154951) (by decide)) hS12.le))
          dsimp only [arg12]; rw [Nat.cast_add, add_div]; linarith
        have hePos_pos : 0 < expSmallPosUB12 arg12 := by unfold expSmallPosUB12; dsimp only; unfold S12; omega
        have heLB_pos : 0 < expSmallPosLB12 bLB := by unfold expSmallPosLB12; dsimp only; unfold S12; omega
        have hVlb' : (((vLB * S12) / expSmallPosUB12 arg12 : ℕ) : ℝ) / (S12 : ℝ) ≤ CellSpec.volume (CellSpec.cut nxtK) := by
          have hf := div_le_div_of_nonneg_right (divFloor_sound (a := vLB * S12) (b := expSmallPosUB12 arg12) hePos_pos) hS12.le
          have hinv : (S12 : ℝ) / (expSmallPosUB12 arg12 : ℝ) ≤ Real.exp (-((arg12 : ℝ) / (S12 : ℝ))) := by
            rw [Real.exp_neg, ← one_div]
            have h1 := expSmallPosUB12_sound harg
            rw [div_le_div_iff₀ (by exact_mod_cast hePos_pos) (Real.exp_pos _), one_mul, mul_comm]
            exact (le_div_iff₀ hS12).mp h1
          have h2 : (((vLB * S12) / expSmallPosUB12 arg12 : ℕ) : ℝ) / (S12 : ℝ) ≤
              ((vLB : ℝ) / (S12 : ℝ)) * Real.exp (-((arg12 : ℝ) / (S12 : ℝ))) :=
            hf.trans ((le_of_eq (by push_cast; field_simp [hS12.ne', (show (expSmallPosUB12 arg12 : ℝ) ≠ 0 by exact_mod_cast hePos_pos.ne')])).trans
              (mul_le_mul_of_nonneg_left hinv (by positivity)))
          exact h2.trans ((mul_le_mul hVlb (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
            (by exact (by positivity : (0 : ℝ) ≤ (vLB : ℝ) / (S12 : ℝ)).trans hVlb)).trans hvstep.1)
        have hVub' : CellSpec.volume (CellSpec.cut nxtK) ≤ (divCeil (vUB * S12) (expSmallPosLB12 bLB) : ℝ) / (S12 : ℝ) := by
          have hc := div_le_div_of_nonneg_right (divCeil_sound (a := vUB * S12) (b := expSmallPosLB12 bLB) heLB_pos) hS12.le
          have hinv : Real.exp (-((bLB : ℝ) / (S12 : ℝ))) ≤ (S12 : ℝ) / (expSmallPosLB12 bLB : ℝ) := by
            rw [Real.exp_neg, ← one_div]
            have h1 := expSmallPosLB12_sound bLB
            rw [div_le_div_iff₀ (Real.exp_pos _) (by exact_mod_cast heLB_pos), one_mul, mul_comm]
            exact (div_le_iff₀ hS12).mp h1
          have h1 := hvstep.2.trans (mul_le_mul hVub hinv (Real.exp_pos _).le (by positivity))
          exact h1.trans ((le_of_eq (by push_cast; field_simp [hS12.ne', (show (expSmallPosLB12 bLB : ℝ) ≠ 0 by exact_mod_cast heLB_pos.ne')])).trans hc)
        exact ih _ _ nxtK targetK resLB resUB (by omega) (by omega) hVlb' hVub' h
      · rw [show (!(decide (arg12 ≤ S12))) = true by simp [harg], ite_eq_left rfl] at h; simp at h
theorem scanBmVol_sound (H : ChenMidRange.GRH) {step16 : ℕ} (snaps : List VolSnap) :
    ∀ (segs : List BinSeg) (kCur vLB vUB : ℕ),
      (∀ s ∈ segs, s.kA < s.kB ∧ s.kB ≤ 2 ^ 25 * s.kA ∧
        (if s.isBitmap then 72 ≤ s.kA ∧ s.kB ≤ 272 else 272 ≤ s.kA)) →
      (∀ i (hi : i < segs.length), (if i = 0 then kCur else (segs[i - 1]'(by omega)).kB) = (segs[i]'hi).kA) →
      (vLB : ℝ) / (S12 : ℝ) ≤ CellSpec.volume (CellSpec.cut kCur) →
      CellSpec.volume (CellSpec.cut kCur) ≤ (vUB : ℝ) / (S12 : ℝ) →
      (scanBmVol step16 snaps segs kCur vLB vUB).1 = true →
      (∀ s ∈ segs, s.isBitmap = true → s.kB = s.j * step16 →
        ∀ sn ∈ snaps, sn.jz = s.j →
          (sn.volLB12 : ℝ) / (S12 : ℝ) ≤ CellSpec.volume (CellSpec.cut (sn.jz * step16)) ∧
          CellSpec.volume (CellSpec.cut (sn.jz * step16)) ≤ (sn.volUB12 : ℝ) / (S12 : ℝ)) ∧
      (∀ v272LB v272UB, (scanBmVol step16 snaps segs kCur vLB vUB).2 = some (v272LB, v272UB) →
        (v272LB : ℝ) / (S12 : ℝ) ≤ CellSpec.volume (CellSpec.cut 272) ∧
        CellSpec.volume (CellSpec.cut 272) ≤ (v272UB : ℝ) / (S12 : ℝ)) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hchain_mono : ∀ (L : List BinSeg) (k0 : ℕ),
      (∀ s ∈ L, s.kA < s.kB) →
      (∀ i (hi : i < L.length), (if i = 0 then k0 else (L[i - 1]'(by omega)).kB) = (L[i]'hi).kA) →
      ∀ s ∈ L, k0 ≤ s.kA := by
    intro L
    induction L with
    | nil => intro _ _ _ _ hs; nomatch hs
    | cons a t ih =>
      intro k0 hall hch s hs
      have h0 : k0 = a.kA := by have := hch 0 (by simp); simpa using this
      have hab : a.kA < a.kB := hall a List.mem_cons_self
      rcases List.mem_cons.mp hs with rfl | hs'
      · omega
      · have hr := ih a.kB (fun u hu => hall u (List.mem_cons_of_mem _ hu))
          (fun i hi => by have := hch (i + 1) (by simp; omega); cases i <;> simpa using this) s hs'
        omega
  intro segs
  induction segs with
  | nil =>
    intro kCur vLB vUB _ _ hVlb hVub _
    constructor
    · intro _ hs; nomatch hs
    · intro v272LB v272UB h2
      unfold scanBmVol at h2
      by_cases h272 : kCur = 272
      · subst h272; simp only [beq_self_eq_true, ↓reduceIte] at h2
        have hp := Prod.mk.inj (Option.some.inj h2)
        rw [← hp.1, ← hp.2]; exact ⟨hVlb, hVub⟩
      · rw [beq_false_of_ne h272, ite_eq_right (by decide)] at h2; simp at h2
  | cons s rest ih =>
    intro kCur vLB vUB hall hchain hVlb hVub hchk
    have hs_val := hall s List.mem_cons_self
    have hkCur : kCur = s.kA := by have h0 := hchain 0 (by simp); simpa using h0
    subst hkCur
    by_cases h272 : s.kA = 272
    · constructor
      · intro t ht hbm
        have hge : 272 ≤ t.kA := by
          have := hchain_mono (s :: rest) s.kA (fun u hu => (hall u hu).1) hchain t ht
          omega
        have htv := hall t ht
        simp only [hbm, ↓reduceIte] at htv
        omega
      · intro v272LB v272UB h2
        unfold scanBmVol at h2
        rw [h272, beq_self_eq_true, ite_eq_left rfl] at h2
        have hp := Prod.mk.inj (Option.some.inj h2)
        rw [← hp.1, ← hp.2, ← h272]; exact ⟨hVlb, hVub⟩
    · by_cases hbm : s.isBitmap = true
      · have hne272 : (s.kA == 272) = false := beq_false_of_ne h272
        have hchk' := hchk
        unfold scanBmVol at hchk'
        rw [hne272, ite_eq_right (by decide)] at hchk'
        dsimp only at hchk'
        rw [hbm] at hchk'
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk'
        cases hdl : segDensityLB12 s with
        | none => simp [hdl] at hchk'
        | some bLB =>
          cases hdu : segDensityUB12 s with
          | none => simp [hdl, hdu] at hchk'
          | some bUB =>
            simp only [hdl, hdu] at hchk'
            set arg12 := bUB + divCeil bUB (SmallArithmetic.gridCut s.kA - 1)
            by_cases harg : arg12 ≤ S12
            · rw [show (!(decide (arg12 ≤ S12))) = false by simp [harg], ite_eq_right (by decide)] at hchk'
              simp only [Bool.and_eq_true] at hchk'
              obtain ⟨hokSnap, hrecChk⟩ := hchk'
              have hdens := segDensity_sound H ⟨hs_val.1, hs_val.2.2⟩ hs_val.2.1 hdl hdu
              have hs_bm := hs_val.2.2; simp only [hbm, ↓reduceIte] at hs_bm
              have hA90 : 90 ≤ CellSpec.cut s.kA := by
                have hm : CellSpec.cut 72 ≤ CellSpec.cut s.kA := by
                  unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hs_bm.1) (by norm_num)))
                rw [cut_72_eq] at hm; omega
              have hAB_cut : CellSpec.cut s.kA ≤ CellSpec.cut s.kB := by
                unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hs_val.1.le) (by norm_num)))
              have hvstep := volume_step_bounds (by omega : 3 ≤ CellSpec.cut s.kA) hAB_cut hdens.1 hdens.2
              have hcutA : CellSpec.cut s.kA = SmallArithmetic.gridCut s.kA :=
                SmallArithmetic.gridCut_eq (by change 72 ≤ s.kA; omega) (by change s.kA ≤ 272; omega)
              have haM1_pos : 0 < SmallArithmetic.gridCut s.kA - 1 := by omega
              have harg_le : ((bUB : ℝ) / (S12 : ℝ)) * (1 + 1 / ((CellSpec.cut s.kA : ℝ) - 1)) ≤ (arg12 : ℝ) / (S12 : ℝ) := by
                have hA1 : ((SmallArithmetic.gridCut s.kA - 1 : ℕ) : ℝ) = (CellSpec.cut s.kA : ℝ) - 1 := by
                  rw [hcutA, Nat.cast_sub (by omega : 1 ≤ SmallArithmetic.gridCut s.kA), Nat.cast_one]
                have hterm : ((bUB : ℝ) / (S12 : ℝ)) * (1 / ((CellSpec.cut s.kA : ℝ) - 1)) ≤
                    (divCeil bUB (SmallArithmetic.gridCut s.kA - 1) : ℝ) / (S12 : ℝ) := by
                  rw [← hA1]
                  exact (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right (divCeil_sound (a := bUB) (b := SmallArithmetic.gridCut s.kA - 1) haM1_pos) hS12.le)
                dsimp only [arg12]; rw [Nat.cast_add, add_div]; linarith
              have hePos_pos : 0 < expSmallPosUB12 arg12 := by unfold expSmallPosUB12; dsimp only; unfold S12; omega
              have heLB_pos : 0 < expSmallPosLB12 bLB := by unfold expSmallPosLB12; dsimp only; unfold S12; omega
              have hVlb' : (((vLB * S12) / expSmallPosUB12 arg12 : ℕ) : ℝ) / (S12 : ℝ) ≤ CellSpec.volume (CellSpec.cut s.kB) := by
                have hf := div_le_div_of_nonneg_right (divFloor_sound (a := vLB * S12) (b := expSmallPosUB12 arg12) hePos_pos) hS12.le
                have hinv : (S12 : ℝ) / (expSmallPosUB12 arg12 : ℝ) ≤ Real.exp (-((arg12 : ℝ) / (S12 : ℝ))) := by
                  rw [Real.exp_neg, ← one_div]
                  have h1 := expSmallPosUB12_sound harg
                  rw [div_le_div_iff₀ (by exact_mod_cast hePos_pos) (Real.exp_pos _), one_mul, mul_comm]
                  exact (le_div_iff₀ hS12).mp h1
                have h2 : (((vLB * S12) / expSmallPosUB12 arg12 : ℕ) : ℝ) / (S12 : ℝ) ≤
                    ((vLB : ℝ) / (S12 : ℝ)) * Real.exp (-((arg12 : ℝ) / (S12 : ℝ))) :=
                  hf.trans ((le_of_eq (by push_cast; field_simp [hS12.ne', (show (expSmallPosUB12 arg12 : ℝ) ≠ 0 by exact_mod_cast hePos_pos.ne')])).trans
                    (mul_le_mul_of_nonneg_left hinv (by positivity)))
                exact h2.trans ((mul_le_mul hVlb (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
                  (by exact (by positivity : (0 : ℝ) ≤ (vLB : ℝ) / (S12 : ℝ)).trans hVlb)).trans hvstep.1)
              have hVub' : CellSpec.volume (CellSpec.cut s.kB) ≤ (divCeil (vUB * S12) (expSmallPosLB12 bLB) : ℝ) / (S12 : ℝ) := by
                have hc := div_le_div_of_nonneg_right (divCeil_sound (a := vUB * S12) (b := expSmallPosLB12 bLB) heLB_pos) hS12.le
                have hinv : Real.exp (-((bLB : ℝ) / (S12 : ℝ))) ≤ (S12 : ℝ) / (expSmallPosLB12 bLB : ℝ) := by
                  rw [Real.exp_neg, ← one_div]
                  have h1 := expSmallPosLB12_sound bLB
                  rw [div_le_div_iff₀ (Real.exp_pos _) (by exact_mod_cast heLB_pos), one_mul, mul_comm]
                  exact (div_le_iff₀ hS12).mp h1
                have h1 := hvstep.2.trans (mul_le_mul hVub hinv (Real.exp_pos _).le (by positivity))
                exact h1.trans ((le_of_eq (by push_cast; field_simp [hS12.ne', (show (expSmallPosLB12 bLB : ℝ) ≠ 0 by exact_mod_cast heLB_pos.ne')])).trans hc)
              have hrest := ih s.kB _ _ (fun t ht => hall t (List.mem_cons_of_mem _ ht)) (fun i hi => by
                have h := hchain (i + 1) (by simp; omega)
                cases i <;> simpa using h) hVlb' hVub' hrecChk
              constructor
              · intro t ht htbm htB sn hsn hsnj
                rcases List.mem_cons.mp ht with rfl | ht'
                · rw [htB, beq_self_eq_true, ite_eq_left rfl] at hokSnap
                  have hs_ok := List.all_eq_true.mp hokSnap sn hsn
                  rw [hsnj, beq_self_eq_true, ite_eq_left rfl] at hs_ok
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs_ok
                  rw [hsnj, ← htB]
                  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hs_ok.1) hS12.le).trans hVlb',
                    hVub'.trans (div_le_div_of_nonneg_right (by exact_mod_cast hs_ok.2) hS12.le)⟩
                · exact hrest.1 t ht' htbm htB sn hsn hsnj
              · intro v272LB v272UB h2
                unfold scanBmVol at h2
                rw [hne272, ite_eq_right (by decide)] at h2
                dsimp only at h2
                rw [hbm] at h2
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdl, hdu] at h2
                rw [show (!(decide (arg12 ≤ S12))) = false by simp [harg], ite_eq_right (by decide)] at h2
                exact hrest.2 v272LB v272UB h2
            · rw [show (!(decide (arg12 ≤ S12))) = true by simp [harg], ite_eq_left rfl] at hchk'; simp at hchk'
      · have hbmF : s.isBitmap = false := Bool.eq_false_iff.mpr hbm
        have h272_le : 272 ≤ s.kA := by have := hs_val.2.2; simp only [hbmF, Bool.false_eq_true, ↓reduceIte] at this; exact this
        constructor
        · intro t ht htbm
          have hge := hchain_mono (s :: rest) s.kA (fun u hu => (hall u hu).1) hchain t ht
          have htv := hall t ht; simp only [htbm, ↓reduceIte] at htv
          omega
        · intro v272LB v272UB h2
          unfold scanBmVol at h2
          rw [beq_false_of_ne h272, ite_eq_right (by decide)] at h2
          dsimp only at h2
          rw [hbmF] at h2
          simp at h2
def checkInitMDListsDeg (K limM limD : ℕ) (deg : ℕ → ℕ) (eNum eDen : ℕ) (isQ1 : Bool) : Bool :=
  let tblT := SwitchedHead19TableProto.buildHeadTable19 deg true
  let tblF := SwitchedHead19TableProto.buildHeadTable19 deg false
  let pT := mkHeadMDListAux tblT (SwitchedHead19TableProto.maxThr19 deg true) eNum eDen isQ1 (K + 1) 0 (invPowVal eNum eDen 0)
  let pF := mkHeadMDListAux tblF (SwitchedHead19TableProto.maxThr19 deg false) eNum eDen isQ1 (K + 1) 0 (invPowVal eNum eDen 0)
  let uM := 1 <<< limM
  let uD := 1 <<< limD
  pT.1.all (· < uM) && pF.1.all (· < uM) && pT.2.all (· < uD) && pF.2.all (· < uD)
def checkInitMDLists (K limM limD step16 eNum eDen : ℕ) (isQ1 : Bool) : Bool :=
  checkInitMDListsDeg K limM limD (smallDeg19 step16) eNum eDen isQ1
def runMDStreamTuple (M : SwarMDMasks) (steps : List (SwarMDSpec × List MDQuery))
    (st : ℕ × ℕ × ℕ × ℕ) : Bool :=
  runMDStream M steps st.1 st.2.1 st.2.2.1 st.2.2.2
private theorem snD_eq {α : Type} (n : ℕ) (k : ℕ → α) : snD n k = k n := by
  cases n <;> rfl
private theorem mkDeg7_eq {α : Type} (step16 : ℕ) (k : (ℕ → ℕ) → α) :
    mkDeg7 step16 k = k (smallDeg19 step16) := by
  unfold mkDeg7; simp only [snD_eq]; rfl
private theorem invPowVal_one_step {eNum eDen : ℕ} (hEd : 0 < eDen) (hle : eDen ≤ eNum) :
    (1 * eDen + eNum - 1) / eNum = 1 := by
  have hEn : 0 < eNum := lt_of_lt_of_le hEd hle
  rw [Nat.one_mul]
  have hge : 1 ≤ (eDen + eNum - 1) / eNum := (Nat.le_div_iff_mul_le hEn).mpr (by omega)
  have hlt : (eDen + eNum - 1) / eNum < 2 := (Nat.div_lt_iff_lt_mul hEn).mpr (by omega)
  omega
private theorem mkHeadMDListAux_plateau (tbl : List SwitchedHead19TableProto.Head19Entry) (maxT eNum eDen : ℕ) (isQ1 : Bool)
    (hEd : 0 < eDen) (hle : eDen ≤ eNum) :
    ∀ (rem k : ℕ), maxT ≤ k →
      let eL := SwitchedHead19TableProto.lookupHeadTable19 tbl maxT maxT
      let den := if isQ1 then 16588800000 * S else 1658880 * S
      let mVal := ((if isQ1 then eL.m1 else eL.m0) * 1 + den - 1) / den
      let dVal := ((if isQ1 then eL.d1 else eL.d0) * 1 + den - 1) / den
      mkHeadMDListAux tbl maxT eNum eDen isQ1 rem k 1 = (List.replicate rem mVal, List.replicate rem dVal) := by
  intro rem; induction rem with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro k hk; dsimp only [mkHeadMDListAux]
    have hl : SwitchedHead19TableProto.lookupHeadTable19 tbl maxT k =
        SwitchedHead19TableProto.lookupHeadTable19 tbl maxT maxT := by
      unfold SwitchedHead19TableProto.lookupHeadTable19; rw [Nat.min_eq_right hk, Nat.min_self]
    rw [hl, invPowVal_one_step hEd hle, ih (k + 1) (by omega)]; rfl
private theorem lookup_ble_eq (tbl : List SwitchedHead19TableProto.Head19Entry) (maxT k : ℕ) :
    (match Nat.ble maxT k with
     | true => SwitchedHead19TableProto.lookupHeadTable19 tbl maxT maxT
     | false => SwitchedHead19TableProto.lookupHeadTable19 tbl maxT k) =
    SwitchedHead19TableProto.lookupHeadTable19 tbl maxT k := by
  cases hb : Nat.ble maxT k
  · rfl
  · unfold SwitchedHead19TableProto.lookupHeadTable19; rw [Nat.min_eq_right (Nat.ble_eq.mp hb), Nat.min_self]
private theorem checkHeadMDFastAux_sound (tbl : List SwitchedHead19TableProto.Head19Entry)
    (maxT eNum eDen uM uD : ℕ) (isQ1 : Bool) (hEd : 0 < eDen) :
    ∀ (rem k uCur : ℕ),
      let eL := SwitchedHead19TableProto.lookupHeadTable19 tbl maxT maxT
      let den := if isQ1 then 16588800000 * S else 1658880 * S
      checkHeadMDFastAux tbl eL maxT eNum eDen den uM uD isQ1 rem k uCur = true →
      let p := mkHeadMDListAux tbl maxT eNum eDen isQ1 rem k uCur
      p.1.all (· < uM) = true ∧ p.2.all (· < uD) = true := by
  intro rem; induction rem with
  | zero => intro _ _ _; dsimp only; intro _; exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro k uCur; dsimp only; intro hchk; dsimp only [checkHeadMDFastAux] at hchk
    have hble_lt : ∀ a b : ℕ, Nat.ble (Nat.add a 1) b = true → decide (a < b) = true := fun a b h => by
      have hle : a + 1 ≤ b := Nat.ble_eq.mp h
      exact decide_eq_true (by omega)
    cases hpl : (Nat.ble maxT k && Nat.beq uCur 1 && Nat.ble eDen eNum)
    · rw [hpl] at hchk; dsimp only at hchk
      cases hbk : Nat.ble maxT k
      all_goals rw [hbk] at hchk; dsimp only at hchk
      all_goals try (
        have hteq : SwitchedHead19TableProto.lookupHeadTable19 tbl maxT maxT = SwitchedHead19TableProto.lookupHeadTable19 tbl maxT k := by
          unfold SwitchedHead19TableProto.lookupHeadTable19; rw [Nat.min_eq_right (Nat.ble_eq.mp hbk), Nat.min_self]
        rw [congrArg SwitchedHead19TableProto.Head19Entry.m1 hteq,
            congrArg SwitchedHead19TableProto.Head19Entry.m0 hteq,
            congrArg SwitchedHead19TableProto.Head19Entry.d1 hteq,
            congrArg SwitchedHead19TableProto.Head19Entry.d0 hteq] at hchk)
      all_goals
        set den := if isQ1 then 16588800000 * S else 1658880 * S
        set mVal := Nat.div (Nat.sub (Nat.add (Nat.mul (if isQ1 then (SwitchedHead19TableProto.lookupHeadTable19 tbl maxT k).m1 else (SwitchedHead19TableProto.lookupHeadTable19 tbl maxT k).m0) uCur) den) 1) den
        set dVal := Nat.div (Nat.sub (Nat.add (Nat.mul (if isQ1 then (SwitchedHead19TableProto.lookupHeadTable19 tbl maxT k).d1 else (SwitchedHead19TableProto.lookupHeadTable19 tbl maxT k).d0) uCur) den) 1) den
        by_cases hcur : (Nat.ble (Nat.add mVal 1) uM && Nat.ble (Nat.add dVal 1) uD) = true
        · rw [if_pos hcur, snD_eq] at hchk
          rcases Bool.and_eq_true_iff.mp hcur with ⟨hm, hd⟩
          have hrec := ih (k + 1) ((uCur * eDen + eNum - 1) / eNum) hchk
          dsimp only [mkHeadMDListAux]; simp only [List.all_cons, Bool.and_eq_true]
          exact ⟨⟨hble_lt _ _ hm, hrec.1⟩, ⟨hble_lt _ _ hd, hrec.2⟩⟩
        · rw [if_neg hcur] at hchk; exact absurd hchk (by decide)
    · rw [hpl] at hchk; dsimp only at hchk
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hpl
      rcases hpl with ⟨⟨hk, rfl⟩, hle⟩
      rcases Bool.and_eq_true_iff.mp hchk with ⟨hm, hd⟩
      rw [mkHeadMDListAux_plateau tbl maxT eNum eDen isQ1 hEd hle (m + 1) k hk]
      dsimp only
      refine ⟨List.all_eq_true.mpr fun x hx => ?_, List.all_eq_true.mpr fun x hx => ?_⟩
      · rw [(List.mem_replicate.mp hx).2, Nat.mul_one]; exact hble_lt _ _ hm
      · rw [(List.mem_replicate.mp hx).2, Nat.mul_one]; exact hble_lt _ _ hd
private theorem mkOnes_shiftRight_eq : ∀ (K k : ℕ), k ≤ K → mkOnes K >>> (k * 128) = mkOnes (K - k) := by
  intro K k hk; rw [shiftRight_128_eq_div_B_pow]
  induction k generalizing K with
  | zero => simp [pow_zero]
  | succ k' ih =>
    cases K with
    | zero => omega
    | succ K' =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hstep : mkOnes (K' + 1) / B = mkOnes K' := by
        unfold mkOnes mkMask
        rw [mkMaskAux_succ_zero, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt one_lt_B, zero_add]
      rw [hstep, Nat.succ_sub_succ_eq_sub]; exact ih K' (by omega)
private theorem packList_replicate_eq : ∀ (n v : ℕ), packList (List.replicate (n + 1) v) = v * mkOnes n := by
  intro n v; induction n with
  | zero => dsimp only [List.replicate, packList, mkOnes, mkMask, mkMaskAux]; simp
  | succ m ih =>
    have hmo : mkOnes (m + 1) = 1 + B * mkOnes m := by
      unfold mkOnes mkMask; exact mkMaskAux_succ_zero 1 (m + 1)
    rw [List.replicate_succ]; dsimp only [packList]; rw [ih, shiftLeft_128_one, hmo]; ring
private theorem packHeadMDFastAux_eq (K : ℕ) (tbl : List SwitchedHead19TableProto.Head19Entry)
    (maxT eNum eDen : ℕ) (isQ1 : Bool) (hEd : 0 < eDen) :
    ∀ (rem k uCur accM accD : ℕ), k + rem = K + 1 →
      let eL := SwitchedHead19TableProto.lookupHeadTable19 tbl maxT maxT
      let den := if isQ1 then 16588800000 * S else 1658880 * S
      let p := mkHeadMDListAux tbl maxT eNum eDen isQ1 rem k uCur
      packHeadMDFastAux K (mkOnes K) tbl eL maxT eNum eDen den isQ1 rem k uCur accM accD =
        (accM + packList p.1 <<< (k * 128), accD + packList p.2 <<< (k * 128)) := by
  intro rem; induction rem with
  | zero =>
    intro k uCur accM accD _
    dsimp only [packHeadMDFastAux, mkHeadMDListAux, packList]
    simp only [Nat.zero_shiftLeft, Nat.add_zero]
  | succ m ih =>
    intro k uCur accM accD hkr; dsimp only; dsimp only [packHeadMDFastAux]
    cases hpl : (Nat.ble maxT k && Nat.beq uCur 1 && Nat.ble eDen eNum)
    · dsimp only; rw [snD_eq]
      cases hbk : Nat.ble maxT k
      all_goals dsimp only
      all_goals try (
        have hteq : SwitchedHead19TableProto.lookupHeadTable19 tbl maxT maxT = SwitchedHead19TableProto.lookupHeadTable19 tbl maxT k := by
          unfold SwitchedHead19TableProto.lookupHeadTable19; rw [Nat.min_eq_right (Nat.ble_eq.mp hbk), Nat.min_self]
        rw [congrArg SwitchedHead19TableProto.Head19Entry.m1 hteq,
            congrArg SwitchedHead19TableProto.Head19Entry.m0 hteq,
            congrArg SwitchedHead19TableProto.Head19Entry.d1 hteq,
            congrArg SwitchedHead19TableProto.Head19Entry.d0 hteq])
      all_goals
        set den := if isQ1 then 16588800000 * S else 1658880 * S
        set mv := ((if isQ1 then (SwitchedHead19TableProto.lookupHeadTable19 tbl maxT k).m1 else (SwitchedHead19TableProto.lookupHeadTable19 tbl maxT k).m0) * uCur + den - 1) / den
        set dv := ((if isQ1 then (SwitchedHead19TableProto.lookupHeadTable19 tbl maxT k).d1 else (SwitchedHead19TableProto.lookupHeadTable19 tbl maxT k).d0) * uCur + den - 1) / den
        have hrec := ih (k + 1) ((uCur * eDen + eNum - 1) / eNum) (accM + mv <<< (k * 128)) (accD + dv <<< (k * 128)) (by omega)
        dsimp only at hrec
        change packHeadMDFastAux K (mkOnes K) tbl (SwitchedHead19TableProto.lookupHeadTable19 tbl maxT maxT) maxT eNum eDen den isQ1 m (k + 1) ((uCur * eDen + eNum - 1) / eNum) (accM + mv <<< (k * 128)) (accD + dv <<< (k * 128)) = _
        rw [hrec]
        dsimp only [mkHeadMDListAux, packList]
        have hsh : ∀ a v ps : ℕ, a + v <<< (k * 128) + ps <<< ((k + 1) * 128) = a + (v + ps <<< 128) <<< (k * 128) := fun a v ps => by
          rw [shiftLeft_128_eq_mul_B_pow, shiftLeft_128_eq_mul_B_pow, shiftLeft_128_eq_mul_B_pow, shiftLeft_128_one, pow_succ']; ring
        rw [hsh, hsh]
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hpl
      rcases hpl with ⟨⟨hk, rfl⟩, hle⟩
      dsimp only; rw [mkHeadMDListAux_plateau tbl maxT eNum eDen isQ1 hEd hle (m + 1) k hk]; dsimp only
      have hrep : ∀ v : ℕ, v * ((mkOnes K >>> (k * 128)) <<< (k * 128)) = packList (List.replicate (m + 1) v) <<< (k * 128) := fun v => by
        rw [mkOnes_shiftRight_eq K k (by omega), show K - k = m by omega, packList_replicate_eq,
          shiftLeft_128_eq_mul_B_pow, shiftLeft_128_eq_mul_B_pow, mul_assoc]
      set den := if isQ1 then 16588800000 * S else 1658880 * S
      set mv := ((if isQ1 then (SwitchedHead19TableProto.lookupHeadTable19 tbl maxT maxT).m1 else (SwitchedHead19TableProto.lookupHeadTable19 tbl maxT maxT).m0) + den - 1) / den
      set dv := ((if isQ1 then (SwitchedHead19TableProto.lookupHeadTable19 tbl maxT maxT).d1 else (SwitchedHead19TableProto.lookupHeadTable19 tbl maxT maxT).d0) + den - 1) / den
      simp only [Nat.mul_one]
      change (accM + mv * ((mkOnes K >>> (k * 128)) <<< (k * 128)), accD + dv * ((mkOnes K >>> (k * 128)) <<< (k * 128))) =
        (accM + packList (List.replicate (m + 1) mv) <<< (k * 128), accD + packList (List.replicate (m + 1) dv) <<< (k * 128))
      rw [hrep mv, hrep dv]
private theorem head19EntryEq_eq {a b : SwitchedHead19TableProto.Head19Entry}
    (h : head19EntryEq a b = true) : a = b := by
  rcases a with ⟨am0, ad0, am1, ad1, ap0⟩; rcases b with ⟨bm0, bd0, bm1, bd1, bp0⟩
  unfold head19EntryEq at h; simp only [Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  subst h1; subst h2; subst h3; subst h4; subst h5; rfl
private theorem head19ListEq_eq :
    ∀ {a b : List SwitchedHead19TableProto.Head19Entry}, head19ListEq a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | a :: as, b :: bs, h => by
    unfold head19ListEq at h; simp only [Bool.and_eq_true] at h
    rw [head19EntryEq_eq h.1, head19ListEq_eq h.2]
theorem checkHeadTblCert_sound {cfg : RegimeStreamCert}
    {tblT tblF : List SwitchedHead19TableProto.Head19Entry} {maxTT maxTF : ℕ}
    (h : checkHeadTblCert cfg tblT tblF maxTT maxTF = true) :
    SwitchedHead19TableProto.maxThr19 (smallDeg19 cfg.step16) true = maxTT ∧
    SwitchedHead19TableProto.maxThr19 (smallDeg19 cfg.step16) false = maxTF ∧
    SwitchedHead19TableProto.buildHeadTable19 (smallDeg19 cfg.step16) true = tblT ∧
    SwitchedHead19TableProto.buildHeadTable19 (smallDeg19 cfg.step16) false = tblF := by
  unfold checkHeadTblCert at h; rw [mkDeg7_eq] at h; simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, head19ListEq_eq h.1.2, head19ListEq_eq h.2⟩
theorem checkInitMDBothFast_sound {cfg : RegimeStreamCert}
    {tblT tblF : List SwitchedHead19TableProto.Head19Entry} {maxTT maxTF : ℕ}
    (hmT : SwitchedHead19TableProto.maxThr19 (smallDeg19 cfg.step16) true = maxTT)
    (hmF : SwitchedHead19TableProto.maxThr19 (smallDeg19 cfg.step16) false = maxTF)
    (htT : SwitchedHead19TableProto.buildHeadTable19 (smallDeg19 cfg.step16) true = tblT)
    (htF : SwitchedHead19TableProto.buildHeadTable19 (smallDeg19 cfg.step16) false = tblF)
    (he0d : 0 < cfg.e0Den) (he1d : 0 < cfg.e1Den)
    (h : checkInitMDBothFast cfg tblT tblF maxTT maxTF = true) :
    checkInitMDLists cfg.K_m0 cfg.limM0 cfg.limD0 cfg.step16 cfg.e0Num cfg.e0Den false = true ∧
    checkInitMDLists cfg.K_m1 cfg.limM1 cfg.limD1 cfg.step16 cfg.e1Num cfg.e1Den true = true := by
  unfold checkInitMDBothFast at h; dsimp only at h
  rw [← hmT, ← hmF, ← htT, ← htF] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0T, h0F⟩, h1T⟩, h1F⟩ := h
  have s0T := checkHeadMDFastAux_sound _ _ cfg.e0Num cfg.e0Den (1 <<< cfg.limM0) (1 <<< cfg.limD0) false he0d (cfg.K_m0 + 1) 0 (invPowVal cfg.e0Num cfg.e0Den 0) h0T
  have s0F := checkHeadMDFastAux_sound _ _ cfg.e0Num cfg.e0Den (1 <<< cfg.limM0) (1 <<< cfg.limD0) false he0d (cfg.K_m0 + 1) 0 (invPowVal cfg.e0Num cfg.e0Den 0) h0F
  have s1T := checkHeadMDFastAux_sound _ _ cfg.e1Num cfg.e1Den (1 <<< cfg.limM1) (1 <<< cfg.limD1) true he1d (cfg.K_m1 + 1) 0 (invPowVal cfg.e1Num cfg.e1Den 0) h1T
  have s1F := checkHeadMDFastAux_sound _ _ cfg.e1Num cfg.e1Den (1 <<< cfg.limM1) (1 <<< cfg.limD1) true he1d (cfg.K_m1 + 1) 0 (invPowVal cfg.e1Num cfg.e1Den 0) h1F
  unfold checkInitMDLists checkInitMDListsDeg; dsimp only; simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨s0T.1, s0F.1⟩, s0T.2⟩, s0F.2⟩, ⟨⟨⟨s1T.1, s1F.1⟩, s1T.2⟩, s1F.2⟩⟩
theorem runMDInitFast_eq {K limM limD step16 eNum eDen : ℕ} {isQ1 : Bool}
    {tblT tblF : List SwitchedHead19TableProto.Head19Entry} {maxTT maxTF : ℕ}
    (hmT : SwitchedHead19TableProto.maxThr19 (smallDeg19 step16) true = maxTT)
    (hmF : SwitchedHead19TableProto.maxThr19 (smallDeg19 step16) false = maxTF)
    (htT : SwitchedHead19TableProto.buildHeadTable19 (smallDeg19 step16) true = tblT)
    (htF : SwitchedHead19TableProto.buildHeadTable19 (smallDeg19 step16) false = tblF)
    (hlimM : limM ≤ 64) (hlimD : limD ≤ 64) (hK : K < 4096) (hEd : 0 < eDen)
    (steps : List (SwarMDSpec × List MDQuery)) :
    runMDInitFast K limM limD eNum eDen isQ1 tblT tblF maxTT maxTF steps =
      runMDStreamTuple (mkSwarMDMasks K limM limD) steps (initMDStates K (smallDeg19 step16) eNum eDen isQ1) := by
  unfold runMDInitFast runMDStreamTuple initMDStates
  rw [← hmT, ← hmF, ← htT, ← htF]; dsimp only
  have hpT := packHeadMDFastAux_eq K (SwitchedHead19TableProto.buildHeadTable19 (smallDeg19 step16) true)
    (SwitchedHead19TableProto.maxThr19 (smallDeg19 step16) true) eNum eDen isQ1 hEd (K + 1) 0 (invPowVal eNum eDen 0) 0 0 (by omega)
  have hpF := packHeadMDFastAux_eq K (SwitchedHead19TableProto.buildHeadTable19 (smallDeg19 step16) false)
    (SwitchedHead19TableProto.maxThr19 (smallDeg19 step16) false) eNum eDen isQ1 hEd (K + 1) 0 (invPowVal eNum eDen 0) 0 0 (by omega)
  simp only [Nat.zero_mul, Nat.shiftLeft_zero, Nat.zero_add] at hpT hpF
  have hmo : (mkSwarMDMasks K limM limD).maskOnes = mkOnes K := rfl
  rw [hmo, hpT, hpF]; dsimp only
  exact runMDStreamFast_eq (mkSwarMDMasks_valid hlimM hlimD hK) steps _ _ _ _
def checkGapStreamCert (cfg : RegimeStreamCert) : Bool :=
  match buildGapSteps cfg with
  | some steps => runGapStream (mkSwarGapMasks cfg.K_gap cfg.limG) steps 0 0
  | none => false
def checkM0StreamCert (cfg : RegimeStreamCert) : Bool :=
  match buildM0Steps cfg with
  | some steps =>
    runMDStreamTuple (mkSwarMDMasks cfg.K_m0 cfg.limM0 cfg.limD0) steps
      (initMDStates cfg.K_m0 (smallDeg19 cfg.step16) cfg.e0Num cfg.e0Den false)
  | none => false
def checkM1StreamCert (cfg : RegimeStreamCert) : Bool :=
  match buildM1Steps cfg with
  | some steps =>
    runMDStreamTuple (mkSwarMDMasks cfg.K_m1 cfg.limM1 cfg.limD1) steps
      (initMDStates cfg.K_m1 (smallDeg19 cfg.step16) cfg.e1Num cfg.e1Den true)
  | none => false
def RegimeSnapValid (cfg : RegimeStreamCert) : Prop :=
  0 < cfg.step16 ∧
  ∀ sn ∈ cfg.snaps,
    let z := CellSpec.cut (sn.jz * cfg.step16)
    let deg := exactDeg cfg.step16
    (sn.volLB12 : ℝ) / (S12 : ℝ) ≤ CellSpec.volume z ∧
    CellSpec.volume z ≤ (sn.volUB12 : ℝ) / (S12 : ℝ) ∧
    (∀ q ∈ sn.gapQs,
      gapColumn deg primeDensity q.k (sievePrimes z) (some (q.u, 0)) ≤
        ((q.limG : ℝ) / (S : ℝ)) * CellSpec.volume z) ∧
    (∀ q ∈ sn.m0Qs,
      tailMassSum deg q.k (fun _ => (1 : ℝ)) (headMass19 deg wSmall0) q.u []
        (retainedWords (binGate deg q.k) q.u ((sievePrimes z).filter (fun p => decide (19 < p))) []) ≤
          ((q.limM : ℝ) / (S : ℝ)) * Real.exp ((q.k : ℝ) * ((cfg.step16 : ℝ) / 16)) ∧
      tailLogSum deg q.k (fun _ => (1 : ℝ)) (headMass19 deg wSmall0) (headDeg19 deg wSmall0) q.u []
        (retainedWords (binGate deg q.k) q.u ((sievePrimes z).filter (fun p => decide (19 < p))) []) ≤
          ((q.limD : ℝ) / (S : ℝ)) * Real.exp ((q.k : ℝ) * ((cfg.step16 : ℝ) / 16))) ∧
    (∀ q ∈ sn.m1Qs,
      tailMassSum deg q.k g_q1 (headMass19 deg wSmall1) q.u []
        (retainedWords (binGate deg q.k) q.u ((sievePrimes z).filter (fun p => decide (19 < p))) []) ≤
          ((q.limM : ℝ) / (S : ℝ)) * Real.exp ((q.k : ℝ) * ((cfg.step16 : ℝ) / 32)) ∧
      tailLogSum deg q.k g_q1 (headMass19 deg wSmall1) (headDeg19 deg wSmall1) q.u []
        (retainedWords (binGate deg q.k) q.u ((sievePrimes z).filter (fun p => decide (19 < p))) []) ≤
          ((q.limD : ℝ) / (S : ℝ)) * Real.exp ((q.k : ℝ) * ((cfg.step16 : ℝ) / 32)))
theorem prefixBins_append (ps0 : List ℕ) (bs1 bs2 : List (List ℕ)) (j : ℕ) :
    prefixBins ps0 (bs1 ++ bs2) (bs1.length + j) =
      prefixBins (bs1.reverse.flatten ++ ps0) bs2 j := by
  induction bs1 generalizing ps0 with
  | nil => simp
  | cons b rest ih =>
    simp only [List.length_cons, List.cons_append, Nat.succ_add, prefixBins,
      List.reverse_cons, List.flatten_append, List.flatten_singleton, List.append_assoc]
    exact ih (b ++ ps0)
theorem reverse_flatten_map_singleton (xs : List ℕ) :
    (xs.map (fun p => [p])).reverse.flatten = xs.reverse := by
  induction xs with
  | nil => simp
  | cons a t ih => simp [ih]
theorem prefixBins_segs_19 (a0 : ℕ) (ha0 : 19 ≤ a0) :
    ∀ (segs : List BinSeg) (kCur : ℕ),
      CellSpec.cut kCur = a0 →
      (∀ s ∈ segs, s.kA < s.kB) →
      (∀ i (hi : i < segs.length), (if i = 0 then kCur else (segs[i - 1]'(by omega)).kB) = (segs[i]'hi).kA) →
      ∀ (i : ℕ) (hi : i < segs.length),
        let bins := segs.map fun s => primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)
        prefixBins (sievePrimes a0) bins i = sievePrimes (CellSpec.cut (segs[i]'hi).kB) ∧
        prefixBins (primeBinList 19 a0) bins i = primeBinList 19 (CellSpec.cut (segs[i]'hi).kB) := by
  intro segs
  induction segs generalizing a0 with
  | nil => intro _ _ _ _ i hi; simp at hi
  | cons s rest ih =>
    intro kCur hkCur hall hchain i hi
    have hk0 : kCur = s.kA := by have h0 := hchain 0 (by simp); simpa using h0
    subst hk0
    have hAB_k : s.kA < s.kB := hall s List.mem_cons_self
    have hAB_cut : CellSpec.cut s.kA ≤ CellSpec.cut s.kB := by
      unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hAB_k.le) (by norm_num)))
    have haB : 19 ≤ CellSpec.cut s.kB := by omega
    have hstep_sieve : primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB) ++ sievePrimes a0 =
        sievePrimes (CellSpec.cut s.kB) := by
      rw [← hkCur]; exact (sievePrimes_eq_primeBinList_append (by omega) hAB_cut).symm
    have hstep_19 : primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB) ++ primeBinList 19 a0 =
        primeBinList 19 (CellSpec.cut s.kB) := by
      have h1 := sievePrimes_eq_primeBinList_append (by omega : 2 ≤ CellSpec.cut s.kA) hAB_cut
      have hfilt := congrArg (List.filter (fun p => decide (19 < p))) h1
      rw [List.filter_append, sievePrimes_filter_gt19_eq_primeBinList, sievePrimes_filter_gt19_eq_primeBinList] at hfilt
      have hf_id : (primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)).filter (fun p => decide (19 < p)) =
          primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB) :=
        List.filter_eq_self.mpr fun p hp => decide_eq_true (by have := (mem_primeBinList.mp hp).1; omega)
      rw [hf_id] at hfilt
      nth_rw 2 [hkCur] at hfilt
      exact hfilt.symm
    cases i with
    | zero =>
      simp only [List.map_cons, prefixBins, List.getElem_cons_zero]
      exact ⟨hstep_sieve, hstep_19⟩
    | succ i' =>
      simp only [List.map_cons, prefixBins, List.getElem_cons_succ]
      rw [hstep_sieve, hstep_19]
      exact ih (CellSpec.cut s.kB) haB s.kB rfl (fun t ht => hall t (List.mem_cons_of_mem _ ht))
        (fun j hj => by have h := hchain (j + 1) (by simp; omega); cases j <;> simpa using h)
        i' (by simp at hi; omega)
theorem find_snap_of_nodup {snaps : List SnapCert} {sn : SnapCert}
    (hnd : (snaps.map (·.jz)).Nodup) (hmem : sn ∈ snaps) :
    snaps.find? (fun s => s.jz == sn.jz) = some sn := by
  induction snaps with
  | nil => nomatch hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [List.find?]
    · have hne : hd.jz ≠ sn.jz := fun heq => hnd.1 (List.mem_map.mpr ⟨sn, htl, heq.symm⟩)
      simp only [List.find?, beq_false_of_ne hne]
      exact ih hnd.2 htl
theorem buildBinSegs_exists_end {step16 jSeed jMax j : ℕ}
    (hstep : 0 < step16) (hj1 : jSeed < j) (hj2 : j ≤ jMax) :
    ∃ (i : ℕ) (hi : i < (buildBinSegs step16 jSeed jMax).length),
      ((buildBinSegs step16 jSeed jMax)[i]'hi).j = j ∧
      ((buildBinSegs step16 jSeed jMax)[i]'hi).kB = j * step16 := by
  have hgo : ∀ (rem j0 : ℕ), 0 < j0 → j0 ≤ j → j < j0 + rem →
      ∃ (i : ℕ) (hi : i < (buildBinSegs.go step16 rem j0).length),
        ((buildBinSegs.go step16 rem j0)[i]'hi).j = j ∧
        ((buildBinSegs.go step16 rem j0)[i]'hi).kB = j * step16 := by
    intro rem
    induction rem with
    | zero => intro j0 _ h1 h2; omega
    | succ m ih =>
      intro j0 hj0 h1 h2
      have hlt_k : (j0 - 1) * step16 < j0 * step16 := by
        have : j0 - 1 + 1 = j0 := by omega
        calc (j0 - 1) * step16 < (j0 - 1) * step16 + step16 := by omega
          _ = (j0 - 1 + 1) * step16 := by ring
          _ = j0 * step16 := by rw [this]
      unfold buildBinSegs.go; dsimp only
      by_cases heq : j0 = j
      · subst heq
        split_ifs with hA hB
        · obtain ⟨i, hi, h1', h2'⟩ := mkBmSegs_exists_end (j := j0) (kB := j0 * step16)
            (j0 * step16 - (j0 - 1) * step16) ((j0 - 1) * step16) hlt_k le_rfl
          refine ⟨i, by simp; omega, ?_, ?_⟩
          · rw [List.getElem_append_left hi]; exact h1'
          · rw [List.getElem_append_left hi]; exact h2'
        · exact ⟨0, by simp, rfl, rfl⟩
        · set pref := mkBmSegs j0 272 (272 - (j0 - 1) * step16) ((j0 - 1) * step16)
          refine ⟨pref.length, by simp only [List.length_append, List.length_cons]; dsimp only [pref]; omega, ?_, ?_⟩
          · rw [List.getElem_append_right le_rfl]; simp
          · rw [List.getElem_append_right le_rfl]; simp
      · obtain ⟨i', hi', h1', h2'⟩ := ih (j0 + 1) (by omega) (by omega) (by omega)
        split_ifs with hA hB
        · set pref := mkBmSegs j0 (j0 * step16) (j0 * step16 - (j0 - 1) * step16) ((j0 - 1) * step16)
          refine ⟨pref.length + i', by simp only [List.length_append]; dsimp only [pref]; omega, ?_, ?_⟩
          · rw [List.getElem_append_right (Nat.le_add_right _ _)]; simpa using h1'
          · rw [List.getElem_append_right (Nat.le_add_right _ _)]; simpa using h2'
        · exact ⟨i' + 1, by simp; omega, h1', h2'⟩
        · set pref := mkBmSegs j0 272 (272 - (j0 - 1) * step16) ((j0 - 1) * step16)
          refine ⟨pref.length + (i' + 1), by simp only [List.length_append, List.length_cons]; dsimp only [pref]; omega, ?_, ?_⟩
          · rw [List.getElem_append_right (Nat.le_add_right _ _)]; simpa using h1'
          · rw [List.getElem_append_right (Nat.le_add_right _ _)]; simpa using h2'
  exact hgo (jMax - jSeed) (jSeed + 1) (by omega) (by omega) (by omega)
end MidZoneStreamCheck
