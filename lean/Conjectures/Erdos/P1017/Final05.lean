import Conjectures.Erdos.P1017.Final04
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- UniversalCornerScalar
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.UniversalCornerScalar
set_option maxHeartbeats 2000000 in
theorem cap_chart_signs {b z : ℝ} (hb : b ∈ Icc bZero (1 / 4))
    (hz : z ∈ Icc 0 b) (hQ : 0 ≤ capQ b z) :
    0 < capM b z ∧ 0 < capP b z ∧ 0 < capS b z ∧
    0 < zeroConstant b z := by
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num [bZero]) hb.1
  have hb7 : b < 1 / 7 := by
    by_contra! hbad
    have hprod : 0 ≤ (b - 1 / 7) * (2 * tZero + 7 / 11 * (b + 1 / 7)) := by
      apply mul_nonneg (by linarith)
      have := hbpos.le
      norm_num [tZero]
      linarith
    have hsquare := sq_nonneg z
    dsimp [capQ, a, hUpper, tZero] at *
    nlinarith
  by_cases hlow : b ≤ 1 / 8
  · have hmem : b ∈ Icc bZero (1 / 8) := ⟨hb.1, hlow⟩
    have hlt : bZero < 1 / 8 := by norm_num [bZero]
    exact ⟨chart_positive (P := capM) (cap := fun b => b) R_low_M_chart hlt hmem hbpos hz,
      chart_positive (P := capP) (cap := fun b => b) R_low_P_chart hlt hmem hbpos hz,
      chart_positive (P := capS) (cap := fun b => b) R_low_S_chart hlt hmem hbpos hz,
      chart_positive (P := zeroConstant) (cap := fun b => b) qzero_Rconstant_low_chart
        hlt hmem hbpos hz⟩
  · have hmem : b ∈ Icc (1 / 8) (1 / 7) := ⟨le_of_not_ge hlow, hb7.le⟩
    have hcapPos : 0 < capZ b := by
      have hprod : 0 ≤ (1 / 7 - b) * (2 * tZero + 7 / 11 * (b + 1 / 7)) := by
        apply mul_nonneg (by linarith)
        norm_num [tZero]
        linarith [hbpos]
      dsimp [capZ, a, hUpper, tZero] at *
      nlinarith
    have hcap : z ≤ capZ b := by
      have hsquare := sq_nonneg (z - 1 / 8)
      dsimp [capZ, capQ] at *
      nlinarith
    have hzcap : z ∈ Icc 0 (capZ b) := ⟨hz.1, hcap⟩
    exact ⟨chart_positive (P := capM) (cap := capZ) R_high_M_chart (by norm_num) hmem hcapPos hzcap,
      chart_positive (P := capP) (cap := capZ) R_high_P_chart (by norm_num) hmem hcapPos hzcap,
      chart_positive (P := capS) (cap := capZ) R_high_S_chart (by norm_num) hmem hcapPos hzcap,
      chart_positive (P := zeroConstant) (cap := capZ) qzero_Rconstant_high_chart
        (by norm_num) hmem hcapPos hzcap⟩
set_option maxHeartbeats 2000000 in
theorem cap_boundary {b z : ℝ} (hb : b ∈ Icc bZero (1 / 4))
    (hz : z ∈ Icc 0 b) (hQ : 0 ≤ moment b z (capEta b)) :
    reduced b z (capEta b) < 0 := by
  have hQeq : moment b z (capEta b) = capQ b z := by
    dsimp [moment, capEta, capQ]
    ring
  rw [hQeq] at hQ
  obtain ⟨hM, hP, hS, _⟩ := cap_chart_signs hb hz hQ
  have hk : 0 < a - z := by
    norm_num [a]
    linarith [hz.2, hb.2]
  have hraw := square_sign_bound (C := a - b) hk (sub_nonneg.mpr hb.1) hQ hM hP hS
  have hR : min b ((capEta b + b - tZero) / ellUpper) = b := by
    have hid : (capEta b + b - tZero) / ellUpper = b := by
      norm_num [capEta, ellUpper]
      ring
    rw [hid, min_self]
  have hid : reduced b z (capEta b) =
      (b - bZero) * (capEta b / (a - z) + capQ b z /
        ((a - z) * (a - z - min (a - b) (Real.sqrt (capQ b z))))) -
      capTarget b z := by
    dsimp only [reduced]
    rw [hR, hQeq]
    dsimp [capTarget]
    ring
  rw [hid]
  exact sub_neg.mpr hraw
set_option maxHeartbeats 2000000 in
theorem zero_boundary {b z : ℝ} (hb : b ∈ Icc bZero (1 / 4))
    (hz : z ∈ Icc 0 b) :
    reduced b z ((hUpper - a ^ 2 - b ^ 2 - z ^ 2) / (2 * b)) < 0 := by
  let eta := (hUpper - a ^ 2 - b ^ 2 - z ^ 2) / (2 * b)
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num [bZero]) hb.1
  have hk : 0 < a - z := by
    norm_num [a]
    linarith [hz.2, hb.2]
  have hQzero : moment b z eta = 0 := by
    dsimp [moment, eta]
    field_simp
    ring
  have hminzero : min (a - b) (Real.sqrt (moment b z eta)) = 0 := by
    rw [hQzero, Real.sqrt_zero, min_eq_right]
    norm_num [a]
    linarith [hb.2]
  change reduced b z eta < 0
  by_cases hcap : capEta b ≤ eta
  · have hQ : 0 ≤ capQ b z := by
      have hmul := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hbpos.le)
        (sub_nonneg.mpr hcap)
      have hid : capQ b z = 2 * b * (eta - capEta b) := by
        dsimp [capQ, capEta, eta]
        field_simp
        ring
      rw [hid]
      exact hmul
    have hpoly := (cap_chart_signs hb hz hQ).2.2.2
    have hR : min b ((eta + b - tZero) / ellUpper) = b := by
      apply min_eq_left
      dsimp [capEta] at hcap
      norm_num [ellUpper]
      linarith
    have hid : 2 * b * (a - z) * reduced b z eta = -zeroConstant b z := by
      dsimp only [reduced]
      rw [hQzero, hR]
      simp only [zero_div, add_zero]
      dsimp [zeroConstant, capTarget, eta]
      field_simp
      ring
    have hprod : 2 * b * (a - z) * reduced b z eta < 0 := by
      rw [hid]
      linarith only [hpoly]
    have hfactor : 0 < 2 * b * (a - z) := mul_pos (by positivity) hk
    exact (mul_lt_mul_iff_right₀ hfactor).mp (by simpa only [mul_zero] using hprod)
  · have hsmall : 3 / 25 < b := by
      by_contra! hbad
      have hprod : 0 ≤ (3 / 25 - b) * (2 * tZero + 18 / 11 * (b + 3 / 25)) := by
        apply mul_nonneg (by linarith)
        norm_num [tZero]
        linarith [hbpos]
      have hzsquare : z ^ 2 ≤ b ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (add_nonneg hz.1 hbpos.le)]
      have hmul := mul_pos (show 0 < 2 * b by positivity)
        (sub_pos.mpr (lt_of_not_ge hcap))
      have hid : 2 * b * (capEta b - eta) = -capQ b z := by
        dsimp [capEta, capQ, eta]
        field_simp
        ring
      rw [hid] at hmul
      dsimp [capQ, a, hUpper, tZero] at *
      nlinarith
    have hpoly : 0 < zeroMoving b z :=
      chart_positive (P := zeroMoving) (cap := fun b => b) qzero_Rmoving_chart (by norm_num)
        ⟨hsmall.le, hb.2⟩ hbpos hz
    have hR : min b ((eta + b - tZero) / ellUpper) =
        (eta + b - tZero) / ellUpper := by
      apply min_eq_right
      dsimp [capEta] at hcap
      norm_num [ellUpper]
      linarith
    have hid : 2 * b * (a - z) * reduced b z eta = -zeroMoving b z := by
      dsimp only [reduced]
      rw [hQzero, hR]
      simp only [zero_div, add_zero]
      dsimp [zeroMoving, eta, ellUpper]
      field_simp
      ring
    have hprod : 2 * b * (a - z) * reduced b z eta < 0 := by
      rw [hid]
      linarith only [hpoly]
    have hfactor : 0 < 2 * b * (a - z) := mul_pos (by positivity) hk
    exact (mul_lt_mul_iff_right₀ hfactor).mp (by simpa only [mul_zero] using hprod)
set_option maxHeartbeats 2000000 in
theorem reciprocal_ratio {Q Q0 C C0 r : ℝ}
    (hQ : 0 ≤ Q) (hQ0 : 0 < Q0) (hC : 0 < C) (hC0 : 0 < C0)
    (hr : 0 ≤ r) (hpole : r < C0)
    (hQratio : Q * C0 ^ 2 ≤ Q0 * C ^ 2) (hroot : Q0 ≤ r ^ 2) :
    0 < C - Real.sqrt Q ∧
      Q / (C * (C - Real.sqrt Q)) ≤ Q0 / (C0 * (C0 - r)) := by
  have hsqrt := Real.sqrt_nonneg Q
  have hsquare := Real.sq_sqrt hQ
  have hscaleRoot : Real.sqrt Q * C0 ≤ r * C := by
    have hmul := mul_le_mul_of_nonneg_right hroot (sq_nonneg C)
    have hleft : 0 ≤ Real.sqrt Q * C0 := mul_nonneg hsqrt hC0.le
    have hright : 0 ≤ r * C := mul_nonneg hr hC.le
    nlinarith [sq_nonneg (r * C - Real.sqrt Q * C0)]
  have hpole' : 0 < C - Real.sqrt Q := by
    have hmul := mul_pos (sub_pos.mpr hpole) hC
    nlinarith
  refine ⟨hpole', ?_⟩
  apply (div_le_div_iff₀ (mul_pos hC hpole')
    (mul_pos hC0 (sub_pos.mpr hpole))).mpr
  have hfirst := mul_nonneg (sub_nonneg.mpr hQratio) (sub_nonneg.mpr hpole.le)
  have hsecond := mul_nonneg (show 0 ≤ Q0 * C by positivity)
    (sub_nonneg.mpr hscaleRoot)
  have hid : C0 * (Q0 * (C * (C - Real.sqrt Q)) -
      Q * (C0 * (C0 - r))) =
      (Q0 * C ^ 2 - Q * C0 ^ 2) * (C0 - r) +
        Q0 * C * (r * C - Real.sqrt Q * C0) := by ring
  have hnonneg : 0 ≤ C0 * (Q0 * (C * (C - Real.sqrt Q)) -
      Q * (C0 * (C0 - r))) := by
        rw [hid]
        exact add_nonneg hfirst hsecond
  have := (mul_nonneg_iff_of_pos_left hC0).mp hnonneg
  linarith
def upperQ (b : ℝ) : ℝ := hUpper - a ^ 2 + 2 * b ^ 2 - 4 * a * b
set_option maxHeartbeats 2000000 in
theorem mass_box {b z lo hi r : ℝ}
    (hb0 : bZero ≤ b) (hb : b ∈ Icc lo hi) (hz : z ∈ Icc 0 b)
    (_hlo : 0 < lo) (hhi : hi < a) (hQ : 0 ≤ moment b z (2 * a - b - z))
    (hQlo : 0 < upperQ lo) (hr : 0 ≤ r) (hroot : upperQ lo ≤ r ^ 2)
    (hpole : r < a - lo)
    (hmargin : (hi - bZero) *
      (2 + upperQ lo / ((a - lo) * (a - lo - r))) < a + 2 * bZero / 5 - 2 * hi) :
    reduced b z (2 * a - b - z) < 0 := by
  let Q := moment b z (2 * a - b - z)
  let C := a - b
  let k := a - z
  let Imax := 2 + upperQ lo / ((a - lo) * (a - lo - r))
  have hC : 0 < C := by
    dsimp [C]
    linarith [hb.2]
  have hkC : C ≤ k := by
    dsimp [C, k]
    linarith [hz.2]
  have hk : 0 < k := lt_of_lt_of_le hC hkC
  have hC0 : 0 < a - lo := by linarith [hb.1, hb.2]
  have hQb : Q ≤ upperQ b := by
    have hsquare := sq_nonneg (b - z)
    dsimp [Q, moment, upperQ] at *
    nlinarith
  have hratio : Q * (a - lo) ^ 2 ≤ upperQ lo * C ^ 2 := by
    have hfirst := mul_le_mul_of_nonneg_right hQb (sq_nonneg (a - lo))
    have hconst : 0 < 3 * a ^ 2 - hUpper := by norm_num [a, hUpper]
    have hsquares : C ^ 2 ≤ (a - lo) ^ 2 := by
      dsimp [C]
      nlinarith [mul_nonneg (sub_nonneg.mpr hb.1)
        (show 0 ≤ 2 * a - b - lo by linarith [hb.2, hb.1])]
    have hsecond := mul_nonneg hconst.le (sub_nonneg.mpr hsquares)
    dsimp [upperQ, C] at *
    nlinarith
  obtain ⟨hpole', hcorr⟩ := reciprocal_ratio hQ hQlo hC hC0 hr hpole hratio hroot
  have hmin : Real.sqrt Q ≥ min C (Real.sqrt Q) := min_le_right _ _
  have hden : C * (C - Real.sqrt Q) ≤ k * (k - min C (Real.sqrt Q)) := by
    exact mul_le_mul hkC (by linarith) hpole'.le hk.le
  have hcorr' : Q / (k * (k - min C (Real.sqrt Q))) ≤
      upperQ lo / ((a - lo) * (a - lo - r)) :=
    (div_le_div_of_nonneg_left hQ (mul_pos hC hpole') hden).trans hcorr
  have hetak : (2 * a - b - z) / k ≤ 2 := by
    apply (div_le_iff₀ hk).mpr
    dsimp [k]
    linarith [hz.2]
  have hI : (2 * a - b - z) / k +
      Q / (k * (k - min C (Real.sqrt Q))) ≤ Imax := add_le_add hetak hcorr'
  have hImax : 0 ≤ Imax := by
    dsimp [Imax]
    have hden := mul_pos hC0 (sub_pos.mpr hpole)
    positivity
  have hprice := mul_le_mul_of_nonneg_left hI (sub_nonneg.mpr hb0)
  have hmass := mul_le_mul_of_nonneg_right (sub_le_sub_right hb.2 bZero) hImax
  have hR : min b (((2 * a - b - z) + b - tZero) / ellUpper) ≤ b := min_le_left _ _
  dsimp only [reduced]
  change (b - bZero) * ((2 * a - b - z) / k +
    Q / (k * (k - min C (Real.sqrt Q)))) +
    7 * z / 18 + 11 * min b (((2 * a - b - z) + b - tZero) / ellUpper) / 18 -
    (a - b) - 2 * bZero / 5 < 0
  dsimp only [Imax] at hprice hmass
  linarith [hz.2, hb.2]
set_option maxHeartbeats 2000000 in
theorem mass_boundary {b z : ℝ} (hb : b ∈ Icc bZero (1 / 4))
    (hz : z ∈ Icc 0 b) (hQ : 0 ≤ moment b z (2 * a - b - z)) :
    reduced b z (2 * a - b - z) < 0 := by
  have hb9 : b < 1 / 9 := by
    have hQb : 0 ≤ upperQ b := by
      dsimp [moment, upperQ] at *
      nlinarith [sq_nonneg (b - z)]
    by_contra! hbad
    have hprod : 0 ≤ (b - 1 / 9) * (4 * a - 2 * (b + 1 / 9)) := by
      apply mul_nonneg (by linarith)
      norm_num [a]
      linarith [hb.2]
    dsimp [upperQ, a, hUpper] at *
    nlinarith
  by_cases hlow : b ≤ 1 / 12
  · exact mass_box hb.1 ⟨hb.1, hlow⟩ hz
      (by norm_num [bZero]) (by norm_num [a]) hQ
      (by norm_num [upperQ, a, hUpper, bZero]) (by norm_num : (0 : ℝ) ≤ 1 / 5)
      (by norm_num [upperQ, a, hUpper, bZero]) (by norm_num [a, bZero])
      (by norm_num [upperQ, a, hUpper, bZero])
  · exact mass_box hb.1 ⟨le_of_not_ge hlow, hb9.le⟩ hz
      (by norm_num) (by norm_num [a]) hQ
      (by norm_num [upperQ, a, hUpper]) (by norm_num : (0 : ℝ) ≤ 4 / 25)
      (by norm_num [upperQ, a, hUpper]) (by norm_num [a])
      (by norm_num [upperQ, a, hUpper, bZero])
def sourceEta (b z : ℝ) : ℝ :=
  (hUpper - a ^ 2 - b ^ 2 - z ^ 2 - (a - b) ^ 2) / (2 * b)
set_option maxHeartbeats 2000000 in
theorem source_box {b z lo hi zmax : ℝ}
    (hb0 : bZero ≤ b) (hb : b ∈ Icc lo hi) (hz : z ∈ Icc 0 zmax)
    (hlo : 0 < lo) (hhi : hi < a) (hpole : zmax < lo)
    (heta : lowerEta b z ≤ sourceEta b z)
    (hmargin : (hi - bZero) *
      ((a - lo + (hUpper - 2 * a ^ 2) / (2 * lo)) / (lo - zmax)) <
        a + 2 * bZero / 5 - 2 * hi) : reduced b z (sourceEta b z) < 0 := by
  let eta := sourceEta b z
  let C := a - b
  let k := a - z
  let Imax := (a - lo + (hUpper - 2 * a ^ 2) / (2 * lo)) / (lo - zmax)
  have hbpos : 0 < b := lt_of_lt_of_le hlo hb.1
  have hC : 0 < C := by
    dsimp [C]
    linarith [hb.2]
  have hden : 0 < b - z := by linarith [hz.2, hb.1]
  have hk : 0 < k := by
    dsimp [k]
    linarith [hb.2, hz.2, hb.1]
  have hK : 0 < hUpper - 2 * a ^ 2 := by norm_num [hUpper, a]
  have hetaC : C < eta := by
    have ht : a < tZero := by norm_num [a, tZero]
    have hLz : 0 ≤ ellLower * z := mul_nonneg (by norm_num [ellLower]) hz.1
    dsimp [eta, C] at *
    dsimp [lowerEta] at heta
    linarith
  have hQ : moment b z eta = C ^ 2 := by
    dsimp [moment, eta, sourceEta, C]
    field_simp
    ring
  have hroot : Real.sqrt (moment b z eta) = C := by
    rw [hQ, Real.sqrt_sq_eq_abs, abs_of_pos hC]
  have hrecip : eta / k + C ^ 2 / (k * (b - z)) ≤ eta / (b - z) := by
    apply (le_div_iff₀ hden).mpr
    have hmul : (eta / k + C ^ 2 / (k * (b - z))) * (b - z) =
        eta - C * (eta - C) / k := by
      have hkne : a - z ≠ 0 := ne_of_gt hk
      dsimp [C, k]
      field_simp [hkne, ne_of_gt hden]
      ring
    rw [hmul]
    have hnonneg : 0 ≤ C * (eta - C) / k := by positivity
    linarith
  have hetaUpper : eta ≤ a - b + (hUpper - 2 * a ^ 2) / (2 * b) := by
    dsimp [eta, sourceEta]
    apply (div_le_iff₀ (show 0 < 2 * b by positivity)).mpr
    field_simp
    nlinarith [sq_nonneg z]
  have hUpperBound : a - b + (hUpper - 2 * a ^ 2) / (2 * b) ≤
      a - lo + (hUpper - 2 * a ^ 2) / (2 * lo) := by
    have hfrac : (hUpper - 2 * a ^ 2) / (2 * b) ≤
        (hUpper - 2 * a ^ 2) / (2 * lo) := by
      apply div_le_div_of_nonneg_left hK.le (by positivity)
      linarith [hb.1]
    linarith [hb.1]
  have hI : eta / k + C ^ 2 / (k * (b - z)) ≤ Imax := by
    apply hrecip.trans
    apply (div_le_div_iff₀ hden (sub_pos.mpr hpole)).mpr
    have hnum : 0 ≤ a - lo + (hUpper - 2 * a ^ 2) / (2 * lo) := by
      have : 0 < a - lo := by linarith [hb.1, hb.2]
      positivity
    have hdiff : lo - zmax ≤ b - z := by linarith [hb.1, hz.2]
    exact (mul_le_mul_of_nonneg_right (hetaUpper.trans hUpperBound)
      (sub_nonneg.mpr hpole.le)).trans (mul_le_mul_of_nonneg_left hdiff hnum)
  have hImax : 0 ≤ Imax := by
    dsimp [Imax]
    have : 0 < a - lo := by linarith [hb.1, hb.2]
    positivity
  have hprice := mul_le_mul_of_nonneg_left hI (sub_nonneg.mpr hb0)
  have hmass := mul_le_mul_of_nonneg_right (sub_le_sub_right hb.2 bZero) hImax
  have hR : min b ((eta + b - tZero) / ellUpper) ≤ b := min_le_left _ _
  have hid : reduced b z eta =
      (b - bZero) * (eta / k + C ^ 2 / (k * (b - z))) +
        7 * z / 18 + 11 * min b ((eta + b - tZero) / ellUpper) / 18 -
          (a - b) - 2 * bZero / 5 := by
    dsimp only [reduced]
    rw [hroot, hQ]
    simp only [C, min_self]
    dsimp [C, k]
    ring
  rw [hid]
  dsimp only [Imax] at hprice hmass
  linarith [hz.2, hb.1, hb.2, hpole]
set_option maxHeartbeats 2000000 in
theorem source_z_bound {b z blo zlo : ℝ}
    (hb : blo ≤ b) (hblo : 0 ≤ blo) (hz : 0 ≤ z) (hzlo : 0 ≤ zlo)
    (hineq : z ^ 2 + 2 * b * (tZero - a + ellLower * z) ≤ hUpper - 2 * a ^ 2)
    (hthreshold : hUpper - 2 * a ^ 2 <
      zlo ^ 2 + 2 * blo * (tZero - a + ellLower * zlo)) : z < zlo := by
  by_contra! hbad
  have ht : 0 < tZero - a := by norm_num [tZero, a]
  have hL : 0 < ellLower := by norm_num [ellLower]
  have hfirst := mul_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ tZero - a + ellLower * z by positivity)
  have hsecond := mul_nonneg (show 0 ≤ 2 * blo * ellLower by positivity)
    (sub_nonneg.mpr hbad)
  have hthird := mul_nonneg (sub_nonneg.mpr hbad) (add_nonneg hz hzlo)
  nlinarith
end Erdos1017.UniversalCornerScalar
end
end
-- UniversalCornerScalar
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.UniversalCornerScalar
set_option maxHeartbeats 2000000 in
theorem source_boundary {b z : ℝ} (hb : b ∈ Icc bZero (1 / 4))
    (hz : z ∈ Icc 0 b) (heta : lowerEta b z ≤ sourceEta b z) :
    reduced b z (sourceEta b z) < 0 := by
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num [bZero]) hb.1
  have hineq : z ^ 2 + 2 * b * (tZero - a + ellLower * z) ≤ hUpper - 2 * a ^ 2 := by
    have hmul := (le_div_iff₀ (show 0 < 2 * b by positivity)).mp heta
    dsimp [lowerEta, sourceEta] at *
    nlinarith
  have hb101 : b < 101 / 1000 := by
    have ht : 0 < tZero - a := by norm_num [tZero, a]
    have hprod : 0 ≤ 2 * b * ellLower * z := by
      exact mul_nonneg (by
        norm_num [ellLower]
        positivity) hz.1
    have hbound : b ≤ (hUpper - 2 * a ^ 2) / (2 * (tZero - a)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [sq_nonneg z]
    have hfixed : (hUpper - 2 * a ^ 2) / (2 * (tZero - a)) < (101 / 1000 : ℝ) := by
      norm_num [hUpper, a, tZero]
    exact hbound.trans_lt hfixed
  by_cases hlow : b ≤ 1 / 12
  · have hz30 : z < 3 / 100 := source_z_bound hb.1
      (by norm_num [bZero]) hz.1 (by norm_num) hineq
      (by norm_num [hUpper, a, tZero, ellLower, bZero])
    exact source_box hb.1 ⟨hb.1, hlow⟩ ⟨hz.1, hz30.le⟩
      (by norm_num [bZero]) (by norm_num [a]) (by norm_num [bZero]) heta
      (by norm_num [hUpper, a, bZero])
  · have hb12 : 1 / 12 ≤ b := le_of_not_ge hlow
    have hz15 : z < 3 / 200 := source_z_bound hb12 (by norm_num)
      hz.1 (by norm_num) hineq (by norm_num [hUpper, a, tZero, ellLower])
    exact source_box hb.1 ⟨hb12, hb101.le⟩ ⟨hz.1, hz15.le⟩
      (by norm_num) (by norm_num [a]) (by norm_num) heta
      (by norm_num [hUpper, a, bZero])
set_option maxHeartbeats 2000000 in
theorem relaxed_domain {A b u h ell gamma z q : ℝ}
    (hA : a < A) (hell : ell ∈ Icc ellLower ellUpper)
    (hh : h ≤ hUpper) (hgamma : gammaZero ell < gamma)
    (hb : 0 < b) (hbcap : b ≤ 1 - 2 * A)
    (hz : z ∈ Icc 0 (min (1 - 3 * A + b) ((1 - u - 2 * ell * A - 3 * gamma) / ell)))
    (hzu : z ≤ u) (hq : 0 ≤ q)
    (hholes : q + z ^ 2 ≤ h - A ^ 2 - b ^ 2 - 2 * b * (1 - A - b - u))
    (hprice : 0 < b * ell - gamma) :
    b ∈ Icc bZero (1 / 4) ∧ z ∈ Icc 0 b ∧
    lowerEta b z ≤ 2 * a - b - u ∧ 2 * a - b - u ≤ 2 * a - b - z ∧
    q ≤ moment b z (2 * a - b - u) := by
  have hellpos : 0 < ell := lt_of_lt_of_le (by norm_num [ellLower]) hell.1
  have hbsmall : b < a := by
    norm_num [a] at *
    linarith
  have hb0 : bZero ≤ b := by
    have hfactor : 0 ≤ b + hUpper := by
      norm_num [hUpper]
      positivity
    have hmul := mul_nonneg (sub_nonneg.mpr hell.2) hfactor
    dsimp [gammaZero, bZero, gConst, ellUpper, hUpper] at *
    nlinarith
  have hzsmall : z ≤ b := by
    have := hz.2.trans (min_le_left _ _)
    norm_num [a] at hA
    linarith
  have heta : lowerEta b z ≤ 2 * a - b - u := by
    have hrow := (le_div_iff₀ hellpos).mp (hz.2.trans (min_le_right _ _))
    have hAprod := mul_nonneg hellpos.le (sub_nonneg.mpr hA.le)
    have hLprod := mul_nonneg (sub_nonneg.mpr hell.1) hz.1
    have hK : 0 < 3 * hUpper - 2 * a := by norm_num [hUpper, a]
    have hEprod := mul_nonneg (sub_nonneg.mpr hell.2) hK.le
    have hid : tZero = 3 * gConst - a - ellUpper * (3 * hUpper - 2 * a) := by
      norm_num [tZero, gConst, a, ellUpper, hUpper]
    dsimp [lowerEta, gammaZero] at *
    norm_num [a] at *
    nlinarith
  have hbudget : q ≤ moment b z (2 * a - b - u) := by
    have hprod : 0 ≤ (A - a) * (A + a - 2 * b) := by
      apply mul_nonneg (sub_nonneg.mpr hA.le)
      linarith
    dsimp [moment]
    norm_num [a] at *
    nlinarith
  have hbquarter : b ≤ 1 / 4 := by
    by_contra! hbad
    have hprod : 0 ≤ (b - 1 / 4) * (2 * tZero - b - 1 / 4) := by
      apply mul_nonneg (by linarith)
      have ht : a + 1 / 4 < 2 * tZero := by norm_num [a, tZero]
      linarith
    have hLz : 0 ≤ 2 * b * ellLower * z := by
      exact mul_nonneg (by
        norm_num [ellLower]
        positivity) hz.1
    have hetaprod := mul_nonneg (show 0 ≤ 2 * b by positivity)
      (sub_nonneg.mpr heta)
    dsimp [lowerEta, moment, a, hUpper, tZero] at *
    nlinarith [sq_nonneg z]
  exact ⟨⟨hb0, hbquarter⟩, ⟨hz.1, hzsmall⟩, heta, by linarith, hbudget⟩
set_option maxHeartbeats 2000000 in
theorem paid_pole {b z eta q : ℝ}
    (hb : b ∈ Icc bZero (1 / 4)) (hz : z ∈ Icc 0 b)
    (heta : lowerEta b z ≤ eta) (hq : 0 ≤ q) (hbudget : q ≤ moment b z eta) :
    (1 / 200 : ℝ) < a - z - min (a - b) (Real.sqrt q) := by
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num [bZero]) hb.1
  have hb_eps : (1 / 200 : ℝ) < b := lt_of_lt_of_le (by norm_num [bZero]) hb.1
  by_contra! hbad
  have hminC := min_le_left (a - b) (Real.sqrt q)
  have hminRoot := min_le_right (a - b) (Real.sqrt q)
  have hzlo : b - 1 / 200 ≤ z := by linarith
  have hrootlo : a - b - 1 / 200 ≤ Real.sqrt q := by linarith [hz.2]
  have hCpos : 0 < a - b - 1 / 200 := by
    norm_num [a]
    linarith [hb.2]
  have hqlo : (a - b - 1 / 200) ^ 2 ≤ q := by
    nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg q,
      mul_nonneg (sub_nonneg.mpr hrootlo)
        (show 0 ≤ Real.sqrt q + (a - b - 1 / 200) by positivity)]
  have hzsq : (b - 1 / 200) ^ 2 ≤ z ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hzlo)
      (show 0 ≤ z + (b - 1 / 200) by linarith [hz.1])]
  have hL : 0 < ellLower := by norm_num [ellLower]
  have hetalo : tZero - b + ellLower * (b - 1 / 200) ≤ eta := by
    dsimp [lowerEta] at heta
    nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hzlo)]
  have hetaprod := mul_nonneg (show 0 ≤ 2 * b by positivity)
    (sub_nonneg.mpr hetalo)
  let pole (b : ℝ) := 2 * a ^ 2 - 2 * a / 200 + 2 / 200 ^ 2 +
    (1 + 2 * ellLower) * b ^ 2 + 2 * b * (tZero - a - ellLower / 200) - hUpper
  have hbase : 0 < pole bZero := by norm_num [pole, a, ellLower, tZero, hUpper, bZero]
  have hdiff : 0 ≤ (b - bZero) *
      ((1 + 2 * ellLower) * (b + bZero) + 2 * (tZero - a - ellLower / 200)) := by
    apply mul_nonneg (sub_nonneg.mpr hb.1)
    have hconst : 0 < tZero - a - ellLower / 200 := by
      norm_num [tZero, a, ellLower]
    have hbZero : 0 < bZero := by norm_num [bZero]
    positivity
  have hid : pole b - pole bZero = (b - bZero) *
      ((1 + 2 * ellLower) * (b + bZero) + 2 * (tZero - a - ellLower / 200)) := by
    dsimp [pole]
    ring
  have hpositive : 0 < pole b := by linarith
  dsimp [moment, pole] at *
  nlinarith
def reciprocal (k C eta q : ℝ) : ℝ :=
  eta / k + q / (k * (k - min C (Real.sqrt q)))
set_option maxHeartbeats 2000000 in
theorem reciprocal_le {k k' C C' eta eta' q Q : ℝ}
    (hk' : 0 < k') (hk : k' ≤ k) (hC : C ≤ C')
    (heta : 0 ≤ eta) (heta' : eta ≤ eta') (hq : 0 ≤ q) (hQ : q ≤ Q)
    (hpole : 0 < k' - min C' (Real.sqrt Q)) :
    reciprocal k C eta q ≤ reciprocal k' C' eta' Q := by
  have hkpos : 0 < k := lt_of_lt_of_le hk' hk
  have halpha : min C (Real.sqrt q) ≤ min C' (Real.sqrt Q) :=
    min_le_min hC (Real.sqrt_le_sqrt hQ)
  have hgap : k' - min C' (Real.sqrt Q) ≤ k - min C (Real.sqrt q) := by linarith
  have hden : k' * (k' - min C' (Real.sqrt Q)) ≤
      k * (k - min C (Real.sqrt q)) :=
    mul_le_mul hk hgap hpole.le hkpos.le
  have hfirst : eta / k ≤ eta' / k' :=
    (div_le_div_of_nonneg_left heta hk' hk).trans
      (div_le_div_of_nonneg_right heta' hk'.le)
  have hsecond : q / (k * (k - min C (Real.sqrt q))) ≤
      Q / (k' * (k' - min C' (Real.sqrt Q))) :=
    (div_le_div_of_nonneg_left hq (mul_pos hk' hpole) hden).trans
      (div_le_div_of_nonneg_right hQ (mul_nonneg hk'.le hpole.le))
  exact add_le_add hfirst hsecond
set_option maxHeartbeats 2000000 in
theorem min_cap_loss {ell E b K t : ℝ}
    (hell : 0 < ell) (hE : ell ≤ E) (hb : K ≤ b) :
    min b (K + t / ell) - min b (K + t / E) ≤ (E - ell) * (b - K) / E := by
  have hEpos : 0 < E := lt_of_lt_of_le hell hE
  apply (le_div_iff₀ hEpos).mpr
  by_cases hconstant : b ≤ K + t / E
  · rw [min_eq_left hconstant]
    have hleft := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (min_le_left b (K + t / ell))) hEpos.le
    have hright := mul_nonneg (sub_nonneg.mpr hE) (sub_nonneg.mpr hb)
    linarith
  · rw [min_eq_right (le_of_not_ge hconstant)]
    have hfirst := mul_nonneg (sub_nonneg.mpr hE)
      (sub_nonneg.mpr (min_le_left b (K + t / ell)))
    have hsecond := (le_div_iff₀ hell).mp
      (show min b (K + t / ell) - K ≤ t / ell by linarith [min_le_right b (K + t / ell)])
    have hid : (min b (K + t / ell) - (K + t / E)) * E =
        (E - ell) * min b (K + t / ell) +
          (min b (K + t / ell) - K) * ell - (E - ell) * K - t := by
      field_simp
      ring
    rw [hid]
    nlinarith only [hfirst, hsecond]
set_option maxHeartbeats 2000000 in
theorem ell_shift {b z u ell I0 : ℝ}
    (hb : b ∈ Icc bZero (1 / 4)) (hz : 0 ≤ z)
    (hell : ell ∈ Icc ellLower ellUpper) (hI : 3 * (tZero - b) ≤ I0) :
    (b * ell - gammaZero ell) * I0 + (ell - 1 / 2) * z +
        min b ((1 - u - 2 * ell * a - 3 * gammaZero ell) / ell) / 2 -
          ell * (a - b) - 2 * gammaZero ell / 5 ≤
    (b * ellUpper - gammaZero ellUpper) * I0 + (ellUpper - 1 / 2) * z +
        min b ((1 - u - 2 * ellUpper * a - 3 * gammaZero ellUpper) / ellUpper) / 2 -
          ellUpper * (a - b) - 2 * gammaZero ellUpper / 5 := by
  let K := 3 * hUpper - 2 * a
  let t := 1 - u - 3 * gConst
  have hellpos : 0 < ell := lt_of_lt_of_le (by norm_num [ellLower]) hell.1
  have hEpos : 0 < ellUpper := by norm_num [ellUpper]
  have hLpos : 0 < ellLower := by norm_num [ellLower]
  have hbK : K ≤ b := by
    have hfixed : K < bZero := by norm_num [K, hUpper, a, bZero]
    linarith [hb.1]
  have hcap := min_cap_loss (t := t) hellpos hell.2 hbK
  have hloss : (ellUpper - ell) * (b - K) / ellUpper ≤
      (ellUpper - ell) * (b - K) / ellLower :=
    div_le_div_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr hell.2) (sub_nonneg.mpr hbK)) hLpos
      (by norm_num [ellLower, ellUpper])
  have hleftId : (1 - u - 2 * ell * a - 3 * gammaZero ell) / ell = K + t / ell := by
    dsimp [K, t, gammaZero]
    field_simp
    ring
  have hrightId : (1 - u - 2 * ellUpper * a - 3 * gammaZero ellUpper) / ellUpper =
      K + t / ellUpper := by
    dsimp [K, t, gammaZero]
    field_simp
    ring
  let slope (b : ℝ) := 3 * (b + hUpper) * (tZero - b) + b - a + 2 * hUpper / 5 -
    (b - K) / (2 * ellLower)
  have hslope : 0 < slope b := by
    have hpoly := quadratic_positive (by norm_num [bZero]) hb (by norm_num : (-3 : ℝ) ≤ 0)
      (c0 := 3 * hUpper * tZero - a + 2 * hUpper / 5 + K / (2 * ellLower))
      (c1 := 3 * (tZero - hUpper) + 1 - 1 / (2 * ellLower))
      (by norm_num [K, a, hUpper, tZero, ellLower, bZero])
      (by norm_num [K, a, hUpper, tZero, ellLower])
    convert hpoly using 1
    dsimp [slope]
    ring
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num [bZero]) hb.1
  have hHpos : 0 < hUpper := by norm_num [hUpper]
  have hIprod := mul_nonneg (show 0 ≤ b + hUpper by positivity) (sub_nonneg.mpr hI)
  have hslopeProd := mul_nonneg (sub_nonneg.mpr hell.2) hslope.le
  have hwhole : 0 ≤ (ellUpper - ell) *
      ((b + hUpper) * I0 + z + b - a + 2 * hUpper / 5 -
        (b - K) / (2 * ellLower)) := by
    apply mul_nonneg (sub_nonneg.mpr hell.2)
    dsimp [slope] at hslope
    linarith
  rw [hleftId, hrightId]
  have hcap' := hcap.trans hloss
  have hid : (ellUpper - ell) *
      ((b + hUpper) * I0 + z + b - a + 2 * hUpper / 5) =
      (ellUpper * b - gammaZero ellUpper) * I0 + (ellUpper - 1 / 2) * z -
        ellUpper * (a - b) - 2 * gammaZero ellUpper / 5 -
      ((ell * b - gammaZero ell) * I0 + (ell - 1 / 2) * z -
        ell * (a - b) - 2 * gammaZero ell / 5) := by
    dsimp [gammaZero]
    ring
  dsimp [gammaZero] at *
  dsimp only [ellLower] at hwhole hcap'
  ring_nf at hwhole hcap' hid ⊢
  linarith only [hwhole, hcap', hid]
def priceState (A b u ell gamma z q : ℝ) : ℝ :=
  (b * ell - gamma) * reciprocal (A - z) (1 - 2 * A - b) (1 - A - b - u) q +
  (ell - 1 / 2) * z + min (1 - 3 * A + b) ((1 - u - 2 * ell * A - 3 * gamma) / ell) / 2 -
  ell * (A - b) - 2 * gamma / 5
set_option maxHeartbeats 2000000 in
theorem price_le_reduced {A b u h ell gamma z q : ℝ}
    (hA : a < A) (hell : ell ∈ Icc ellLower ellUpper)
    (hh : h ≤ hUpper) (hgamma : gammaZero ell < gamma)
    (hb : 0 < b) (hbcap : b ≤ 1 - 2 * A) (hu : u ∈ Ico 0 (1 - 2 * A))
    (hz : z ∈ Icc 0 (min (1 - 3 * A + b) ((1 - u - 2 * ell * A - 3 * gamma) / ell)))
    (hzu : z ≤ u) (hq : 0 ≤ q)
    (hholes : q + z ^ 2 ≤ h - A ^ 2 - b ^ 2 - 2 * b * (1 - A - b - u))
    (hprice : 0 < b * ell - gamma) :
    priceState A b u ell gamma z q ≤ ellUpper * reduced b z (2 * a - b - u) := by
  obtain ⟨hbmem, hzmem, heta, hetau, hQ⟩ :=
    relaxed_domain hA hell hh hgamma hb hbcap hz hzu hq hholes hprice
  let eta := 2 * a - b - u
  let Q := moment b z eta
  let I0 := reciprocal (a - z) (a - b) eta Q
  have hk : 0 < a - z := by
    norm_num [a]
    linarith [hzmem.2, hbmem.2]
  have hQpos : 0 ≤ Q := hq.trans hQ
  have hpole := paid_pole hbmem hzmem heta hQpos le_rfl
  have hellpos : 0 < ell := lt_of_lt_of_le (by norm_num [ellLower]) hell.1
  have heta0 : 0 ≤ 1 - A - b - u := by
    norm_num [a] at hA
    linarith [hu.2]
  have hetaLE : 1 - A - b - u ≤ eta := by
    dsimp [eta, a]
    norm_num [a] at hA
    linarith
  have hCLE : 1 - 2 * A - b ≤ a - b := by
    norm_num [a] at hA ⊢
    linarith
  have hrecip : reciprocal (A - z) (1 - 2 * A - b) (1 - A - b - u) q ≤ I0 := by
    apply reciprocal_le hk (by linarith) hCLE heta0 hetaLE hq hQ
    linarith
  have hetapos : 0 ≤ eta := by
    have ht : (1 / 4 : ℝ) < tZero := by norm_num [tZero]
    have hLz : 0 ≤ ellLower * z := mul_nonneg (by norm_num [ellLower]) hzmem.1
    dsimp [lowerEta] at heta
    dsimp [eta]
    linarith [hbmem.2]
  have hIpos : 0 ≤ I0 := by
    dsimp [I0, reciprocal]
    exact add_nonneg (div_nonneg hetapos hk.le)
      (div_nonneg hQpos (mul_nonneg hk.le (by linarith)))
  have hIbound : 3 * (tZero - b) ≤ I0 := by
    have hfirst : 3 * eta ≤ eta / (a - z) := by
      apply (le_div_iff₀ hk).mpr
      have hprod := mul_nonneg hetapos hzmem.1
      norm_num [a]
      nlinarith only [hprod]
    have hsecond : 0 ≤ Q / ((a - z) * (a - z - min (a - b) (Real.sqrt Q))) :=
      div_nonneg hQpos (mul_nonneg hk.le (by linarith))
    have hLz : 0 ≤ ellLower * z := mul_nonneg (by norm_num [ellLower]) hzmem.1
    dsimp [lowerEta] at heta
    dsimp [I0, reciprocal]
    linarith
  have hcost : (b * ell - gamma) *
      reciprocal (A - z) (1 - 2 * A - b) (1 - A - b - u) q ≤
      (b * ell - gammaZero ell) * I0 :=
    (mul_le_mul_of_nonneg_left hrecip hprice.le).trans
      (mul_le_mul_of_nonneg_right (by linarith [hgamma]) hIpos)
  have hR : min (1 - 3 * A + b) ((1 - u - 2 * ell * A - 3 * gamma) / ell) ≤
      min b ((1 - u - 2 * ell * a - 3 * gammaZero ell) / ell) := by
    apply min_le_min (by
      norm_num [a] at hA
      linarith)
    apply div_le_div_of_nonneg_right _ hellpos.le
    nlinarith [mul_nonneg hellpos.le (sub_nonneg.mpr hA.le)]
  have hfirst : priceState A b u ell gamma z q ≤
      (b * ell - gammaZero ell) * I0 + (ell - 1 / 2) * z +
        min b ((1 - u - 2 * ell * a - 3 * gammaZero ell) / ell) / 2 -
          ell * (a - b) - 2 * gammaZero ell / 5 := by
    dsimp [priceState]
    nlinarith [mul_nonneg hellpos.le (sub_nonneg.mpr hA.le)]
  have hsecond := ell_shift (u := u) hbmem hzmem.1 hell hIbound
  have hRident : (1 - u - 2 * ellUpper * a - 3 * gammaZero ellUpper) / ellUpper =
      (eta + b - tZero) / ellUpper := by
    dsimp [eta, gammaZero]
    norm_num [a, ellUpper, gConst, hUpper, tZero]
    ring
  have hfinal : (b * ellUpper - gammaZero ellUpper) * I0 + (ellUpper - 1 / 2) * z +
      min b ((1 - u - 2 * ellUpper * a - 3 * gammaZero ellUpper) / ellUpper) / 2 -
        ellUpper * (a - b) - 2 * gammaZero ellUpper / 5 =
      ellUpper * reduced b z eta := by
    rw [hRident]
    dsimp [I0, reciprocal, Q, reduced, gammaZero]
    norm_num [ellUpper, gConst, hUpper, bZero]
    ring
  exact hfirst.trans (hsecond.trans_eq hfinal)
def radicalReciprocal (k Q : ℝ) : ℝ := Q / (k * (k - Real.sqrt Q))
def radicalFirst (k Q : ℝ) : ℝ :=
  (2 * k - Real.sqrt Q) / (2 * k * (k - Real.sqrt Q) ^ 2)
def radicalSecond (k Q : ℝ) : ℝ :=
  (3 * k - Real.sqrt Q) / (4 * k * Real.sqrt Q * (k - Real.sqrt Q) ^ 3)
end Erdos1017.UniversalCornerScalar
end
end
-- UniversalCornerScalar
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.UniversalCornerScalar
set_option maxHeartbeats 2000000 in
theorem radical_convex {k M : ℝ} (hk : 0 < k) (_hM : 0 ≤ M)
    (hpole : Real.sqrt M < k) : ConvexOn ℝ (Icc 0 M) (radicalReciprocal k) := by
  have hroot : ∀ x ∈ Icc 0 M, Real.sqrt x < k := by
    intro x hx
    exact (Real.sqrt_le_sqrt hx.2).trans_lt hpole
  have hcontinuous : ContinuousOn (radicalReciprocal k) (Icc 0 M) := by
    unfold radicalReciprocal
    apply continuousOn_id.div
    · exact continuousOn_const.mul (continuousOn_const.sub Real.continuous_sqrt.continuousOn)
    · intro x hx
      exact ne_of_gt (mul_pos hk (sub_pos.mpr (hroot x hx)))
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 M) hcontinuous
    (f' := radicalFirst k) (f'' := radicalSecond k)
  · intro x hx
    rw [interior_Icc] at hx
    have hr : 0 < Real.sqrt x := Real.sqrt_pos.2 hx.1
    have hgap : 0 < k - Real.sqrt x := sub_pos.mpr (hroot x ⟨hx.1.le, hx.2.le⟩)
    have hs := Real.hasDerivAt_sqrt (ne_of_gt hx.1)
    have hd := (hasDerivAt_id x).div
      ((hasDerivAt_const x k).mul ((hasDerivAt_const x k).sub hs))
      (ne_of_gt (mul_pos hk hgap))
    apply HasDerivAt.hasDerivWithinAt
    convert hd using 1
    · rfl
    · dsimp [radicalFirst]
      field_simp [ne_of_gt hk, ne_of_gt hr, ne_of_gt hgap]
      nlinarith [Real.sq_sqrt hx.1.le]
  · intro x hx
    rw [interior_Icc] at hx
    have hr : 0 < Real.sqrt x := Real.sqrt_pos.2 hx.1
    have hgap : 0 < k - Real.sqrt x := sub_pos.mpr (hroot x ⟨hx.1.le, hx.2.le⟩)
    have hs := Real.hasDerivAt_sqrt (ne_of_gt hx.1)
    have hnum := (hasDerivAt_const x (2 * k)).sub hs
    have hden := (hasDerivAt_const x (2 * k)).mul
      (((hasDerivAt_const x k).sub hs).pow 2)
    have hd := hnum.div hden
      (ne_of_gt (mul_pos (show 0 < 2 * k by positivity) (sq_pos_of_pos hgap)))
    apply HasDerivAt.hasDerivWithinAt
    convert hd using 1
    · rfl
    · dsimp [radicalSecond]
      field_simp [ne_of_gt hk, ne_of_gt hr, ne_of_gt hgap]
      ring
  · intro x hx
    rw [interior_Icc] at hx
    have hr : 0 < Real.sqrt x := Real.sqrt_pos.2 hx.1
    have hgap : 0 < k - Real.sqrt x := sub_pos.mpr (hroot x ⟨hx.1.le, hx.2.le⟩)
    dsimp [radicalSecond]
    have hnum : 0 ≤ 3 * k - Real.sqrt x := by linarith
    positivity
set_option maxHeartbeats 2000000 in
theorem affine_convex {D : Set ℝ} (hD : Convex ℝ D) (p v : ℝ) :
    ConvexOn ℝ D (fun eta => p + v * eta) := by
  refine ⟨hD, ?_⟩
  intro x hx y hy t w ht hw htw
  simp only [smul_eq_mul]
  have hp : p * (t + w) = p := by rw [htw, mul_one]
  nlinarith only [hp]
set_option maxHeartbeats 2000000 in
theorem radical_affine_convex {D : Set ℝ} {k M d p v Q0 Q1 : ℝ}
    (hD : Convex ℝ D) (hd : 0 ≤ d)
    (hg : ConvexOn ℝ (Icc 0 M) (radicalReciprocal k))
    (hQ : ∀ eta ∈ D, Q0 - Q1 * eta ∈ Icc 0 M) :
    ConvexOn ℝ D (fun eta => d * radicalReciprocal k (Q0 - Q1 * eta) + p + v * eta) := by
  refine ⟨hD, ?_⟩
  intro x hx y hy t w ht hw htw
  have hconv := hg.2 (hQ x hx) (hQ y hy) ht hw htw
  simp only [smul_eq_mul] at hconv ⊢
  have hid : Q0 - Q1 * (t * x + w * y) = t * (Q0 - Q1 * x) + w * (Q0 - Q1 * y) := by
    have hQ0 : Q0 * (t + w) = Q0 := by rw [htw, mul_one]
    nlinarith only [hQ0]
  rw [hid]
  have hmul := mul_nonneg hd (sub_nonneg.mpr hconv)
  have hp : p * (t + w) = p := by rw [htw, mul_one]
  nlinarith only [hmul, hp]
set_option maxHeartbeats 2000000 in
theorem reduced_convex_cell {D : Set ℝ} {b z : ℝ}
    (hD : Convex ℝ D) (hb : b ∈ Icc bZero (1 / 4)) (hz : z ∈ Icc 0 b)
    (hdom : ∀ eta ∈ D, lowerEta b z ≤ eta ∧ 0 ≤ moment b z eta)
    (hR : ∃ r0 r1 : ℝ, ∀ eta ∈ D,
      min b ((eta + b - tZero) / ellUpper) = r0 + r1 * eta)
    (hC : (∀ eta ∈ D, eta ≤ sourceEta b z) ∨ (∀ eta ∈ D, sourceEta b z ≤ eta)) :
    ConvexOn ℝ D (reduced b z) := by
  obtain ⟨r0, r1, hR⟩ := hR
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num [bZero]) hb.1
  have hCpos : 0 < a - b := by
    norm_num [a]
    linarith [hb.2]
  have hk : 0 < a - z := by
    norm_num [a]
    linarith [hz.2, hb.2]
  have hmoment : ∀ eta ∈ D, (1 / 200 : ℝ) <
      a - z - min (a - b) (Real.sqrt (moment b z eta)) := by
    intro eta heta
    exact paid_pole hb hz (hdom eta heta).1 (hdom eta heta).2 le_rfl
  rcases hC with hC | hC
  · by_cases hne : D.Nonempty
    · obtain ⟨eta0, heta0⟩ := hne
      have hmomentC : ∀ eta ∈ D, (a - b) ^ 2 ≤ moment b z eta := by
        intro eta heta
        have hmul := (le_div_iff₀ (show 0 < 2 * b by positivity)).mp (hC eta heta)
        dsimp [sourceEta, moment] at *
        nlinarith
      have hmin : ∀ eta ∈ D, min (a - b) (Real.sqrt (moment b z eta)) = a - b := by
        intro eta heta
        apply min_eq_left
        apply (Real.le_sqrt hCpos.le (hdom eta heta).2).mpr
        exact hmomentC eta heta
      have hden : 0 < b - z := by
        have hp := hmoment eta0 heta0
        rw [hmin eta0 heta0] at hp
        linarith
      let den := (a - z) * (b - z)
      have hdenne : den ≠ 0 := ne_of_gt (mul_pos hk hden)
      let p := (b - bZero) * (hUpper - a ^ 2 - b ^ 2 - z ^ 2) / den +
        7 * z / 18 + 11 * r0 / 18 - (a - b) - 2 * bZero / 5
      let v := -(b - bZero) * (b + z) / den + 11 * r1 / 18
      apply (affine_convex hD p v).congr
      intro eta heta
      dsimp only
      dsimp only [reduced]
      rw [hmin eta heta, hR eta heta]
      dsimp [p, v, den, moment]
      field_simp [ne_of_gt hk, ne_of_gt hden]
      ring
    · have hempty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hempty]
      exact ⟨convex_empty, by simp⟩
  · let k := a - z
    let M := (k - 1 / 200) ^ 2
    have hk' : (1 / 200 : ℝ) < k := by
      dsimp [k]
      norm_num [a]
      linarith [hz.2, hb.2]
    have hmin : ∀ eta ∈ D, min (a - b) (Real.sqrt (moment b z eta)) =
        Real.sqrt (moment b z eta) := by
      intro eta heta
      apply min_eq_right
      apply (Real.sqrt_le_iff).mpr
      refine ⟨hCpos.le, ?_⟩
      have hmul := (div_le_iff₀ (show 0 < 2 * b by positivity)).mp (hC eta heta)
      dsimp [sourceEta, moment] at *
      nlinarith
    have hQ : ∀ eta ∈ D, hUpper - a ^ 2 - b ^ 2 - z ^ 2 - (2 * b) * eta ∈ Icc 0 M := by
      intro eta heta
      have hp := hmoment eta heta
      rw [hmin eta heta] at hp
      have hq := (hdom eta heta).2
      have hr := Real.sqrt_nonneg (moment b z eta)
      have hsquare := Real.sq_sqrt hq
      constructor
      · exact hq
      · dsimp [M, k]
        change moment b z eta ≤ (a - z - 1 / 200) ^ 2
        nlinarith
    have hg : ConvexOn ℝ (Icc 0 M) (radicalReciprocal k) := by
      apply radical_convex (by linarith) (sq_nonneg _)
      rw [Real.sqrt_sq_eq_abs, abs_of_pos (by linarith : 0 < k - 1 / 200)]
      linarith
    let p := 7 * z / 18 + 11 * r0 / 18 - (a - b) - 2 * bZero / 5
    let v := (b - bZero) / k + 11 * r1 / 18
    apply (radical_affine_convex hD (sub_nonneg.mpr hb.1) hg hQ
      (p := p) (v := v)).congr
    intro eta heta
    dsimp only
    dsimp only [reduced]
    rw [hmin eta heta, hR eta heta]
    dsimp [radicalReciprocal, p, v, k, moment]
    ring
set_option maxHeartbeats 2000000 in
theorem negative_with_two_cuts {f : ℝ → ℝ} {l r u v x : ℝ}
    (h00 : ConvexOn ℝ (Icc l r ∩ Iic u ∩ Iic v) f)
    (h01 : ConvexOn ℝ (Icc l r ∩ Iic u ∩ Ici v) f)
    (h10 : ConvexOn ℝ (Icc l r ∩ Ici u ∩ Iic v) f)
    (h11 : ConvexOn ℝ (Icc l r ∩ Ici u ∩ Ici v) f)
    (hl : f l < 0) (hr : f r < 0)
    (hu : u ∈ Icc l r → f u < 0) (hv : v ∈ Icc l r → f v < 0)
    (hx : x ∈ Icc l r) : f x < 0 := by
  have hn {y : ℝ} (hy : y ∈ Icc l r) (he : y = l ∨ y = r ∨ y = u ∨ y = v) :
      f y < 0 := by
    rcases he with rfl | rfl | rfl | rfl
    · exact hl
    · exact hr
    · exact hu hy
    · exact hv hy
  have hmin (a b : ℝ) : min a b = a ∨ min a b = b := by
    rcases le_total a b with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (min_eq_right h)
  have hmax (a b : ℝ) : max a b = a ∨ max a b = b := by
    rcases le_total b a with h | h
    · exact Or.inl (max_eq_left h)
    · exact Or.inr (max_eq_right h)
  have hlr : l ≤ r := hx.1.trans hx.2
  by_cases hxu : x ≤ u
  · by_cases hxv : x ≤ v
    · let b := min r (min u v)
      have hxb : x ≤ b := le_min hx.2 (le_min hxu hxv)
      have hb : b ∈ Icc l r := ⟨hx.1.trans hxb, min_le_left _ _⟩
      have hbu : b ≤ u := (min_le_right _ _).trans (min_le_left _ _)
      have hbv : b ≤ v := (min_le_right _ _).trans (min_le_right _ _)
      have hfb : f b < 0 := by
        rcases hmin r (min u v) with he | he
        · exact hn hb (Or.inr (Or.inl he))
        · rcases hmin u v with he' | he'
          · exact hn hb (Or.inr (Or.inr (Or.inl (he.trans he'))))
          · exact hn hb (Or.inr (Or.inr (Or.inr (he.trans he'))))
      exact (h00.le_max_of_mem_Icc
        ⟨⟨⟨le_rfl, hlr⟩, hx.1.trans hxu⟩, hx.1.trans hxv⟩
        ⟨⟨hb, hbu⟩, hbv⟩ ⟨hx.1, hxb⟩).trans_lt (max_lt hl hfb)
    · let a := max l v
      let b := min r u
      have hax : a ≤ x := max_le hx.1 (le_of_not_ge hxv)
      have hxb : x ≤ b := le_min hx.2 hxu
      have ha : a ∈ Icc l r := ⟨le_max_left _ _, hax.trans hx.2⟩
      have hb : b ∈ Icc l r := ⟨hx.1.trans hxb, min_le_left _ _⟩
      have hfa : f a < 0 := by
        rcases hmax l v with he | he
        · exact hn ha (Or.inl he)
        · exact hn ha (Or.inr (Or.inr (Or.inr he)))
      have hfb : f b < 0 := by
        rcases hmin r u with he | he
        · exact hn hb (Or.inr (Or.inl he))
        · exact hn hb (Or.inr (Or.inr (Or.inl he)))
      exact (h01.le_max_of_mem_Icc
        ⟨⟨ha, hax.trans hxu⟩, show v ≤ a from le_max_right l v⟩
        ⟨⟨hb, show b ≤ u from min_le_right r u⟩, (le_of_not_ge hxv).trans hxb⟩
        ⟨hax, hxb⟩).trans_lt (max_lt hfa hfb)
  · by_cases hxv : x ≤ v
    · let a := max l u
      let b := min r v
      have hax : a ≤ x := max_le hx.1 (le_of_not_ge hxu)
      have hxb : x ≤ b := le_min hx.2 hxv
      have ha : a ∈ Icc l r := ⟨le_max_left _ _, hax.trans hx.2⟩
      have hb : b ∈ Icc l r := ⟨hx.1.trans hxb, min_le_left _ _⟩
      have hfa : f a < 0 := by
        rcases hmax l u with he | he
        · exact hn ha (Or.inl he)
        · exact hn ha (Or.inr (Or.inr (Or.inl he)))
      have hfb : f b < 0 := by
        rcases hmin r v with he | he
        · exact hn hb (Or.inr (Or.inl he))
        · exact hn hb (Or.inr (Or.inr (Or.inr he)))
      exact (h10.le_max_of_mem_Icc
        ⟨⟨ha, show u ≤ a from le_max_right l u⟩, hax.trans hxv⟩
        ⟨⟨hb, (le_of_not_ge hxu).trans hxb⟩, show b ≤ v from min_le_right r v⟩
        ⟨hax, hxb⟩).trans_lt (max_lt hfa hfb)
    · let a := max l (max u v)
      have hax : a ≤ x := max_le hx.1 (max_le (le_of_not_ge hxu) (le_of_not_ge hxv))
      have ha : a ∈ Icc l r := ⟨le_max_left _ _, hax.trans hx.2⟩
      have hau : u ≤ a := (le_max_left _ _).trans (le_max_right _ _)
      have hav : v ≤ a := (le_max_right _ _).trans (le_max_right _ _)
      have hfa : f a < 0 := by
        rcases hmax l (max u v) with he | he
        · exact hn ha (Or.inl he)
        · rcases hmax u v with he' | he'
          · exact hn ha (Or.inr (Or.inr (Or.inl (he.trans he'))))
          · exact hn ha (Or.inr (Or.inr (Or.inr (he.trans he'))))
      exact (h11.le_max_of_mem_Icc ⟨⟨ha, hau⟩, hav⟩
        ⟨⟨⟨hlr, le_rfl⟩, (le_of_not_ge hxu).trans hx.2⟩,
          (le_of_not_ge hxv).trans hx.2⟩ ⟨hax, hx.2⟩).trans_lt (max_lt hfa hr)
set_option maxHeartbeats 2000000 in
theorem cap_affine_left {D : Set ℝ} {b : ℝ}
    (hD : ∀ eta ∈ D, eta ≤ capEta b) :
    ∃ r0 r1 : ℝ, ∀ eta ∈ D,
      min b ((eta + b - tZero) / ellUpper) = r0 + r1 * eta := by
  refine ⟨(b - tZero) / ellUpper, 1 / ellUpper, ?_⟩
  intro eta heta
  have hle : (eta + b - tZero) / ellUpper ≤ b := by
    have h := hD eta heta
    dsimp [capEta] at h
    norm_num [ellUpper]
    linarith
  rw [min_eq_right hle]
  ring
set_option maxHeartbeats 2000000 in
theorem cap_affine_right {D : Set ℝ} {b : ℝ}
    (hD : ∀ eta ∈ D, capEta b ≤ eta) :
    ∃ r0 r1 : ℝ, ∀ eta ∈ D,
      min b ((eta + b - tZero) / ellUpper) = r0 + r1 * eta := by
  refine ⟨b, 0, ?_⟩
  intro eta heta
  have hle : b ≤ (eta + b - tZero) / ellUpper := by
    have h := hD eta heta
    dsimp [capEta] at h
    norm_num [ellUpper]
    linarith
  rw [min_eq_left hle]
  ring
set_option maxHeartbeats 2000000 in
theorem reduced_negative {b z eta : ℝ} (hb : b ∈ Icc bZero (1 / 4))
    (hz : z ∈ Icc 0 b) (heta : lowerEta b z ≤ eta)
    (hu : eta ≤ 2 * a - b - z) (hQ : 0 ≤ moment b z eta) : reduced b z eta < 0 := by
  let l := lowerEta b z
  let r := min (2 * a - b - z) ((hUpper - a ^ 2 - b ^ 2 - z ^ 2) / (2 * b))
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num [bZero]) hb.1
  have hupper : eta ≤ (hUpper - a ^ 2 - b ^ 2 - z ^ 2) / (2 * b) := by
    apply (le_div_iff₀ (show 0 < 2 * b by positivity)).mpr
    dsimp [moment] at hQ
    linarith
  have hmem : eta ∈ Icc l r := ⟨heta, le_min hu hupper⟩
  have hlr : l ≤ r := hmem.1.trans hmem.2
  have hdom : ∀ t ∈ Icc l r, lowerEta b z ≤ t ∧ 0 ≤ moment b z t := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    have hright := ht.2.trans (min_le_right _ _)
    have hmul := (le_div_iff₀ (show 0 < 2 * b by positivity)).mp hright
    dsimp [moment]
    linarith
  have h00 : ConvexOn ℝ (Icc l r ∩ Iic (capEta b) ∩ Iic (sourceEta b z)) (reduced b z) := by
    apply reduced_convex_cell (((convex_Icc l r).inter (convex_Iic _)).inter (convex_Iic _)) hb hz
    · intro t ht
      exact hdom t ht.1.1
    · exact cap_affine_left (fun t ht => ht.1.2)
    · exact Or.inl (fun t ht => ht.2)
  have h01 : ConvexOn ℝ (Icc l r ∩ Iic (capEta b) ∩ Ici (sourceEta b z)) (reduced b z) := by
    apply reduced_convex_cell (((convex_Icc l r).inter (convex_Iic _)).inter (convex_Ici _)) hb hz
    · intro t ht
      exact hdom t ht.1.1
    · exact cap_affine_left (fun t ht => ht.1.2)
    · exact Or.inr (fun t ht => ht.2)
  have h10 : ConvexOn ℝ (Icc l r ∩ Ici (capEta b) ∩ Iic (sourceEta b z)) (reduced b z) := by
    apply reduced_convex_cell (((convex_Icc l r).inter (convex_Ici _)).inter (convex_Iic _)) hb hz
    · intro t ht
      exact hdom t ht.1.1
    · exact cap_affine_right (fun t ht => ht.1.2)
    · exact Or.inl (fun t ht => ht.2)
  have h11 : ConvexOn ℝ (Icc l r ∩ Ici (capEta b) ∩ Ici (sourceEta b z)) (reduced b z) := by
    apply reduced_convex_cell (((convex_Icc l r).inter (convex_Ici _)).inter (convex_Ici _)) hb hz
    · intro t ht
      exact hdom t ht.1.1
    · exact cap_affine_right (fun t ht => ht.1.2)
    · exact Or.inr (fun t ht => ht.2)
  apply negative_with_two_cuts h00 h01 h10 h11
  · exact lower_boundary hb hz (hdom l ⟨le_rfl, hlr⟩).2
  · rcases le_total (2 * a - b - z) ((hUpper - a ^ 2 - b ^ 2 - z ^ 2) / (2 * b)) with h | h
    · have heq : r = 2 * a - b - z := min_eq_left h
      rw [heq]
      apply mass_boundary hb hz
      rw [← heq]
      exact (hdom r ⟨hlr, le_rfl⟩).2
    · have heq : r = (hUpper - a ^ 2 - b ^ 2 - z ^ 2) / (2 * b) := min_eq_right h
      rw [heq]
      exact zero_boundary hb hz
  · intro ht
    exact cap_boundary hb hz (hdom (capEta b) ht).2
  · intro ht
    exact source_boundary hb hz ht.1
  · exact hmem
end Erdos1017.UniversalCornerScalar
end
end
-- UniversalCornerScalar
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.UniversalCornerScalar
theorem positive_price_false {A b u h ell c z q : ℝ}
    (hA : A ∈ Ioo (1 / 3 : ℝ) (369 / 1000))
    (hell : ell ∈ Icc (363 / 589 : ℝ) (9 / 11))
    (hh : h < (23243417 / 10 ^ 8 : ℝ))
    (hc : (138261458236451 / 1116960975000000 : ℝ) < c)
    (hb : 0 < b) (hbcap : b ≤ 1 - 2 * A) (hu : u ∈ Ico 0 (1 - 2 * A))
    (hz : z ∈ Icc 0 (min (1 - 3 * A + b)
      ((1 - u - 2 * ell * A - 3 * (2 * c - ell * h)) / ell)))
    (hzu : z ≤ u) (hq : 0 ≤ q)
    (hholes : q + z ^ 2 ≤ h - A ^ 2 - b ^ 2 - 2 * b * (1 - A - b - u))
    (hprice : 0 < b * ell - (2 * c - ell * h))
    (hF :
      let gamma := 2 * c - ell * h
      let eta := 1 - A - b - u
      let C := 1 - 2 * A - b
      let Rcap := min (1 - 3 * A + b) ((1 - u - 2 * ell * A - 3 * gamma) / ell)
      let k := A - z
      let alpha := min C (Real.sqrt q)
      0 < (b * ell - gamma) * (eta / k + q / (k * (k - alpha))) +
        (ell - 1 / 2) * z + Rcap / 2 - ell * (A - b) - 2 * gamma / 5) : False := by
  have hA' : a < A := hA.1
  have hell' : ell ∈ Icc ellLower ellUpper := hell
  have hellpos : 0 < ell := lt_of_lt_of_le (by norm_num) hell.1
  have hgamma : gammaZero ell < 2 * c - ell * h := by
    have hprod := mul_pos hellpos (sub_pos.mpr hh)
    dsimp [gammaZero, gConst, hUpper]
    nlinarith only [hc, hprod]
  obtain ⟨hbmem, hzmem, heta, hetau, hQ⟩ :=
    relaxed_domain hA' hell' hh.le hgamma hb hbcap hz hzu hq hholes hprice
  have hrelax := price_le_reduced hA' hell' hh.le hgamma hb hbcap hu hz hzu hq hholes hprice
  have hnegative := reduced_negative hbmem hzmem heta hetau (hq.trans hQ)
  have hEpos : 0 < ellUpper := by norm_num [ellUpper]
  have hbound : priceState A b u ell (2 * c - ell * h) z q < 0 :=
    hrelax.trans_lt (mul_neg_of_pos_of_neg hEpos hnegative)
  change 0 < priceState A b u ell (2 * c - ell * h) z q at hF
  exact (lt_irrefl _ (hF.trans hbound))
end Erdos1017.UniversalCornerScalar
end
end
-- SelectedCornerUniversalPrice
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
private theorem corner_error_le_coarse {A ell gamma u kappa g : ℝ}
    (hA : 0 < A)
    (hRP : 0 < ell + gamma - (1 + ell) * A)
    (hRR : 0 < (2 * ell - 1) * A + 3 * gamma)
    (hu : 0 < u) (hkappa : 0 ≤ kappa) (hg : 0 ≤ g)
    (hmargin : u + kappa ≤ 1 - 2 * A)
    (hgood : (ell + (3 * gamma / A - (1 - ell))) * g ≤
      2 * ell * u - (ell + gamma - (1 + ell) * A)) :
    let theta := 3 * gamma / A - (1 - ell)
    let RP := ell + gamma - (1 + ell) * A
    let RR := (2 * ell - 1) * A + 3 * gamma
    let D := 2 * ell * (1 - 2 * A) - RP
    kappa * max (ell - theta) 0 * g / u ≤
      max (A - 3 * gamma) 0 * D ^ 2 / (4 * RP * RR) := by
  let theta := 3 * gamma / A - (1 - ell)
  let RP := ell + gamma - (1 + ell) * A
  let RR := (2 * ell - 1) * A + 3 * gamma
  let T := A - 3 * gamma
  let r0 := 1 - 2 * A
  have hucap : u ≤ r0 := by dsimp only [r0]; linarith only [hmargin, hkappa]
  by_cases htau : 0 < ell - theta
  · have hTidentity : A * (ell - theta) = T := by
      dsimp only [theta, T]
      field_simp [hA.ne']
      ring
    have hT : 0 < T := hTidentity ▸ mul_pos hA htau
    have hRidentity : A * (ell + theta) = RR := by
      dsimp only [theta, RR]
      field_simp [hA.ne']
      ring
    have hgoodscaled := mul_le_mul_of_nonneg_left hgood hA.le
    have hRscaled := congrArg (fun x : ℝ => x * g) hRidentity
    have hgood' : RR * g ≤ A * (2 * ell * u - RP) := by
      dsimp only [theta, RP] at *
      nlinarith only [hgoodscaled, hRscaled]
    have hw : 0 ≤ 2 * ell * u - RP := by
      have hnonnegative : 0 ≤ A * (2 * ell * u - RP) :=
        (mul_nonneg hRR.le hg).trans hgood'
      exact (mul_nonneg_iff_of_pos_left hA).mp hnonnegative
    have hscaled := mul_le_mul_of_nonneg_left hgood' (mul_nonneg hkappa htau.le)
    have hTscaled := congrArg (fun x : ℝ => kappa * x * (2 * ell * u - RP)) hTidentity
    have hkpaid := mul_nonneg
      (show 0 ≤ r0 - u - kappa by dsimp only [r0]; linarith only [hmargin])
      (mul_nonneg hT.le hw)
    have hrow : kappa * (ell - theta) * g * RR ≤
        T * (r0 - u) * (2 * ell * u - RP) := by
      nlinarith only [hscaled, hTscaled, hkpaid]
    have hratio : kappa * (ell - theta) * g / u ≤
        (T / RR) * ((r0 - u) * (2 * ell - RP / u)) := by
      have heq : (T / RR) * ((r0 - u) * (2 * ell - RP / u)) =
          T * (r0 - u) * (2 * ell * u - RP) / (RR * u) := by
        field_simp [hRR.ne', hu.ne']
      rw [heq]
      apply (div_le_div_iff₀ hu (mul_pos hRR hu)).mpr
      have h := mul_le_mul_of_nonneg_right hrow hu.le
      nlinarith only [h]
    have hbound := mul_le_mul_of_nonneg_left
      (Erdos1017.UpperE2UniversalScalar.common_error_resource_bound (ell := ell) hu hRP hucap)
      (div_nonneg hT.le hRR.le)
    have heq : (T / RR) * ((2 * ell * r0 - RP) ^ 2 / (4 * RP)) =
        T * (2 * ell * r0 - RP) ^ 2 / (4 * RP * RR) := by
      field_simp [hRR.ne', hRP.ne']
    change kappa * max (ell - theta) 0 * g / u ≤
      max T 0 * (2 * ell * r0 - RP) ^ 2 / (4 * RP * RR)
    rw [max_eq_left htau.le, max_eq_left hT.le]
    change (T / RR) * ((r0 - u) * (2 * ell - RP / u)) ≤
      (T / RR) * ((2 * ell * r0 - RP) ^ 2 / (4 * RP)) at hbound
    rw [heq] at hbound
    exact hratio.trans hbound
  · change kappa * max (ell - theta) 0 * g / u ≤ _
    rw [max_eq_right (le_of_not_gt htau), mul_zero, zero_mul, zero_div]
    positivity
private theorem UniversalPhysicalPrimal.corner_hole_licenses
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ} (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m))
    (hsource : 0 < μ (S.reverseCompulsorySource {p})) :
    0 < μ.real (S.universalPartnerHoleRegion r p) ∧
      S.originalAtomMass p ≤ 1 - 2 * S.originalAtomMass r ∧
      3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m) < 1 := by
  have hsubset := S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell.2
  have hHpos : 0 < μ (S.universalPartnerHoleRegion r p) :=
    lt_of_lt_of_le hsource (measure_mono_ae hsubset)
  obtain ⟨x, _, hlow, hupp, hthreshold, hstrict⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hHpos.ne'
      ((S.ae_universalPartnerHole_degree_ge_twice_mass r p hpair hW hd hgap hell.2 hN).and
        ((S.ae_universalPartnerHole_degree_le_one_sub_partner_mass r p hW hd hgap).and
          ((P.ae_universal_upperE2_hole_star_threshold S r p hpair hW hd hgap
            hN hA hAhalf hell hmargin).and
            (S.ae_rootChargeRow_lt_one_on_universalPartnerHole r p hpair hW hd hgap hell.2))))
  refine ⟨ENNReal.toReal_pos hHpos.ne' (measure_ne_top μ _), ?_, hthreshold.trans_lt hstrict⟩
  change 2 * S.originalAtomMass r ≤ ∫ z, adjacencyKernel W x z ∂μ at hlow
  linarith only [hlow, hupp]
private theorem corner_gamma_ratio_floor {ell h c gamma : ℝ}
    (hell : ell ∈ Icc (363 / 589 : ℝ) (9 / 11))
    (hh : h < 23243417 / 10 ^ 8)
    (hc : (138261458236451 : ℝ) / 1116960975000000 < c)
    (hgamma : gamma = 2 * c - ell * h) :
    (2820692027533121 : ℝ) / 40210595100000000 < gamma / ell := by
  have hell0 : 0 < ell := by linarith only [hell.1]
  apply (lt_div_iff₀ hell0).mpr
  rw [hgamma]
  have hscale := mul_le_mul_of_nonneg_left hell.2
    (show 0 ≤ (22 / 9 : ℝ) * (138261458236451 / 1116960975000000) by norm_num)
  have hheight := mul_lt_mul_of_pos_left hh hell0
  nlinarith only [hc, hheight, hscale]
private theorem corner_partner_row_pos {A ell gamma : ℝ}
    (hA : A < 3 / 7) (hell : 1 / 2 < ell)
    (hmargin : 2 * A * (1 - ell) < 3 * gamma) :
    0 < ell + gamma - (1 + ell) * A := by
  have hfactor : 0 < 1 - 5 * A / 3 := by linarith only [hA]
  have hpaid := mul_pos (sub_pos.mpr hell) hfactor
  nlinarith only [hmargin, hpaid, hA]
private theorem corner_bad_row_gap {A ell gamma : ℝ}
    (hA : A ∈ Ioo (1 / 3 : ℝ) (369 / 1000))
    (hell : ell ∈ Icc (363 / 589 : ℝ) (9 / 11))
    (hmargin : 2 * A * (1 - ell) < 3 * gamma) :
    0 < ell + gamma - (1 + ell) * A -
      max (ell - (3 * gamma / A - (1 - ell))) 0 * (1 - 2 * A) := by
  have hA0 : 0 < A := lt_trans (by norm_num) hA.1
  have hAhi : A < 3 / 7 := by linarith only [hA.2]
  have hell0 : 1 / 2 < ell := by linarith only [hell.1]
  have hdelta : 0 < 1 - ell := by linarith only [hell.2]
  have hRP := corner_partner_row_pos hAhi hell0 hmargin
  by_cases hside : ell - (3 * gamma / A - (1 - ell)) ≤ 0
  · simpa only [max_eq_right hside, zero_mul, sub_zero] using hRP
  · rw [max_eq_left (le_of_not_ge hside)]
    have hfactor : 0 < 3 - 5 * A := by linarith only [hA.2]
    have hscaled := mul_lt_mul_of_pos_right hmargin hfactor
    have hpaid := mul_pos (mul_pos hA0 hdelta)
      (show 0 < 3 - 7 * A by linarith only [hAhi])
    have hpositive : 0 < gamma * (3 - 5 * A) - A * (1 - ell) * (1 - A) := by
      nlinarith only [hscaled, hpaid]
    have heq : A * (ell + gamma - (1 + ell) * A -
        (ell - (3 * gamma / A - (1 - ell))) * (1 - 2 * A)) =
        gamma * (3 - 5 * A) - A * (1 - ell) * (1 - A) := by
      field_simp
      ring
    exact (mul_pos_iff_of_pos_left hA0).mp (heq.symm ▸ hpositive)
private theorem corner_bad_region_pos (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : S.originalAtomMass r ∈ Ioo (1 / 3 : ℝ) (369 / 1000))
    (hell : -m ∈ Icc (363 / 589 : ℝ) (9 / 11))
    (hmargin : 2 * S.originalAtomMass r * (1 + m) < 3 * (2 * (c - m * d) + m))
    (hu : μ.real (S.universalPartnerCommonRegion r p) < 1 - 2 * S.originalAtomMass r) :
    0 < μ (S.universalUpperE2BadRegion r p d c) := by
  by_contra hn
  have hnull : μ (S.universalUpperE2BadRegion r p d c) = 0 :=
    le_antisymm (le_of_not_gt hn) zero_le
  let A := S.originalAtomMass r
  let ell := -m
  let gamma := 2 * (c - m * d) + m
  let theta := 3 * gamma / A - (1 + m)
  let RP := 2 * (c - m * d) - (1 - m) * A
  let U := S.universalPartnerCommonRegion r p
  let Good := S.universalGoodCommonRegion r p d c
  have hGood : μ.real Good = μ.real U := by
    apply measureReal_congr
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
    exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  have hresource := (S.universal_partner_common_good_resources r p hpair hW hd hgap hN).2
  change (ell + theta) * μ.real Good ≤ 2 * ell * μ.real U - RP at hresource
  rw [hGood] at hresource
  have hrow : RP ≤ (ell - theta) * μ.real U := by linarith only [hresource]
  have hmax := mul_le_mul_of_nonneg_right (le_max_left (ell - theta) 0)
    (measureReal_nonneg (μ := μ) (s := U))
  have hcap := mul_le_mul_of_nonneg_left hu.le (le_max_right (ell - theta) 0)
  have hbound := (hrow.trans hmax).trans hcap
  have hmargin' : 2 * A * (1 - ell) < 3 * gamma := by
    simpa only [A, ell, gamma, sub_neg_eq_add] using hmargin
  have hstrict := corner_bad_row_gap (A := A) (ell := ell) (gamma := gamma) hA hell hmargin'
  have htheta : 3 * gamma / A - (1 - ell) = theta := by dsimp only [ell, theta]; ring
  rw [htheta] at hstrict
  have heq : ell + gamma - (1 + ell) * A = RP := by dsimp only [ell, gamma, RP]; ring
  rw [heq] at hstrict
  linarith only [hstrict, hbound]
private theorem UniversalPhysicalPrimal.corner_negative_region_pos
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ} (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : S.originalAtomMass r ∈ Ioo (1 / 3 : ℝ) (369 / 1000))
    (hell : -m ∈ Icc (363 / 589 : ℝ) (9 / 11))
    (hh : 1 - 2 * d < 23243417 / 10 ^ 8)
    (hc : (138261458236451 : ℝ) / 1116960975000000 < c)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) < 3 * (2 * (c - m * d) + m))
    (hu : μ.real (S.universalPartnerCommonRegion r p) < 1 - 2 * S.originalAtomMass r) :
    0 < μ (S.universalNegativeRegion r p) := by
  have hbad := corner_bad_region_pos S r p hpair hW hd hgap hN hA hell hmargin hu
  have hAhi : S.originalAtomMass r < 3 / 8 := by linarith only [hA.2]
  have hmul := mul_lt_mul_of_pos_left hh (show 0 < -m by linarith only [hell.1])
  have hfloor : 2 * (138261458236451 / 1116960975000000 : ℝ) -
      (-m) * (23243417 / 10 ^ 8) < 2 * (c - m * d) + m := by
    nlinarith only [hc, hmul]
  exact P.corner_negative_region_pos_of_bad_pos S r p hpair hW hd hgap hN hA.1 hAhi
    hell hfloor hmargin hbad
private theorem corner_body_cap_price_guard {A b gamma ell : ℝ}
    (hell : 0 < ell) (hA : (369 / 1000 : ℝ) ≤ A)
    (hb : b ≤ 1 - 2 * A)
    (hgamma : (2820692027533121 : ℝ) / 40210595100000000 < gamma / ell) :
    b * ell - gamma ≤ ell * (6 * A - 2) := by
  have hscaled := (lt_div_iff₀ hell).mp hgamma
  have hmargin : 3 - 8 * A < (2820692027533121 : ℝ) / 40210595100000000 := by
    linarith only [hA]
  have hm := mul_lt_mul_of_pos_right hmargin hell
  have hb' := mul_le_mul_of_nonneg_right hb hell.le
  nlinarith only [hscaled, hm, hb']
private theorem mass_lt_corner_cutoff_of_trace {A x h : ℝ}
    (hx : (2820692027533121 : ℝ) / 40210595100000000 < x)
    (hh : h < 23243417 / 10 ^ 8)
    (htrace : (A + x) ^ 2 ≤ 2 * (h - A ^ 2)) : A < 369 / 1000 := by
  by_contra hn
  have hA : (369 / 1000 : ℝ) ≤ A := le_of_not_gt hn
  have hA2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 369 / 1000) hA 2
  have hsum : (369 / 1000 : ℝ) + 2820692027533121 / 40210595100000000 ≤ A + x := add_le_add hA hx.le
  have hsum2 := pow_le_pow_left₀ (by norm_num :
    (0 : ℝ) ≤ 369 / 1000 + 2820692027533121 / 40210595100000000) hsum 2
  norm_num at hA2 hsum2
  nlinarith only [htrace, hA2, hsum2, hh]
private theorem UniversalPhysicalPrimal.corner_mass_lt_cutoff
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ} (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Icc (363 / 589 : ℝ) (9 / 11))
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m))
    (hpositive : 0 < PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) {x | S.ρ x = r.val})
    (hh : 1 - 2 * d < 23243417 / 10 ^ 8)
    (hc : (138261458236451 : ℝ) / 1116960975000000 < c)
    (hb : S.originalAtomMass p ≤ 1 - 2 * S.originalAtomMass r) :
    S.originalAtomMass r < 369 / 1000 := by
  have hratio := corner_gamma_ratio_floor hell hh hc
    (show 2 * (c - m * d) + m = 2 * c - (-m) * (1 - 2 * d) by ring)
  have hell' : -m ∈ Ioo (1 / 2 : ℝ) 1 := by
    constructor <;> linarith only [hell.1, hell.2]
  by_contra hn
  have hprice := corner_body_cap_price_guard
    (show 0 < -m by linarith only [hell.1]) (le_of_not_gt hn) hb hratio
  have hcap := P.ae_universal_positive_body_le_multiplier S r p hpair hW hd hgap
    hN hA hAhalf hell' hmargin hprice
  have htrace := S.universal_positive_body_trace_of_cap r hW hd hgap hN hpositive
    hcap
  exact (not_lt_of_ge (le_of_not_gt hn)) (mass_lt_corner_cutoff_of_trace hratio hh htrace)
private theorem corner_error_cap_le_coarse
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : S.originalAtomMass r ∈ Ioo (1 / 3 : ℝ) (369 / 1000))
    (hell : -m ∈ Icc (363 / 589 : ℝ) (9 / 11))
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m))
    (hstrict : μ.real (S.universalPartnerCommonRegion r p) +
      μ.real (S.universalExtraHoleRegion r p) < 1 - 2 * S.originalAtomMass r)
    (hBpos : 0 < μ (S.universalNegativeRegion r p)) :
    let A := S.originalAtomMass r
    let ell := -m
    let gamma := 2 * c - ell * (1 - 2 * d)
    let theta := 3 * gamma / A - (1 - ell)
    let RP := ell + gamma - (1 + ell) * A
    let RR := (2 * ell - 1) * A + 3 * gamma
    let D := 2 * ell * (1 - 2 * A) - RP
    μ.real (S.universalExtraHoleRegion r p) * max (ell - theta) 0 *
        μ.real (S.universalGoodCommonRegion r p d c) /
          μ.real (S.universalPartnerCommonRegion r p) ≤
      max (A - 3 * gamma) 0 * D ^ 2 / (4 * RP * RR) := by
  let A := S.originalAtomMass r
  let ell := -m
  let gamma := 2 * c - ell * (1 - 2 * d)
  have hApos : 0 < A := lt_trans (by norm_num) hA.1
  have hellhalf : 1 / 2 < ell := by linarith only [hell.1]
  have hdelta : 0 < 1 - ell := by linarith only [hell.2]
  have hgamma : 2 * (c - m * d) + m = gamma := by dsimp only [gamma, ell]; ring
  have hmargin' : 2 * A * (1 - ell) < 3 * gamma := by
    simpa only [A, ell, sub_neg_eq_add, ← hgamma] using hmargin
  have hgammapos : 0 < gamma := by
    have hpositive := mul_pos hApos hdelta
    nlinarith only [hpositive, hmargin']
  have hRP : 0 < ell + gamma - (1 + ell) * A :=
    corner_partner_row_pos (by linarith only [hA.2]) hellhalf hmargin'
  have hRR : 0 < (2 * ell - 1) * A + 3 * gamma := by
    have hpositive := mul_pos (show 0 < 2 * ell - 1 by linarith only [hellhalf]) hApos
    nlinarith only [hpositive, hgammapos]
  have hUmeasure : 0 < μ (S.universalPartnerCommonRegion r p) :=
    lt_of_lt_of_le hBpos (measure_mono (fun _ hx => hx.1))
  have hu : 0 < μ.real (S.universalPartnerCommonRegion r p) :=
    ENNReal.toReal_pos hUmeasure.ne' (measure_ne_top _ _)
  have hRPidentity : 2 * (c - m * d) - (1 - m) * S.originalAtomMass r =
      ell + gamma - (1 + ell) * A := by dsimp only [ell, gamma, A]; ring
  have htheta : 3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m) =
      3 * gamma / A - (1 - ell) := by rw [hgamma]; dsimp only [A, ell]; ring
  have hgood := (S.universal_partner_common_good_resources r p hpair hW hd hgap hN).2
  rw [hRPidentity, htheta] at hgood
  exact corner_error_le_coarse hApos hRP hRR hu measureReal_nonneg measureReal_nonneg
    hstrict.le hgood
private theorem corner_pole_guards {A b z q : ℝ}
    (hA : 1 / 3 < A) (hbcap : b ≤ 1 - 2 * A) (hz : z ≤ 1 - 3 * A + b) :
    0 < A - z ∧ min (1 - 2 * A - b) (Real.sqrt q) < A - z := by
  have halpha := min_le_left (1 - 2 * A - b) (Real.sqrt q)
  constructor <;> linarith only [hA, hbcap, hz, halpha]
private theorem corner_deficit_coefficient_bound {theta k DH : ℝ}
    (hk : 0 < k) (hDH : 0 ≤ DH) (hDHk : DH < theta * k) :
    (if theta < 1 / 2 then DH * (1 - 2 * theta) / (k * (1 - theta) - DH) else 0) ∈
      Icc (0 : ℝ) (1 / 2) := by
  by_cases hhalf : theta < 1 / 2
  · rw [ite_eq_left hhalf]
    have hden : 0 < k * (1 - theta) - DH := by
      have hpaid := mul_pos hk (show 0 < 1 - 2 * theta by linarith only [hhalf])
      nlinarith only [hDHk, hpaid]
    have hbound : DH * (1 - 2 * theta) / (k * (1 - theta) - DH) ≤ theta := by
      apply (div_le_iff₀ hden).mpr
      have hpaid := mul_nonneg (sub_nonneg.mpr hDHk.le)
        (show 0 ≤ 1 - theta by linarith only [hhalf])
      nlinarith only [hpaid]
    exact ⟨div_nonneg (mul_nonneg hDH (by linarith only [hhalf])) hden.le,
      hbound.trans hhalf.le⟩
  · rw [ite_eq_right hhalf]
    norm_num
private theorem corner_nonpositive_copy_bound
    {A b ell gamma Rcap N n TB Zd chi Ecap : ℝ}
    (hell : 0 < ell) (hN : 0 ≤ N) (hZd : 0 ≤ Zd) (hchi : chi ≤ ell)
    (hcap : Rcap ≤ 1 - 3 * A + b)
    (hinventory : TB + Zd ≤ Rcap * N)
    (hcopy : ell * ((A - b) * N - TB + gamma * n) ≤ chi * Zd + ell * Ecap * n) :
    (gamma - Ecap) * n ≤ (1 - 4 * A + 2 * b) * N := by
  have hchiZd := mul_le_mul_of_nonneg_right hchi hZd
  have htotal := hinventory.trans (mul_le_mul_of_nonneg_right hcap hN)
  have hscaled := mul_le_mul_of_nonneg_left htotal hell.le
  have hbound : ell * ((gamma - Ecap) * n) ≤
      ell * ((1 - 4 * A + 2 * b) * N) := by
    nlinarith only [hcopy, hchiZd, hscaled]
  exact (mul_le_mul_iff_right₀ hell).mp hbound
private theorem UniversalPhysicalPrimal.corner_scalar_licenses
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ} (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : S.originalAtomMass r ∈ Ioo (1 / 3 : ℝ) (369 / 1000))
    (hell : -m ∈ Icc (363 / 589 : ℝ) (9 / 11))
    (hh : 1 - 2 * d < 23243417 / 10 ^ 8)
    (hc : (138261458236451 : ℝ) / 1116960975000000 < c)
    (hbcap : S.originalAtomMass p ≤ 1 - 2 * S.originalAtomMass r)
    (hu : μ.real (S.universalPartnerCommonRegion r p) ∈
      Ico (0 : ℝ) (1 - 2 * S.originalAtomMass r))
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m))
    (hBpos : 0 < μ (S.universalNegativeRegion r p)) :
    let A := S.originalAtomMass r
    let b := S.originalAtomMass p
    let ell := -m
    let h := 1 - 2 * d
    let u := μ.real (S.universalPartnerCommonRegion r p)
    let gamma := 2 * c - ell * h
    let RP := ell + gamma - (1 + ell) * A
    let RR := (2 * ell - 1) * A + 3 * gamma
    let D := 2 * ell * (1 - 2 * A) - RP
    let Ecap := max (A - 3 * gamma) 0 * D ^ 2 / (4 * RP * RR)
    let theta := 3 * gamma / A - (1 - ell)
    let Rcap := min (1 - 3 * A + b) ((1 - u - 2 * ell * A - 3 * gamma) / ell)
    let z := S.universalSharedHoleRadius r p Rcap
    let q := S.universalHoleSquareMoment r p
    let DH := ∫ x in S.universalPartnerHoleRegion r p, S.universalRootDeficit r x ∂μ
    z ∈ Icc (0 : ℝ) Rcap ∧ z ≤ u ∧ 0 ≤ q ∧
      q + z ^ 2 ≤ h - A ^ 2 - b ^ 2 - 2 * b * (1 - A - b - u) ∧
      Ecap < 3 * gamma / 5 ∧ Ecap < 1 / 25 ∧
      1 / 200 < gamma - max (1 - 2 * theta) 0 * Rcap ∧ DH < theta * (A - z) := by
  let A := S.originalAtomMass r
  let b := S.originalAtomMass p
  let ell := -m
  let h := 1 - 2 * d
  let u := μ.real (S.universalPartnerCommonRegion r p)
  let gamma := 2 * c - ell * h
  let Rcap := min (1 - 3 * A + b) ((1 - u - 2 * ell * A - 3 * gamma) / ell)
  let z := S.universalSharedHoleRadius r p Rcap
  let q := S.universalHoleSquareMoment r p
  let DH := ∫ x in S.universalPartnerHoleRegion r p, S.universalRootDeficit r x ∂μ
  have hAhalf : A ≤ 1 / 2 := by linarith only [hA.2]
  have hell' : -m ∈ Ioo (1 / 2 : ℝ) 1 := by
    constructor <;> linarith only [hell.1, hell.2]
  have hgamma : 2 * (c - m * d) + m = gamma := by dsimp only [gamma, ell, h]; ring
  have hcap : ∀ᵐ x ∂μ.restrict (S.universalNegativeRegion r p),
      S.universalOwnMass x + S.universalGoodMissingMass r p d c x ≤ Rcap := by
    have hbound := P.ae_negative_shared_hole_cap S r p hpair hW hd hgap hN hA.1 hAhalf
      hell' hmargin hu.2
    rw [hgamma] at hbound
    convert hbound using 1
    simp only [Rcap, A, b, u, ell]
    ring_nf
  have hR : 0 ≤ Rcap := S.universalSharedHoleCapacity_nonneg r p d c Rcap hBpos hcap
  have hz : z ∈ Icc (0 : ℝ) Rcap :=
    ⟨S.universalSharedHoleRadius_nonneg r p Rcap hR,
      S.universalSharedHoleRadius_le_capacity r p Rcap⟩
  have hzu : z ≤ u := P.universalSharedHoleRadius_le_common_mass S r p hpair hW hd hgap
    hN hA.1 hAhalf hell' hmargin Rcap
  have hq : 0 ≤ q := S.universalHoleSquareMoment_nonneg r p
  have hmass := S.universalPartner_regions_mass r p hpair.1
  have hholes := P.hole_add_shared_radius_sq_le_original_missing S r p hpair hW hd hgap
    hN hA.1 hAhalf hell' hmargin Rcap hR
  have hholes' : q + z ^ 2 ≤ h - A ^ 2 - b ^ 2 - 2 * b * (1 - A - b - u) := by
    change q + z ^ 2 ≤ h - A ^ 2 - b ^ 2 -
      2 * b * μ.real (S.universalPartnerHoleRegion r p) at hholes
    have hH : μ.real (S.universalPartnerHoleRegion r p) = 1 - A - b - u := by
      dsimp only [A, b, u]
      linarith only [hmass]
    rw [hH] at hholes
    exact hholes
  have hrow : ell + gamma - (1 + ell) * A ≤ 2 * ell * u := by
    have hrow := (S.universal_partner_common_good_resources r p hpair hW hd hgap hN).1
    dsimp only [ell, gamma, h, A, u]
    nlinarith only [hrow]
  have hDH : DH ∈ Icc (0 : ℝ) ((1 - ell) * (1 - u) - 2 * gamma) := by
    refine ⟨integral_nonneg (fun x => (S.universalRootDeficit_mem_Icc r x).1), ?_⟩
    have hbound := S.universalPartnerHole_deficit_cap r p hpair hW hd hgap hN
    dsimp only [DH, ell, gamma, h, u]
    nlinarith only [hbound]
  have hlicenses := UniversalCornerScalar.price_licenses hA hell hh hc hbcap hu hrow hDH
    hz hq hholes'
  exact ⟨hz, hzu, hq, hholes', hlicenses⟩
namespace ReverseRecovery
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {S : SelectedHighLowStructure W m}
private theorem corner_price_entry (R : S.ReverseRecovery) (r p : S.I)
    (hplateau : R.plateau = {p}) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r p) (hpeak : S.IsCommonForwardPeak d c r)
    (huniv : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = r.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = r.val then 0 else 1) :
    ∃ _P : S.UniversalPhysicalPrimal r c,
      (-m) ∈ Icc (363 / 589 : ℝ) (9 / 11) ∧
      (138261458236451 : ℝ) / 1116960975000000 < c ∧
      1 - 2 * d < 23243417 / 10 ^ 8 ∧
      S.originalAtomMass r ∈ Ioo (1 / 3 : ℝ) (369 / 1000) ∧
      0 < S.originalAtomMass p ∧ S.originalAtomMass p ≤ 1 - 2 * S.originalAtomMass r ∧
      μ.real (S.universalPartnerCommonRegion r p) ∈
        Ico (0 : ℝ) (1 - 2 * S.originalAtomMass r) ∧
      3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m) ∈ Ioo (0 : ℝ) 1 ∧
      2 * S.originalAtomMass r * (1 + m) < 3 * (2 * (c - m * d) + m) ∧
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) ∧
      0 < μ.real (S.universalPartnerHoleRegion r p) ∧
      μ.real (S.universalPartnerCommonRegion r p) +
        μ.real (S.universalPartnerHoleRegion r p \ S.reverseCompulsorySource {p}) <
          1 - 2 * S.originalAtomMass r ∧
      0 < PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
        {x | S.ρ x = r.val} ∧
      0 < μ (S.universalNegativeRegion r p) ∧ 0 < S.universalNegativeChargeMass r p ∧
      S.universalNegativeChargeMass r p < (-m) * μ.real (S.universalNegativeRegion r p) := by
  obtain ⟨hell, hc, hh, hA, hAlt, _, hmargin, hpositive, hN, _, _, _, hsource, _, hstrict⟩ :=
    R.corner_universal_entry r p hplateau hW hd hgap he heq hglobal hpair hpeak huniv
  obtain ⟨P⟩ := S.exists_universal_physical_primal r hW hd hgap hN
  have hAhalf : S.originalAtomMass r ≤ 1 / 2 := by linarith only [hAlt]
  have hell' : -m ∈ Ioo (1 / 2 : ℝ) 1 := by
    constructor <;> linarith only [hell.1, hell.2]
  obtain ⟨hH, hbcap, htheta⟩ :=
    P.corner_hole_licenses S r p hpair hW hd hgap hN hA hAhalf hell' hmargin hsource
  have hcut := P.corner_mass_lt_cutoff S r p hpair hW hd hgap hN hA hAhalf hell hmargin
    hpositive hh hc hbcap
  have hb : 0 < S.originalAtomMass p :=
    ENNReal.toReal_pos (S.hfibers p.val p.property).2.1.ne' (measure_ne_top _ _)
  have hu : μ.real (S.universalPartnerCommonRegion r p) < 1 - 2 * S.originalAtomMass r := by
    have hk : 0 ≤ μ.real (S.universalPartnerHoleRegion r p \ S.reverseCompulsorySource {p}) :=
      measureReal_nonneg
    linarith only [hstrict, hk]
  have htheta0 : 0 < 3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m) := by
    have hA0 : 0 < S.originalAtomMass r := lt_trans (by norm_num) hA
    have hdelta : 0 < 1 + m := by linarith only [hell.2]
    have hp := mul_pos hA0 hdelta
    have hscaled : (1 + m) * S.originalAtomMass r < 3 * (2 * (c - m * d) + m) := by
      nlinarith only [hmargin, hp]
    have hd := (lt_div_iff₀ hA0).mpr hscaled
    linarith only [hd]
  have hnegative := P.corner_negative_region_pos S r p hpair hW hd hgap hN ⟨hA, hcut⟩
    hell hh hc hmargin hu
  have hNpos := S.universalNegativeChargeMass_pos r p hW hd hgap hN hnegative
  have hNn := S.universalNegativeChargeMass_lt_multiplier_mass r p hW hd hgap hN hnegative
  exact ⟨P, hell, hc, hh, ⟨hA, hcut⟩, hb, hbcap, ⟨measureReal_nonneg, hu⟩,
    ⟨htheta0, htheta⟩, hmargin, hN, hH, hstrict, hpositive, hnegative, hNpos, hNn⟩
theorem no_corner_one_center_universal (R : S.ReverseRecovery) (r p : S.I)
    (hplateau : R.plateau = {p}) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r p) (hpeak : S.IsCommonForwardPeak d c r)
    (huniv : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = r.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = r.val then 0 else 1) : False := by
  obtain ⟨P, hellbox, hc, hh, hA, hb, hbcap, hu, hthetaBox, hmargin, hN, _, hstrict,
    _, hBpos, hNpos, hNn⟩ :=
    R.corner_price_entry r p hplateau hW hd hgap he heq hglobal hpair hpeak huniv
  let A := S.originalAtomMass r
  let b := S.originalAtomMass p
  let ell := -m
  let h := 1 - 2 * d
  let gamma := 2 * (c - m * d) + m
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  let B := S.universalNegativeRegion r p
  let Rcap := min (1 - 3 * A + b) ((1 - μ.real U - 2 * ell * A - 3 * gamma) / ell)
  let z := S.universalSharedHoleRadius r p Rcap
  let q := S.universalHoleSquareMoment r p
  let alpha := min (1 - 2 * A - b) (Real.sqrt q)
  let theta := 3 * gamma / A - (1 + m)
  let DH := ∫ x in H, S.universalRootDeficit r x ∂μ
  let chi := if theta < 1 / 2 then
    DH * (1 - 2 * theta) / ((A - z) * (1 - theta) - DH) else 0
  let Irec := μ.real H / (A - z) + q / ((A - z) * (A - z - alpha))
  let RP := ell + gamma - (1 + ell) * A
  let RR := (2 * ell - 1) * A + 3 * gamma
  let D := 2 * ell * (1 - 2 * A) - RP
  let Ecap := max (A - 3 * gamma) 0 * D ^ 2 / (4 * RP * RR)
  have hgamma : gamma = 2 * c - ell * h := by dsimp only [gamma, ell, h]; ring
  have htheta : theta = 3 * gamma / A - (1 - ell) := by
    dsimp only [theta, ell]
    ring
  have hell : -m ∈ Ioo (1 / 2 : ℝ) 1 := by
    constructor <;> linarith only [hellbox.1, hellbox.2]
  have hAhalf : A ≤ 1 / 2 := by linarith only [hA.2]
  have hlic := P.corner_scalar_licenses S r p hpair hW hd hgap hN hA hellbox hh hc
    hbcap hu hmargin hBpos
  dsimp only at hlic
  rw [← hgamma, ← htheta] at hlic
  change z ∈ Icc (0 : ℝ) Rcap ∧ z ≤ μ.real U ∧ 0 ≤ q ∧
    q + z ^ 2 ≤ h - A ^ 2 - b ^ 2 - 2 * b * (1 - A - b - μ.real U) ∧
    Ecap < 3 * gamma / 5 ∧ Ecap < 1 / 25 ∧
    1 / 200 < gamma - max (1 - 2 * theta) 0 * Rcap ∧ DH < theta * (A - z) at hlic
  obtain ⟨hz, hzu, hq, hholes, hEthree, hEsmall, hzero, hDH⟩ := hlic
  have hRdef : Rcap = min (1 - 3 * A + b)
      ((1 - μ.real U + 2 * m * A - 3 * gamma) / (-m)) := by
    dsimp only [Rcap, ell]
    congr 1
    ring
  have hcap := P.ae_negative_shared_hole_cap S r p hpair hW hd hgap hN hA.1 hAhalf
    hell hmargin hu.2
  change ∀ᵐ x ∂μ.restrict B,
    S.universalOwnMass x + S.universalGoodMissingMass r p d c x ≤
      min (1 - 3 * A + b) ((1 - μ.real U + 2 * m * A - 3 * gamma) / (-m)) at hcap
  rw [← hRdef] at hcap
  have hown := P.ae_negative_own_le_shared_radius S r p hpair hW hd hgap hN hA.1
    hAhalf hell hmargin Rcap hcap
  have hzbad := hz.2.trans (min_le_left (1 - 3 * A + b)
    ((1 - μ.real U - 2 * ell * A - 3 * gamma) / ell))
  obtain ⟨hk, halpha⟩ := corner_pole_guards hA.1 hbcap hzbad (q := q)
  have hchi : chi ∈ Icc (0 : ℝ) (1 / 2) :=
    corner_deficit_coefficient_bound hk
      (integral_nonneg (fun x => (S.universalRootDeficit_mem_Icc r x).1)) hDH
  have hgammapos : 0 < gamma := by
    have hpositive := mul_pos (show 0 < A by linarith only [hA.1])
      (show 0 < 1 + m by linarith only [hell.2])
    change 2 * A * (1 + m) < 3 * gamma at hmargin
    nlinarith only [hmargin, hpositive]
  have hzero' : max (1 - 2 * theta) 0 * Rcap < gamma := by linarith only [hzero]
  have hendpoint := P.ae_universal_price_endpoint S r p hpair hW hd hgap hN hA.1 hbcap
    hAhalf hell hmargin Rcap hRdef hu.2 hDH hzero'
  have hBreal : 0 < μ.real B := ENNReal.toReal_pos hBpos.ne' (measure_ne_top μ B)
  have hUpos : 0 < μ.real U :=
    lt_of_lt_of_le hBreal (measureReal_mono (fun _ hx => hx.1))
  have ha := S.ae_hole_missing_mass_le_min_capacity_sqrt r p hpair hW hd hgap hell.2 hN
  have halphaAE : ∀ᵐ x ∂μ.restrict B, alpha < A - S.universalOwnMass x := by
    filter_upwards [hown] with x hx
    linarith only [halpha, hx]
  have hrow := P.ae_universal_negative_price_row S r p hpair R hW hd hgap hN hA.1
    hAhalf hell hmargin hplateau hUpos hu.2 theta alpha hthetaBox.1.le rfl ha halphaAE
  have hpartner := P.ae_partner_copy_lower_row S r p hpair hW hd hgap hN hA.1 hAhalf
    hell hmargin
  have hErr := P.integrable_universalExtraHoleCopyError S r p hpair R hW hd hgap hN
    hA.1 hAhalf hell hmargin hplateau hUpos
  have hErrBound := P.ae_universalExtraHoleCopyError_le S r p hpair R hW hd hgap hN
    hA.1 hAhalf hell hmargin hplateau hUpos
  have hcoarse := corner_error_cap_le_coarse S r p hpair hW hd hgap hN hA hellbox
    hmargin hstrict hBpos
  dsimp only at hcoarse
  rw [← hgamma, ← htheta] at hcoarse
  change μ.real (S.universalExtraHoleRegion r p) * max (ell - theta) 0 *
    μ.real (S.universalGoodCommonRegion r p d c) / μ.real U ≤ Ecap at hcoarse
  have hErrAE : ∀ᵐ x ∂μ.restrict B, S.universalExtraHoleCopyError r p d c x ≤ Ecap := by
    filter_upwards [hErrBound] with x hx
    have hphysical : S.universalExtraHoleCopyError r p d c x ≤
        μ.real (S.universalExtraHoleRegion r p) * max (ell - theta) 0 *
          μ.real (S.universalGoodCommonRegion r p d c) / μ.real U := by
      convert hx.2 using 1
      dsimp only [ell, theta, gamma, A, U]
      ring
    exact hphysical.trans hcoarse
  have hpoint : ∀ᵐ x ∂μ.restrict B,
      (A - b) * (-S.rootChargeRow r x) -
        S.universalOwnMass x * (-S.rootChargeRow r x) + gamma ≤
          (max (b * ell - gamma) 0 * Irec * (-S.rootChargeRow r x) +
            chi * ((-S.rootChargeRow r x) * S.universalGoodMissingMass r p d c x)) /
              ell + S.universalExtraHoleCopyError r p d c x := by
    filter_upwards [hpartner, hrow, hendpoint] with x hp hrw he
    have hfirst : (A - b) * (-S.rootChargeRow r x) -
        S.universalOwnMass x * (-S.rootChargeRow r x) + gamma ≤
          S.universalHoleChargeRow r p x := by
      change (A - b - S.universalOwnMass x) * (-S.rootChargeRow r x) + gamma ≤
        S.universalHoleChargeRow r p x at hp
      nlinarith only [hp]
    have hsecond := hfirst.trans hrw
    have hthird := add_le_add_left he (S.universalExtraHoleCopyError r p d c x)
    convert hsecond.trans hthird using 1
    ring
  have hjInt : IntegrableOn (fun x => -S.rootChargeRow r x *
      S.universalGoodMissingMass r p d c x) B μ := by
    convert (S.integrable_universalWeightedGoodMissing r p d c).integrableOn using 1
    ext x
    ring
  have hswap : (∫ x in B, -S.rootChargeRow r x *
      S.universalGoodMissingMass r p d c x ∂μ) =
      S.universalWeightedGoodMissingMoment r p d c := by
    change (∫ x in B, -S.rootChargeRow r x *
      S.universalGoodMissingMass r p d c x ∂μ) =
      ∫ x in B, S.universalGoodMissingMass r p d c x * (-S.rootChargeRow r x) ∂μ
    congr 1
    funext x
    ring
  have hcopy0 := UniversalSignedPrice.integrated_signed_copy B
    (fun x => -S.rootChargeRow r x) S.universalOwnMass
    (S.universalGoodMissingMass r p d c) (S.universalExtraHoleCopyError r p d c)
    A b gamma ell (max (b * ell - gamma) 0 * Irec) chi
    (by linarith only [hell.1]) ((S.integrable_universalNegativeCharge r).integrableOn)
    ((S.integrable_universalWeightedOwn r).integrableOn) hjInt hErr.1 hpoint
  rw [hswap] at hcopy0
  change ell * ((A - b) * S.universalNegativeChargeMass r p -
    S.universalWeightedOwnMoment r p + gamma * μ.real B) ≤
      max (b * ell - gamma) 0 * Irec * S.universalNegativeChargeMass r p +
        chi * S.universalWeightedGoodMissingMoment r p d c +
          ell * (∫ x in B, S.universalExtraHoleCopyError r p d c x ∂μ) at hcopy0
  have hErrInt : (∫ x in B, S.universalExtraHoleCopyError r p d c x ∂μ) ≤
      Ecap * μ.real B := by
    have hmono := integral_mono_ae hErr.1
      (integrable_const (μ := μ.restrict B) Ecap) hErrAE
    rw [setIntegral_const, smul_eq_mul] at hmono
    simpa only [mul_comm] using hmono
  have hcopy : ell * ((A - b) * S.universalNegativeChargeMass r p -
    S.universalWeightedOwnMoment r p + gamma * μ.real B) ≤
      max (b * ell - gamma) 0 * Irec * S.universalNegativeChargeMass r p +
        chi * S.universalWeightedGoodMissingMoment r p d c + ell * Ecap * μ.real B := by
    have hscaled := mul_le_mul_of_nonneg_left hErrInt
      (show 0 ≤ ell by linarith only [hell.1])
    nlinarith only [hcopy0, hscaled]
  have hownBudget := P.weighted_own_le_shared_radius S r p hpair hW hd hgap hN hA.1
    hAhalf hell hmargin Rcap hcap
  have htotal := P.weighted_hole_inventory_le_actual S r p hpair hW hd hgap hN hA.1
    hAhalf hell hmargin hu.2
  rw [← hRdef] at htotal
  have hZd : 0 ≤ S.universalWeightedGoodMissingMoment r p d c := by
    apply integral_nonneg_of_ae
    filter_upwards [S.ae_universalNegativeCharge_mem_Ioo r p hW hd hgap hN] with x hx
    exact mul_nonneg (S.universalGoodMissingMass_nonneg r p d c x) hx.1.le
  by_cases hprice : 0 < b * ell - gamma
  · rw [max_eq_left hprice.le] at hcopy
    have hF := UniversalSignedPrice.positive_price_necessary A b gamma ell Ecap
      ((b * ell - gamma) * Irec) chi z Rcap (S.universalNegativeChargeMass r p)
      (μ.real B) (S.universalWeightedOwnMoment r p)
      (S.universalWeightedGoodMissingMoment r p d c)
      hell.1 hgammapos hEthree hNpos hNn hchi.2 hZd hownBudget htotal hcopy
    have hmass : μ.real H = 1 - A - b - μ.real U := by
      have hmass := S.universalPartner_regions_mass r p hpair.1
      dsimp only [H, A, b, U]
      linarith only [hmass]
    have hzScalar : z ∈ Icc (0 : ℝ) (min (1 - 3 * A + b)
        ((1 - μ.real U - 2 * ell * A - 3 * (2 * c - ell * h)) / ell)) := by
      rw [← hgamma]
      exact hz
    have hpriceScalar : 0 < b * ell - (2 * c - ell * h) := by
      rw [← hgamma]
      exact hprice
    apply UniversalCornerScalar.positive_price_false hA hellbox hh hc hb hbcap hu
      hzScalar hzu hq hholes hpriceScalar
    dsimp only
    rw [← hgamma]
    dsimp only [Irec, alpha] at hF
    rw [hmass] at hF
    exact hF
  · rw [max_eq_right (le_of_not_gt hprice), zero_mul, zero_mul, zero_add] at hcopy
    have hraw := corner_nonpositive_copy_bound
      (show 0 < ell by linarith only [hell.1]) hNpos.le hZd
      (hchi.2.trans (by linarith only [hell.1])) (min_le_left _ _) htotal hcopy
    apply UniversalCornerScalar.nonpositive_price_false (A := A) (b := b) (ell := ell)
      (h := h) (c := c) (Ecap := Ecap) (N := S.universalNegativeChargeMass r p)
      (n := μ.real B) hA.1 hellbox hh hc
    · rw [← hgamma]
      linarith only [hprice]
    · rw [← hgamma, ← htheta]
      exact hthetaBox.2
    · exact hEsmall
    · exact hNpos
    · exact hNn
    · rw [← hgamma]
      exact hraw
end ReverseRecovery
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCornerExclusion
section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
theorem ReverseRecovery.no_corner_positive_source (R : S.ReverseRecovery)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hsource : 0 < μ (S.reverseCompulsorySource R.plateau)) : False := by
  have hcard := R.corner_plateau_card_eq_one hW hd hgap he heq hglobal
  obtain ⟨_, r, _, hpeak, _, _⟩ := S.exists_sharp_corner_peak hW hd hgap he heq hglobal
  change S.IsCommonForwardPeak d c r at hpeak
  obtain ⟨p, hplateau, _, hpair, huniv⟩ :=
    R.exists_corner_one_center_saturated_universal hW hd hgap he heq hglobal
      hcard hsource r hpeak
  exact R.no_corner_one_center_universal r p hplateau hW hd hgap he heq hglobal
    hpair hpeak huniv
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCornerFinalExclusion
section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m d c : ℝ}
theorem no_corner_global_excess (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) : False := by
  obtain ⟨R⟩ := S.exists_reverseRecovery hW hd hgap
  by_cases hnull : μ (S.reverseCompulsorySource R.plateau) = 0
  · have hcard := R.corner_plateau_card_eq_one hW hd hgap he heq hglobal
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
    exact R.no_corner_one_center_empty_source r hr hW hd hgap he heq hglobal hnull
  · exact R.no_corner_positive_source hW hd hgap he heq hglobal
      (pos_iff_ne_zero.mpr hnull)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- BernoulliPresence
section
noncomputable section
namespace Erdos1017.BernoulliPresence
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
def present (X : V → Bool) (S : Finset V) : ℝ := if ∀ v ∈ S, X v = true then 1 else 0
theorem present_eq_prod (X : V → Bool) (S : Finset V) :
    present X S = ∏ v ∈ S, Selector.bit (X v) := by
  simp only [Selector.bit, Finset.prod_boole, present]
  by_cases h : ∀ v ∈ S, X v = true
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]
theorem present_mul (X : V → Bool) (S T : Finset V) :
    present X S * present X T = present X (S ∪ T) := by
  have hu : (∀ v ∈ S ∪ T, X v = true) ↔ (∀ v ∈ S, X v = true) ∧ ∀ v ∈ T, X v = true := by
    simp only [Finset.mem_union, or_imp, forall_and]
  by_cases hs : ∀ v ∈ S, X v = true
  · by_cases ht : ∀ v ∈ T, X v = true
    · simp only [present, ite_eq_left hs, ite_eq_left ht, ite_eq_left (hu.mpr ⟨hs, ht⟩), one_mul]
    · have hn := fun h => ht (hu.mp h).2
      simp only [present, ite_eq_left hs, ite_eq_right ht, ite_eq_right hn, mul_zero]
  · have hn := fun h => hs (hu.mp h).1
    simp only [present, ite_eq_right hs, ite_eq_right hn, zero_mul]
theorem expectation (p : V → ℝ) (S : Finset V) :
    (∑ X, CliqueSampling.weight p X * present X S) = ∏ v ∈ S, p v := by
  simp_rw [present_eq_prod]
  exact CliqueSampling.bernoulli_moment p S
theorem covariance_eq_zero (p : V → ℝ) (S T : Finset V) (h : Disjoint S T) :
    (∑ X, CliqueSampling.weight p X * (present X S * present X T)) -
      (∏ v ∈ S, p v) * (∏ v ∈ T, p v) = 0 := by
  simp_rw [present_mul]
  rw [expectation, Finset.prod_union h, sub_self]
theorem covariance_le_inter (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (S T : Finset V) :
    (∑ X, CliqueSampling.weight p X * (present X S * present X T)) -
      (∏ v ∈ S, p v) * (∏ v ∈ T, p v) ≤ (S ∩ T).card := by
  by_cases h : Disjoint S T
  · rw [covariance_eq_zero p S T h]
    positivity
  · have hc : 0 < (S ∩ T).card :=
      Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp h)
    have hc' : (1 : ℝ) ≤ (S ∩ T).card := by exact_mod_cast hc
    have hprod : (∏ v ∈ S ∪ T, p v) ≤ 1 :=
      Finset.prod_le_one₀ (fun v _ => (hp v).1) (fun v _ => (hp v).2)
    have hnonneg : 0 ≤ (∏ v ∈ S, p v) * (∏ v ∈ T, p v) :=
      mul_nonneg (Finset.prod_nonneg (fun v _ => (hp v).1))
        (Finset.prod_nonneg (fun v _ => (hp v).1))
    simp_rw [present_mul]
    rw [expectation]
    linarith
end Erdos1017.BernoulliPresence
end
end
-- BernoulliFamily
section
noncomputable section
namespace Erdos1017.BernoulliFamily
open scoped BigOperators
variable {V I : Type*} [Fintype V] [DecidableEq V]
def retained (F : Finset I) (S : I → Finset V) (X : V → Bool) : Finset I :=
  F.filter (fun i => ∀ v ∈ S i, X v = true)
def mean (F : Finset I) (S : I → Finset V) (p : V → ℝ) : ℝ :=
  ∑ i ∈ F, ∏ v ∈ S i, p v
theorem retained_card (F : Finset I) (S : I → Finset V) (X : V → Bool) :
    ((retained F S X).card : ℝ) = ∑ i ∈ F, BernoulliPresence.present X (S i) := by
  simp only [retained, BernoulliPresence.present, Finset.card_eq_sum_ones,
    Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> norm_num
theorem expectation (F : Finset I) (S : I → Finset V) (p : V → ℝ) :
    (∑ X, CliqueSampling.weight p X * ((retained F S X).card : ℝ)) = mean F S p := by
  simp only [retained_card, Finset.mul_sum, mean]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact BernoulliPresence.expectation p (S i)
theorem variance_le_overlaps (F : Finset I) (S : I → Finset V) (p : V → ℝ)
    (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) :
    (∑ X, CliqueSampling.weight p X * (((retained F S X).card : ℝ) - mean F S p) ^ 2) ≤
      ∑ i ∈ F, ((F.filter (fun j => ¬Disjoint (S i) (S j))).card : ℝ) := by
  have hmean (i : I) := BernoulliPresence.expectation p (S i)
  have hcov (i j : I) :
      (∑ X, CliqueSampling.weight p X *
        ((BernoulliPresence.present X (S i) - ∏ v ∈ S i, p v) *
          (BernoulliPresence.present X (S j) - ∏ v ∈ S j, p v))) =
      (∑ X, CliqueSampling.weight p X *
        (BernoulliPresence.present X (S i) * BernoulliPresence.present X (S j))) -
        (∏ v ∈ S i, p v) * (∏ v ∈ S j, p v) := by
    have hterm (X : V → Bool) :
        CliqueSampling.weight p X *
          ((BernoulliPresence.present X (S i) - ∏ v ∈ S i, p v) *
            (BernoulliPresence.present X (S j) - ∏ v ∈ S j, p v)) =
        CliqueSampling.weight p X * (BernoulliPresence.present X (S i) *
          BernoulliPresence.present X (S j)) -
          (CliqueSampling.weight p X * BernoulliPresence.present X (S i)) * (∏ v ∈ S j, p v) -
          (CliqueSampling.weight p X * BernoulliPresence.present X (S j)) * (∏ v ∈ S i, p v) +
          CliqueSampling.weight p X * ((∏ v ∈ S i, p v) * (∏ v ∈ S j, p v)) := by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.sum_mul, hmean, CliqueSampling.bernoulli_total, one_mul]
    ring
  have hexpand (X : V → Bool) :
      (((retained F S X).card : ℝ) - mean F S p) ^ 2 =
      ∑ i ∈ F, ∑ j ∈ F, (BernoulliPresence.present X (S i) - ∏ v ∈ S i, p v) *
        (BernoulliPresence.present X (S j) - ∏ v ∈ S j, p v) := by
    simp only [retained_card, mean, ← Finset.sum_sub_distrib, pow_two,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_comm]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j _
  rw [hcov]
  by_cases h : Disjoint (S i) (S j)
  · rw [BernoulliPresence.covariance_eq_zero p (S i) (S j) h]
    simp [h]
  · simp only [h, not_false_eq_true, ↓reduceIte, Nat.cast_one]
    simp_rw [BernoulliPresence.present_mul]
    rw [BernoulliPresence.expectation]
    have hprod : (∏ v ∈ S i ∪ S j, p v) ≤ 1 :=
      Finset.prod_le_one₀ (fun v _ => (hp v).1) (fun v _ => (hp v).2)
    have hnonneg : 0 ≤ (∏ v ∈ S i, p v) * (∏ v ∈ S j, p v) :=
      mul_nonneg (Finset.prod_nonneg (fun v _ => (hp v).1))
        (Finset.prod_nonneg (fun v _ => (hp v).1))
    linarith
theorem variance_le (F : Finset I) (S : I → Finset V) (p : V → ℝ)
    (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (B : ℝ)
    (hB : ∀ i ∈ F, ((F.filter (fun j => ¬Disjoint (S i) (S j))).card : ℝ) ≤ B) :
    (∑ X, CliqueSampling.weight p X * (((retained F S X).card : ℝ) - mean F S p) ^ 2) ≤
      F.card * B := by
  calc
    _ ≤ ∑ i ∈ F, ((F.filter (fun j => ¬Disjoint (S i) (S j))).card : ℝ) :=
      variance_le_overlaps F S p hp
    _ ≤ ∑ _ ∈ F, B := Finset.sum_le_sum hB
    _ = _ := by simp
theorem deviation_mass (F : Finset I) (S : I → Finset V) (p : V → ℝ)
    (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (B t : ℝ) (ht : 0 ≤ t)
    (hB : ∀ i ∈ F, ((F.filter (fun j => ¬Disjoint (S i) (S j))).card : ℝ) ≤ B) :
    t ^ 2 * (∑ X, if t ≤ |((retained F S X).card : ℝ) - mean F S p| then
      CliqueSampling.weight p X else 0) ≤ F.card * B := by
  classical
  calc
    _ ≤ ∑ X, CliqueSampling.weight p X * (((retained F S X).card : ℝ) - mean F S p) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro X _
      have hw := CliqueSampling.weight_nonneg p hp X
      split_ifs with h
      · have hs : t ^ 2 ≤ (((retained F S X).card : ℝ) - mean F S p) ^ 2 := by
          nlinarith [sq_abs (((retained F S X).card : ℝ) - mean F S p)]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hs hw
      · simp only [mul_zero]
        exact mul_nonneg hw (sq_nonneg _)
    _ ≤ _ := variance_le F S p hp B hB
end Erdos1017.BernoulliFamily
end
end
-- WeightedRectangle
section
noncomputable section
namespace Erdos1017.WeightedRectangle
open scoped BigOperators
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
omit [DecidableEq A] [DecidableEq B] in
theorem indicator_sum_eq (X : A → Bool) (Y : B → Bool) (K : A → B → ℝ) :
    (∑ a, ∑ b, Selector.bit (X a) * Selector.bit (Y b) * K a b) =
      ∑ a ∈ Finset.univ.filter (fun a => X a = true),
        ∑ b ∈ Finset.univ.filter (fun b => Y b = true), K a b := by
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  cases hX : X a
  · simp [Selector.bit]
  · simp only [Selector.bit, ↓reduceIte, one_mul]
    apply Finset.sum_congr rfl
    intro b _
    cases Y b <;> simp
theorem bernoulli_representation (p : A → ℝ) (q : B → ℝ) (K : A → B → ℝ) :
    (∑ X : A → Bool, ∑ Y : B → Bool,
      CliqueSampling.weight p X * CliqueSampling.weight q Y *
        ∑ a, ∑ b, Selector.bit (X a) * Selector.bit (Y b) * K a b) =
      ∑ a, ∑ b, p a * q b * K a b := by
  simp only [Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (B → Bool)))
    (t := (Finset.univ : Finset A))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (A → Bool)))
    (t := (Finset.univ : Finset A))]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (B → Bool)))
    (t := (Finset.univ : Finset B))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (A → Bool)))
    (t := (Finset.univ : Finset B))]
  apply Finset.sum_congr rfl
  intro b _
  have hfactor (X : A → Bool) (Y : B → Bool) :
      CliqueSampling.weight p X * CliqueSampling.weight q Y *
        (Selector.bit (X a) * Selector.bit (Y b) * K a b) =
      (CliqueSampling.weight p X * Selector.bit (X a)) *
        (CliqueSampling.weight q Y * Selector.bit (Y b)) * K a b := by ring
  simp_rw [hfactor, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [CliqueSampling.bernoulli_first_moment, ← Finset.sum_mul,
    CliqueSampling.bernoulli_first_moment]
theorem abs_sum_le (K : A → B → ℝ) (η : ℝ)
    (hK : ∀ (X : A → Bool) (Y : B → Bool),
      |∑ a, ∑ b, Selector.bit (X a) * Selector.bit (Y b) * K a b| ≤ η)
    (p : A → ℝ) (q : B → ℝ)
    (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1) (hq : ∀ b, 0 ≤ q b ∧ q b ≤ 1) :
    |∑ a, ∑ b, p a * q b * K a b| ≤ η := by
  rw [← bernoulli_representation p q K]
  calc
    _ ≤ ∑ X : A → Bool, ∑ Y : B → Bool,
        |CliqueSampling.weight p X * CliqueSampling.weight q Y *
          ∑ a, ∑ b, Selector.bit (X a) * Selector.bit (Y b) * K a b| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun X _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ X : A → Bool, ∑ Y : B → Bool,
        CliqueSampling.weight p X * CliqueSampling.weight q Y * η := by
      apply Finset.sum_le_sum
      intro X _
      apply Finset.sum_le_sum
      intro Y _
      have hw := mul_nonneg (CliqueSampling.weight_nonneg p hp X)
        (CliqueSampling.weight_nonneg q hq Y)
      rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (hK X Y) hw
    _ = η := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, CliqueSampling.bernoulli_total, one_mul]
end Erdos1017.WeightedRectangle
end
end
-- CliqueCountingCoordinates
section
noncomputable section
namespace Erdos1017.CliqueCounting
open scoped BigOperators
variable {ι A : Type*} [DecidableEq ι] [Fintype ι] [Fintype A]
def swapCoordinate (i : ι) : ((ι → A) × A) ≃ ((ι → A) × A) where
  toFun z := (Function.update z.1 i z.2, z.1 i)
  invFun z := (Function.update z.1 i z.2, z.1 i)
  left_inv z := by
    rcases z with ⟨X, a⟩
    simp
  right_inv z := by
    rcases z with ⟨X, a⟩
    simp
theorem sum_update (f : (ι → A) → ℝ) (i : ι) :
    (∑ X : ι → A, ∑ a : A, f (Function.update X i a)) =
      Fintype.card A * ∑ X : ι → A, f X := by
  have h := (swapCoordinate (A := A) i).sum_comp (fun z => f z.1)
  simp only [swapCoordinate, Equiv.coe_fn_mk, Fintype.sum_prod_type] at h
  rw [h]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Finset.mul_sum]
theorem sum_update_update (f : (ι → A) → ℝ) (i j : ι) :
    (∑ X : ι → A, ∑ a : A, ∑ b : A,
      f (Function.update (Function.update X i a) j b)) =
      (Fintype.card A : ℝ) ^ 2 * ∑ X : ι → A, f X := by
  rw [sum_update (fun X => ∑ b : A, f (Function.update X j b)) i, sum_update f j]
  ring
theorem abs_sum_le_of_slices (f : (ι → A) → ℝ) (i j : ι) (η : ℝ)
    (h : ∀ X : ι → A, |∑ a : A, ∑ b : A,
      f (Function.update (Function.update X i a) j b)| ≤ η) :
    (Fintype.card A : ℝ) ^ 2 * |∑ X : ι → A, f X| ≤
      Fintype.card (ι → A) * η := by
  have heq := sum_update_update f i j
  have hbound : |∑ X : ι → A, ∑ a : A, ∑ b : A,
      f (Function.update (Function.update X i a) j b)| ≤
      Fintype.card (ι → A) * η := by
    calc
      _ ≤ ∑ X : ι → A, |∑ a : A, ∑ b : A,
          f (Function.update (Function.update X i a) j b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _X : ι → A, η := Finset.sum_le_sum (fun X _ => h X)
      _ = _ := by simp
  rw [heq, abs_mul, abs_of_nonneg (sq_nonneg _)] at hbound
  exact hbound
end Erdos1017.CliqueCounting
end
end
-- CliqueCountingEdge
section
noncomputable section
namespace Erdos1017.CliqueCounting
open scoped BigOperators
variable {ι A : Type*} [DecidableEq ι]
theorem edge_product_factor (E : Finset (ι × ι)) (K : (ι × ι) → A → A → ℝ)
    (X : ι → A) (i j : ι) (hij : i ≠ j)
    (hE : ∀ e ∈ E, ¬ ((e.1 = i ∨ e.2 = i) ∧ (e.1 = j ∨ e.2 = j)))
    (a b : A) :
    (∏ e ∈ E, K e ((Function.update (Function.update X i a) j b) e.1)
      ((Function.update (Function.update X i a) j b) e.2)) =
      (∏ e ∈ E, if e.1 = i ∨ e.2 = i then
        K e ((Function.update X i a) e.1) ((Function.update X i a) e.2) else 1) *
      (∏ e ∈ E, if e.1 = j ∨ e.2 = j then
        K e ((Function.update X j b) e.1) ((Function.update X j b) e.2) else 1) *
      (∏ e ∈ E, if (e.1 = i ∨ e.2 = i) ∨ (e.1 = j ∨ e.2 = j) then 1
        else K e (X e.1) (X e.2)) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e he
  have hsep := hE e he
  by_cases h1 : e.1 = i <;> by_cases h2 : e.2 = i <;>
    by_cases h3 : e.1 = j <;> by_cases h4 : e.2 = j <;>
      simp_all
theorem edge_slice_discrepancy [Fintype A] [DecidableEq A]
    (E : Finset (ι × ι)) (K : (ι × ι) → A → A → ℝ)
    (hK : ∀ e ∈ E, ∀ a b, 0 ≤ K e a b ∧ K e a b ≤ 1)
    (L : A → A → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hL : ∀ (X Y : A → Bool),
      |∑ a, ∑ b, Selector.bit (X a) * Selector.bit (Y b) * L a b| ≤ η)
    (X : ι → A) (i j : ι) (hij : i ≠ j)
    (hE : ∀ e ∈ E, ¬ ((e.1 = i ∨ e.2 = i) ∧ (e.1 = j ∨ e.2 = j))) :
    |∑ a, ∑ b, L a b * ∏ e ∈ E,
      K e ((Function.update (Function.update X i a) j b) e.1)
        ((Function.update (Function.update X i a) j b) e.2)| ≤ η := by
  let p := fun a => ∏ e ∈ E, if e.1 = i ∨ e.2 = i then
    K e ((Function.update X i a) e.1) ((Function.update X i a) e.2) else 1
  let q := fun b => ∏ e ∈ E, if e.1 = j ∨ e.2 = j then
    K e ((Function.update X j b) e.1) ((Function.update X j b) e.2) else 1
  let c := ∏ e ∈ E, if (e.1 = i ∨ e.2 = i) ∨ (e.1 = j ∨ e.2 = j) then 1
    else K e (X e.1) (X e.2)
  have hrange : ∀ (P : (ι × ι) → Prop) [DecidablePred P] (Y : ι → A),
      0 ≤ (∏ e ∈ E, if P e then K e (Y e.1) (Y e.2) else 1) ∧
        (∏ e ∈ E, if P e then K e (Y e.1) (Y e.2) else 1) ≤ 1 := by
    intro P _ Y
    have h0 : ∀ e ∈ E, 0 ≤ (if P e then K e (Y e.1) (Y e.2) else 1) := by
      intro e he
      split_ifs <;> first | exact (hK e he _ _).1 | positivity
    exact ⟨Finset.prod_nonneg h0, Finset.prod_le_one₀ h0 (by
      intro e he
      split_ifs <;> first | exact (hK e he _ _).2 | exact le_rfl)⟩
  have hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1 := fun a => hrange _ (Function.update X i a)
  have hq : ∀ b, 0 ≤ q b ∧ q b ≤ 1 := fun b => hrange _ (Function.update X j b)
  have hc : 0 ≤ c ∧ c ≤ 1 := by
    have hc := hrange (fun e => ¬ ((e.1 = i ∨ e.2 = i) ∨ (e.1 = j ∨ e.2 = j))) X
    simpa only [ite_not] using hc
  have hbound := WeightedRectangle.abs_sum_le L η hL p q hp hq
  have heq : (∑ a, ∑ b, L a b * ∏ e ∈ E,
      K e ((Function.update (Function.update X i a) j b) e.1)
        ((Function.update (Function.update X i a) j b) e.2)) =
      c * ∑ a, ∑ b, p a * q b * L a b := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [edge_product_factor E K X i j hij hE a b]
    change L a b * (p a * q b * c) = c * (p a * q b * L a b)
    ring
  rw [heq, abs_mul, abs_of_nonneg hc.1]
  exact (mul_le_mul_of_nonneg_left hbound hc.1).trans (mul_le_of_le_one_left hη hc.2)
theorem edge_discrepancy [Fintype ι] [Fintype A] [DecidableEq A]
    (E : Finset (ι × ι)) (K : (ι × ι) → A → A → ℝ)
    (hK : ∀ e ∈ E, ∀ a b, 0 ≤ K e a b ∧ K e a b ≤ 1)
    (L : A → A → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hL : ∀ (X Y : A → Bool),
      |∑ a, ∑ b, Selector.bit (X a) * Selector.bit (Y b) * L a b| ≤ η)
    (i j : ι) (hij : i ≠ j)
    (hE : ∀ e ∈ E, ¬ ((e.1 = i ∨ e.2 = i) ∧ (e.1 = j ∨ e.2 = j))) :
    (Fintype.card A : ℝ) ^ 2 *
      |∑ X : ι → A, L (X i) (X j) * ∏ e ∈ E, K e (X e.1) (X e.2)| ≤
        Fintype.card (ι → A) * η := by
  apply abs_sum_le_of_slices _ i j η
  intro X
  simpa only [Function.update_self, Function.update_of_ne hij] using
    edge_slice_discrepancy E K hK L η hη hL X i j hij hE
end Erdos1017.CliqueCounting
end
end
-- CliqueCountingPattern
section
noncomputable section
namespace Erdos1017.CliqueCounting
open scoped BigOperators
variable {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
theorem pattern_discrepancy (E : Finset (Fin k × Fin k))
    (K : (Fin k × Fin k) → A → A → ℝ) (d : (Fin k × Fin k) → ℝ)
    (η : ℝ) (hη : 0 ≤ η)
    (horder : ∀ e ∈ E, e.1 < e.2)
    (hK : ∀ e ∈ E, ∀ a b, 0 ≤ K e a b ∧ K e a b ≤ 1)
    (hd : ∀ e ∈ E, 0 ≤ d e ∧ d e ≤ 1)
    (hcut : ∀ e ∈ E, ∀ (X Y : A → Bool),
      |∑ a, ∑ b, Selector.bit (X a) * Selector.bit (Y b) * (K e a b - d e)| ≤ η) :
    (Fintype.card A : ℝ) ^ 2 *
      |(∑ X : Fin k → A, ∏ e ∈ E, K e (X e.1) (X e.2)) -
        Fintype.card (Fin k → A) * ∏ e ∈ E, d e| ≤
      E.card * Fintype.card (Fin k → A) * η := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert e E he ih =>
    have hrest : ∀ f ∈ E, f.1 < f.2 := fun f hf => horder f (Finset.mem_insert_of_mem hf)
    have hKrest := fun f hf => hK f (Finset.mem_insert_of_mem hf)
    have hdrest := fun f hf => hd f (Finset.mem_insert_of_mem hf)
    have hcutrest := fun f hf => hcut f (Finset.mem_insert_of_mem hf)
    have horde := horder e (Finset.mem_insert_self _ _)
    have hde := hd e (Finset.mem_insert_self _ _)
    have hsep : ∀ f ∈ E, ¬ ((f.1 = e.1 ∨ f.2 = e.1) ∧ (f.1 = e.2 ∨ f.2 = e.2)) := by
      intro f hf hboth
      have hford := hrest f hf
      have hfe : f ≠ e := fun h => he (h ▸ hf)
      rcases hboth with ⟨h1 | h1, h2 | h2⟩
      · omega
      · exact hfe (Prod.ext h1 h2)
      · omega
      · omega
    have hedge := edge_discrepancy E K hKrest (fun a b => K e a b - d e) η hη
      (hcut e (Finset.mem_insert_self _ _)) e.1 e.2 (ne_of_lt horde) hsep
    have hind := ih hrest hKrest hdrest hcutrest
    let u := ∑ X : Fin k → A, (K e (X e.1) (X e.2) - d e) *
      ∏ f ∈ E, K f (X f.1) (X f.2)
    let v := (∑ X : Fin k → A, ∏ f ∈ E, K f (X f.1) (X f.2)) -
      Fintype.card (Fin k → A) * ∏ f ∈ E, d f
    have heq : ((∑ X : Fin k → A, ∏ f ∈ insert e E, K f (X f.1) (X f.2)) -
        Fintype.card (Fin k → A) * ∏ f ∈ insert e E, d f) = u + d e * v := by
      simp only [Finset.prod_insert he, u, v, sub_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      ring
    rw [heq, Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
    have habs : |u + d e * v| ≤ |u| + d e * |v| := by
      simpa only [abs_mul, abs_of_nonneg hde.1] using abs_add_le u (d e * v)
    have hmul := mul_le_mul_of_nonneg_left habs (sq_nonneg (Fintype.card A : ℝ))
    have hv := mul_le_mul_of_nonneg_left hind hde.1
    have hc : 0 ≤ (E.card : ℝ) * Fintype.card (Fin k → A) * η := by positivity
    have hlast := mul_le_of_le_one_left hc hde.2
    change (Fintype.card A : ℝ) ^ 2 * |u| ≤ _ at hedge
    change (Fintype.card A : ℝ) ^ 2 * |v| ≤ _ at hind
    change d e * ((Fintype.card A : ℝ) ^ 2 * |v|) ≤ _ at hv
    nlinarith
end Erdos1017.CliqueCounting
end
end
-- RegularPairSlicing
section
noncomputable section
namespace Erdos1017.RegularPair
variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
theorem slice {s t s' t' : Finset V} {ε α δ : ℝ}
    (h : G.IsUniform ε s t) (hs : s' ⊆ s) (ht : t' ⊆ t)
    (hεα : ε ≤ α) (hδ : 0 ≤ δ) (hεδ : 2 * ε ≤ δ) (hscale : ε ≤ α * δ)
    (hscard : (s.card : ℝ) * α ≤ s'.card)
    (htcard : (t.card : ℝ) * α ≤ t'.card) :
    G.IsUniform δ s' t' ∧
      |(G.edgeDensity s' t' : ℝ) - G.edgeDensity s t| < ε := by
  have hbase := h hs ht
    ((mul_le_mul_of_nonneg_left hεα (Nat.cast_nonneg _)).trans hscard)
    ((mul_le_mul_of_nonneg_left hεα (Nat.cast_nonneg _)).trans htcard)
  refine ⟨?_, hbase⟩
  intro a ha b hb hca hcb
  have hsa : (s.card : ℝ) * ε ≤ a.card := calc
    _ ≤ s.card * (α * δ) := mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _)
    _ = (s.card * α) * δ := by ring
    _ ≤ s'.card * δ := mul_le_mul_of_nonneg_right hscard hδ
    _ ≤ _ := hca
  have htb : (t.card : ℝ) * ε ≤ b.card := calc
    _ ≤ t.card * (α * δ) := mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _)
    _ = (t.card * α) * δ := by ring
    _ ≤ t'.card * δ := mul_le_mul_of_nonneg_right htcard hδ
    _ ≤ _ := hcb
  have hab := h (ha.trans hs) (hb.trans ht) hsa htb
  calc
    |(G.edgeDensity a b : ℝ) - G.edgeDensity s' t'| ≤
        |(G.edgeDensity a b : ℝ) - G.edgeDensity s t| +
        |(G.edgeDensity s t : ℝ) - G.edgeDensity s' t'| := abs_sub_le _ _ _
    _ < ε + ε := add_lt_add hab (by rwa [abs_sub_comm])
    _ ≤ δ := by linarith
theorem slice_sqrt {s t s' t' : Finset V} {ε : ℝ}
    (h : G.IsUniform ε s t) (hε : ε ≤ 1 / 4)
    (hs : s' ⊆ s) (ht : t' ⊆ t)
    (hscard : (s.card : ℝ) * Real.sqrt ε ≤ s'.card)
    (htcard : (t.card : ℝ) * Real.sqrt ε ≤ t'.card) :
    G.IsUniform (Real.sqrt ε) s' t' ∧
      |(G.edgeDensity s' t' : ℝ) - G.edgeDensity s t| < ε := by
  have he : 0 ≤ ε := h.pos.le
  have hsqrt := Real.sq_sqrt he
  have hroot : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  have htwo : 2 * ε ≤ Real.sqrt ε := by nlinarith
  exact slice G h hs ht (by linarith) hroot htwo (by nlinarith) hscard htcard
end Erdos1017.RegularPair
end
end
-- RegularPairDegrees
section
noncomputable section
namespace Erdos1017.RegularPair
open Finset
variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
theorem interedges_card_eq_sum (s t : Finset V) :
    (G.interedges s t).card = ∑ x ∈ s, (t.filter (G.Adj x)).card := by
  simp only [SimpleGraph.interedges, Rel.interedges, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_product]
theorem low_degree_card_le {s t : Finset V} {ε : ℝ}
    (h : G.IsUniform ε s t) (hε : ε ≤ 1) :
    ((s.filter (fun x => ((t.filter (G.Adj x)).card : ℝ) <
      ((G.edgeDensity s t : ℝ) - ε) * t.card)).card : ℝ) ≤ s.card * ε := by
  let B := s.filter (fun x => ((t.filter (G.Adj x)).card : ℝ) <
    ((G.edgeDensity s t : ℝ) - ε) * t.card)
  change (B.card : ℝ) ≤ s.card * ε
  by_contra! hB
  have hBpos : 0 < (B.card : ℝ) := (mul_nonneg (Nat.cast_nonneg _) h.pos.le).trans_lt hB
  have hsum : ((G.interedges B t).card : ℝ) ≤
      B.card * (((G.edgeDensity s t : ℝ) - ε) * t.card) := by
    rw [interedges_card_eq_sum, Nat.cast_sum]
    exact (Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2.le)).trans_eq
      (by simp)
  have hclose := h (Finset.filter_subset _ _) Finset.Subset.rfl hB.le
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hε)
  have htpos : 0 < (t.card : ℝ) := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by exact_mod_cast hBpos)
    have hxt := (Finset.mem_filter.mp hx).2
    by_contra! ht
    have htzero : t.card = 0 := by exact_mod_cast le_antisymm ht (Nat.cast_nonneg _)
    simp [Finset.card_eq_zero.mp htzero] at hxt
  have hdensity : (G.edgeDensity B t : ℝ) ≤ (G.edgeDensity s t : ℝ) - ε := by
    rw [G.edgeDensity_def B t]
    push_cast
    apply (div_le_iff₀ (mul_pos hBpos htpos)).mpr
    nlinarith [hsum]
  have := (abs_sub_lt_iff.mp hclose).2
  linarith
theorem high_degree_card_le {s t : Finset V} {ε : ℝ}
    (h : G.IsUniform ε s t) (hε : ε ≤ 1) :
    ((s.filter (fun x => ((G.edgeDensity s t : ℝ) + ε) * t.card <
      ((t.filter (G.Adj x)).card : ℝ))).card : ℝ) ≤ s.card * ε := by
  let B := s.filter (fun x => ((G.edgeDensity s t : ℝ) + ε) * t.card <
    ((t.filter (G.Adj x)).card : ℝ))
  change (B.card : ℝ) ≤ s.card * ε
  by_contra! hB
  have hBpos : 0 < (B.card : ℝ) := (mul_nonneg (Nat.cast_nonneg _) h.pos.le).trans_lt hB
  have hsum : B.card * (((G.edgeDensity s t : ℝ) + ε) * t.card) ≤
      ((G.interedges B t).card : ℝ) := by
    rw [interedges_card_eq_sum, Nat.cast_sum]
    calc
      _ = ∑ _x ∈ B, (((G.edgeDensity s t : ℝ) + ε) * t.card) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2.le)
  have hclose := h (Finset.filter_subset _ _) Finset.Subset.rfl hB.le
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hε)
  have htpos : 0 < (t.card : ℝ) := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by exact_mod_cast hBpos)
    have hxt := (Finset.mem_filter.mp hx).2
    by_contra! ht
    have htzero : t.card = 0 := by exact_mod_cast le_antisymm ht (Nat.cast_nonneg _)
    simp [Finset.card_eq_zero.mp htzero] at hxt
  have hdensity : (G.edgeDensity s t : ℝ) + ε ≤ (G.edgeDensity B t : ℝ) := by
    rw [G.edgeDensity_def B t]
    push_cast
    apply (le_div_iff₀ (mul_pos hBpos htpos)).mpr
    nlinarith [hsum]
  have := (abs_sub_lt_iff.mp hclose).1
  linarith
variable [DecidableEq V]
theorem atypical_degree_card_le {s t : Finset V} {ε : ℝ}
    (h : G.IsUniform ε s t) (hε : ε ≤ 1) :
    ((s.filter (fun x => ¬
      (((G.edgeDensity s t : ℝ) - ε) * t.card ≤ (t.filter (G.Adj x)).card ∧
       ((t.filter (G.Adj x)).card : ℝ) ≤ ((G.edgeDensity s t : ℝ) + ε) * t.card))).card : ℝ)
      ≤ 2 * ε * s.card := by
  have heq : s.filter (fun x => ¬
      (((G.edgeDensity s t : ℝ) - ε) * t.card ≤ (t.filter (G.Adj x)).card ∧
       ((t.filter (G.Adj x)).card : ℝ) ≤ ((G.edgeDensity s t : ℝ) + ε) * t.card)) =
      (s.filter (fun x => ((t.filter (G.Adj x)).card : ℝ) <
        ((G.edgeDensity s t : ℝ) - ε) * t.card)) ∪
      (s.filter (fun x => ((G.edgeDensity s t : ℝ) + ε) * t.card <
        ((t.filter (G.Adj x)).card : ℝ))) := by
    ext x
    simp only [mem_filter, mem_union, not_and_or, not_le, and_or_left]
  rw [heq]
  have hc := Finset.card_union_le
    (s.filter (fun x => ((t.filter (G.Adj x)).card : ℝ) <
      ((G.edgeDensity s t : ℝ) - ε) * t.card))
    (s.filter (fun x => ((G.edgeDensity s t : ℝ) + ε) * t.card <
      ((t.filter (G.Adj x)).card : ℝ)))
  have hcr := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at hcr
  linarith [low_degree_card_le G h hε, high_degree_card_le G h hε]
theorem atypical_family_card_le {ι : Type*} (I : Finset ι)
    (s : Finset V) (t : ι → Finset V) {ε : ℝ}
    (h : ∀ i ∈ I, G.IsUniform ε s (t i)) (hε : ε ≤ 1) :
    ((s.filter (fun x => ∃ i ∈ I, ¬
      (((G.edgeDensity s (t i) : ℝ) - ε) * (t i).card ≤ ((t i).filter (G.Adj x)).card ∧
       (((t i).filter (G.Adj x)).card : ℝ) ≤
         ((G.edgeDensity s (t i) : ℝ) + ε) * (t i).card))).card : ℝ)
      ≤ 2 * I.card * ε * s.card := by
  classical
  let B := fun i => s.filter (fun x => ¬
    (((G.edgeDensity s (t i) : ℝ) - ε) * (t i).card ≤ ((t i).filter (G.Adj x)).card ∧
     (((t i).filter (G.Adj x)).card : ℝ) ≤
       ((G.edgeDensity s (t i) : ℝ) + ε) * (t i).card))
  have heq : s.filter (fun x => ∃ i ∈ I, ¬
      (((G.edgeDensity s (t i) : ℝ) - ε) * (t i).card ≤ ((t i).filter (G.Adj x)).card ∧
       (((t i).filter (G.Adj x)).card : ℝ) ≤
         ((G.edgeDensity s (t i) : ℝ) + ε) * (t i).card)) = I.biUnion B := by
    ext x
    simp only [mem_filter, mem_biUnion, B]
    constructor
    · rintro ⟨hx,i,hi,hn⟩
      exact ⟨i,hi,hx,hn⟩
    · rintro ⟨i,hi,hx,hn⟩
      exact ⟨hx,i,hi,hn⟩
  rw [heq]
  calc
    ((I.biUnion B).card : ℝ) ≤ ∑ i ∈ I, ((B i).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, 2 * ε * s.card :=
      Finset.sum_le_sum (fun i hi => atypical_degree_card_le G (h i hi) hε)
    _ = _ := by simp; ring
end Erdos1017.RegularPair
end
end
-- RegularPairDiscrepancy
section
noncomputable section
namespace Erdos1017.RegularPair
open Finset
variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
theorem density_mul_cards (a b : Finset V) :
    (G.edgeDensity a b : ℝ) * a.card * b.card = (G.interedges a b).card := by
  by_cases ha : a = ∅
  · subst a
    simp [SimpleGraph.edgeDensity_def, SimpleGraph.interedges_def]
  by_cases hb : b = ∅
  · subst b
    simp [SimpleGraph.edgeDensity_def, SimpleGraph.interedges_def]
  have hapos : (a.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr ha)
  have hbpos : (b.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hb)
  rw [SimpleGraph.edgeDensity_def]
  push_cast
  field_simp
theorem rectangle_discrepancy {s t a b : Finset V} {ε : ℝ}
    (h : G.IsUniform ε s t) (ha : a ⊆ s) (hb : b ⊆ t) :
    |((G.interedges a b).card : ℝ) - (G.edgeDensity s t : ℝ) * a.card * b.card|
      ≤ ε * s.card * t.card := by
  have ha0 : 0 ≤ (a.card : ℝ) := Nat.cast_nonneg _
  have hb0 : 0 ≤ (b.card : ℝ) := Nat.cast_nonneg _
  have hs0 : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
  have ht0 : 0 ≤ (t.card : ℝ) := Nat.cast_nonneg _
  have has : (a.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_le_card ha
  have hbt : (b.card : ℝ) ≤ t.card := by exact_mod_cast Finset.card_le_card hb
  have he0 : 0 ≤ ε := h.pos.le
  have hfactor :
      |((G.interedges a b).card : ℝ) - (G.edgeDensity s t : ℝ) * a.card * b.card| =
        |(G.edgeDensity a b : ℝ) - G.edgeDensity s t| * a.card * b.card := by
    rw [← density_mul_cards G a b]
    rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0]
  have hunit : |(G.edgeDensity a b : ℝ) - G.edgeDensity s t| ≤ 1 := by
    have ha1 : (G.edgeDensity a b : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one a b
    have hs1 : (G.edgeDensity s t : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one s t
    have ha2 : 0 ≤ (G.edgeDensity a b : ℝ) := by exact_mod_cast G.edgeDensity_nonneg a b
    have hs2 : 0 ≤ (G.edgeDensity s t : ℝ) := by exact_mod_cast G.edgeDensity_nonneg s t
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hfactor]
  by_cases hsa : (s.card : ℝ) * ε ≤ a.card
  · by_cases htb : (t.card : ℝ) * ε ≤ b.card
    · have hclose := (h ha hb hsa htb).le
      calc
        _ ≤ ε * a.card * b.card := by gcongr
        _ ≤ ε * s.card * t.card := by gcongr
    · have hsmall : (b.card : ℝ) ≤ ε * t.card := by linarith
      calc
        _ ≤ (1 : ℝ) * a.card * b.card := by gcongr
        _ ≤ s.card * (ε * t.card) := by simpa only [one_mul] using mul_le_mul has hsmall hb0 hs0
        _ = _ := by ring
  · have hsmall : (a.card : ℝ) ≤ ε * s.card := by linarith
    calc
      _ ≤ (1 : ℝ) * a.card * b.card := by gcongr
      _ ≤ (ε * s.card) * t.card := by
        simpa only [one_mul] using mul_le_mul hsmall hbt hb0 (mul_nonneg h.pos.le hs0)
      _ = _ := by ring
theorem rectangle_sum_discrepancy {s t a b : Finset V} {ε : ℝ}
    (h : G.IsUniform ε s t) (ha : a ⊆ s) (hb : b ⊆ t) :
    |∑ x ∈ a, ∑ y ∈ b, ((if G.Adj x y then (1 : ℝ) else 0) - G.edgeDensity s t)|
      ≤ ε * s.card * t.card := by
  have heq : (∑ x ∈ a, ∑ y ∈ b,
      ((if G.Adj x y then (1 : ℝ) else 0) - G.edgeDensity s t)) =
      ((G.interedges a b).card : ℝ) - (G.edgeDensity s t : ℝ) * a.card * b.card := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [interedges_card_eq_sum, Nat.cast_sum]
    have hc : ∀ x, (∑ y ∈ b, if G.Adj x y then (1 : ℝ) else 0) =
        ((b.filter (G.Adj x)).card : ℝ) := by
      intro x
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp only [hc]
    ring
  rw [heq]
  exact rectangle_discrepancy G h ha hb
end Erdos1017.RegularPair
end
end
