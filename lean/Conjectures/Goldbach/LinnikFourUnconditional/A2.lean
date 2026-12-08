import Conjectures.Goldbach.LinnikFourUnconditional.A1
import Conjectures.Goldbach.LinnikFourUnconditional.FacetData
import Conjectures.Goldbach.LinnikFourUnconditional.CWCore
import Conjectures.Goldbach.LinnikFourUnconditional.C01C
import Conjectures.Goldbach.LinnikFourUnconditional.C02C
import Conjectures.Goldbach.LinnikFourUnconditional.C03C
import Conjectures.Goldbach.LinnikFourUnconditional.C04C
import Conjectures.Goldbach.LinnikFourUnconditional.C05C
import Conjectures.Goldbach.LinnikFourUnconditional.C06C
import Conjectures.Goldbach.LinnikFourUnconditional.C07C
import Conjectures.Goldbach.LinnikFourUnconditional.C08C
import Conjectures.Goldbach.LinnikFourUnconditional.M01
import Conjectures.Goldbach.LinnikFourUnconditional.M02
import Conjectures.Goldbach.LinnikFourUnconditional.M03
import Conjectures.Goldbach.LinnikFourUnconditional.M04
import Conjectures.Goldbach.LinnikFourUnconditional.M05
import Conjectures.Goldbach.LinnikFourUnconditional.M06
import Conjectures.Goldbach.LinnikFourUnconditional.M07
import Conjectures.Goldbach.LinnikFourUnconditional.M08
import Conjectures.Goldbach.LinnikFourUnconditional.M09
import Conjectures.Goldbach.LinnikFourUnconditional.M10
import Conjectures.Goldbach.LinnikFourUnconditional.M11
import Conjectures.Goldbach.LinnikFourUnconditional.M12
import Conjectures.Goldbach.LinnikFourUnconditional.M13
import Conjectures.Goldbach.LinnikFourUnconditional.M14
import Conjectures.Goldbach.LinnikFourUnconditional.M15
import Conjectures.Goldbach.LinnikFourUnconditional.M16
import Conjectures.Goldbach.LinnikFourUnconditional.M17
import Conjectures.Goldbach.LinnikFourUnconditional.M18
import Conjectures.Goldbach.LinnikFourUnconditional.M19
import Conjectures.Goldbach.LinnikFourUnconditional.M20

/-
Derived from goldbach-frontier. Copyright 2026 the authors.
Apache License, Version 2.0; see repository LICENSE.
Source: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Revision: b9a1090c996159da138958e0939535a836e49d63
Files: lean/Goldbach/Linnik4CW.lean; lean/Goldbach/Linnik4Majorant.lean
Modified by cjz97: module regrouping and supported command scopes; local compatibility spellings; local continuity witnesses where needed
-/


section
namespace Goldbach.Linnik4.CW
open Complex Finset
noncomputable section
def zR (x : Z2) : ℝ := (x.p : ℝ) - x.n
def toC (x : G4) : ℂ := ⟨(x.rp : ℝ) - x.rn, (x.ip : ℝ) - x.im⟩
@[simp] lemma toC_re (x : G4) : (toC x).re = (x.rp : ℝ) - x.rn := rfl
@[simp] lemma toC_im (x : G4) : (toC x).im = (x.ip : ℝ) - x.im := rfl
lemma toC_zero : toC G4.zero = 0 := by apply Complex.ext <;> simp [G4.zero]
lemma toC_one : toC G4.one = 1 := by apply Complex.ext <;> simp [G4.one]
lemma toC_ofNat (d : ℕ) : toC (G4.ofNat d) = (d : ℂ) := by apply Complex.ext <;> simp [G4.ofNat]
lemma toC_gadd (x y : G4) : toC (gadd x y) = toC x + toC y := by
  apply Complex.ext <;> simp [gadd] <;> ring
lemma toC_gsub (x y : G4) : toC (gsub x y) = toC x - toC y := by
  apply Complex.ext <;> simp [gsub] <;> ring
lemma toC_gneg (x : G4) : toC (gneg x) = - toC x := by
  apply Complex.ext <;> simp [gneg]
lemma toC_gmul (x y : G4) : toC (gmul x y) = toC x * toC y := by
  apply Complex.ext <;> simp [gmul] <;> ring
lemma toC_gnsmul (k : ℕ) (x : G4) : toC (gnsmul k x) = (k : ℂ) * toC x := by
  apply Complex.ext <;> simp [gnsmul] <;> ring
lemma toC_gconj (x : G4) : toC (gconj x) = (starRingEnd ℂ) (toC x) := by
  apply Complex.ext <;> simp [gconj]
lemma cast_tsub_sub (a b : ℕ) : ((a - b : ℕ) : ℝ) - ((b - a : ℕ) : ℝ) = (a : ℝ) - b := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; simp
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; simp
lemma toC_gnorm (x : G4) : toC (gnorm x) = toC x := by
  apply Complex.ext <;> simp only [gnorm, toC_re, toC_im, Nat.sub_eq, cast_tsub_sub]
lemma cast_adiff (a b : ℕ) : ((adiff a b : ℕ) : ℝ) = |(a : ℝ) - b| := by
  unfold adiff
  rcases le_total a b with h | h
  · rw [Nat.add_eq, Nat.sub_eq, Nat.sub_eq, Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_sub h,
      abs_of_nonpos (by simp [h])]; simp
  · rw [Nat.add_eq, Nat.sub_eq, Nat.sub_eq, Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_sub h,
      abs_of_nonneg (by simp [h])]; simp
lemma norm_toC_le (x : G4) : ‖toC x‖ ≤ (gabs1 x : ℝ) := by
  have := Complex.norm_le_abs_re_add_abs_im (toC x)
  simp only [gabs1, Nat.add_eq, Nat.cast_add, cast_adiff]
  simpa using this
def ev : List G4 → ℂ → ℂ
  | [], _ => 0
  | a :: P, z => toC a + z * ev P z
@[simp] lemma ev_nil (z : ℂ) : ev [] z = 0 := rfl
@[simp] lemma ev_cons (a : G4) (P : List G4) (z : ℂ) : ev (a :: P) z = toC a + z * ev P z := rfl
lemma ev_ladd (P Q : List G4) (z : ℂ) : ev (ladd P Q) z = ev P z + ev Q z := by
  induction P generalizing Q with
  | nil => simp [ladd]
  | cons a P ih =>
    cases Q with
    | nil => simp [ladd]
    | cons b Q => simp [ladd, ih, toC_gadd]; ring
lemma ev_map_gneg (Q : List G4) (z : ℂ) : ev (Q.map gneg) z = - ev Q z := by
  induction Q with
  | nil => simp
  | cons a Q ih => simp [ih, toC_gneg]; ring
lemma ev_lsub (P Q : List G4) (z : ℂ) : ev (lsub P Q) z = ev P z - ev Q z := by
  induction P generalizing Q with
  | nil => simp [lsub, ev_map_gneg]
  | cons a P ih =>
    cases Q with
    | nil => simp [lsub]
    | cons b Q => simp [lsub, ih, toC_gsub]; ring
lemma ev_lmul (a : G4) (Q : List G4) (z : ℂ) : ev (lmul a Q) z = toC a * ev Q z := by
  induction Q with
  | nil => simp [lmul]
  | cons b Q ih => simp only [lmul, List.map_cons, ev_cons, toC_gmul] at *; rw [ih]; ring
lemma ev_lnsmul (k : ℕ) (Q : List G4) (z : ℂ) : ev (lnsmul k Q) z = (k : ℂ) * ev Q z := by
  induction Q with
  | nil => simp [lnsmul]
  | cons b Q ih => simp only [lnsmul, List.map_cons, ev_cons, toC_gnsmul] at *; rw [ih]; ring
lemma ev_conv (P Q : List G4) (z : ℂ) : ev (conv P Q) z = ev P z * ev Q z := by
  induction P with
  | nil => simp [conv]
  | cons a P ih => simp [conv, ev_ladd, ev_lmul, ih, toC_zero]; ring
lemma ev_map_gnorm (P : List G4) (z : ℂ) : ev (P.map gnorm) z = ev P z := by
  induction P with
  | nil => simp
  | cons a P ih => simp [ih, toC_gnorm]
lemma ev_nconv (P Q : List G4) (z : ℂ) : ev (nconv P Q) z = ev P z * ev Q z := by
  rw [nconv, ev_map_gnorm, ev_conv]
lemma ev_append (P Q : List G4) (z : ℂ) : ev (P ++ Q) z = ev P z + z ^ P.length * ev Q z := by
  induction P with
  | nil => simp
  | cons a P ih => simp [ih, pow_succ]; ring
lemma ev_replicate_zero (k : ℕ) (z : ℂ) : ev (List.replicate k G4.zero) z = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, toC_zero]
lemma ev_shiftR (k : ℕ) (P : List G4) (z : ℂ) : ev (shiftR k P) z = z ^ k * ev P z := by
  simp [shiftR, ev_append, ev_replicate_zero]
lemma ev_single (a : G4) (z : ℂ) : ev [a] z = toC a := by simp
lemma ev_rc_mul (P : List G4) (z : ℂ) (hz : z * (starRingEnd ℂ) z = 1) :
    ev (rc P) z * z = z ^ P.length * (starRingEnd ℂ) (ev P z) := by
  induction P with
  | nil => simp [rc]
  | cons a P ih =>
    have e1 : rc (a :: P) = rc P ++ [gconj a] := by simp [rc]
    have hl : (rc P).length = P.length := by simp [rc]
    rw [e1, ev_append, ev_single, hl, add_mul, ih, toC_gconj]
    simp only [ev_cons, map_add, map_mul, List.length_cons, pow_succ]
    linear_combination (-(z ^ P.length * (starRingEnd ℂ) (ev P z))) * hz
lemma ev_rc (P : List G4) (z : ℂ) (hz : z * (starRingEnd ℂ) z = 1) :
    ev (rc P) z = z ^ (P.length - 1) * (starRingEnd ℂ) (ev P z) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  cases P with
  | nil => simp [rc]
  | cons a Q =>
    have := ev_rc_mul (a :: Q) z hz
    simp only [List.length_cons, Nat.add_sub_cancel, pow_succ] at this ⊢
    exact mul_right_cancel₀ hz0 (by rw [this]; ring)
lemma ev_evens (P : List G4) (z : ℂ) : ev P z + ev P (-z) = 2 * ev (evens P) (z ^ 2) := by
  induction P using evens.induct with
  | case1 => simp [evens]
  | case2 a => simp [evens]; ring
  | case3 a b P ih => simp only [evens, ev_cons]; linear_combination z ^ 2 * ih
lemma norm_ev_le (P : List G4) (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖ev P z‖ ≤ (l1 P : ℝ) := by
  induction P with
  | nil => simp [l1]
  | cons a P ih =>
    simp only [ev_cons, l1, Nat.add_eq, Nat.cast_add]
    calc ‖toC a + z * ev P z‖ ≤ ‖toC a‖ + ‖z‖ * ‖ev P z‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ (gabs1 a : ℝ) + 1 * (l1 P : ℝ) := by
          gcongr
          exact norm_toC_le a
      _ = _ := by ring
lemma continuous_ev (P : List G4) : Continuous (fun z => ev P z) := by
  induction P with
  | nil => simpa using continuous_const
  | cons a P ih => exact continuous_const.add (continuous_id.mul ih)
def zc (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I)
lemma norm_zc (x : ℝ) : ‖zc x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma zc_ne (x : ℝ) : zc x ≠ 0 := Complex.exp_ne_zero _
lemma zc_conj (x : ℝ) : zc x * (starRingEnd ℂ) (zc x) = 1 := by
  rw [Complex.mul_conj', norm_zc]; simp
lemma zc_add_one (x : ℝ) : zc (x + 1) = zc x := by
  unfold zc
  rw [show ((2 * Real.pi * (x + 1) : ℝ) : ℂ) * I = ((2 * Real.pi * x : ℝ) : ℂ) * I + 2 * Real.pi * I by
    push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
lemma zc_half (y : ℝ) : zc (y / 2 + 1 / 2) = - zc (y / 2) := by
  unfold zc
  rw [show ((2 * Real.pi * (y / 2 + 1 / 2) : ℝ) : ℂ) * I = ((2 * Real.pi * (y / 2) : ℝ) : ℂ) * I + Real.pi * I by
    push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
  ring
lemma zc_sq (y : ℝ) : zc (y / 2) ^ 2 = zc y := by
  unfold zc
  rw [sq, ← Complex.exp_add]
  congr 1
  push_cast; ring
lemma continuous_zc : Continuous zc := by
  unfold zc
  fun_prop
lemma zc_re (x : ℝ) : (zc x).re = Real.cos (2 * Real.pi * x) := Complex.exp_ofReal_mul_I_re _
lemma zc_im (x : ℝ) : (zc x).im = Real.sin (2 * Real.pi * x) := Complex.exp_ofReal_mul_I_im _
lemma ev_sqp (H : List G4) (z : ℂ) (hz : z * (starRingEnd ℂ) z = 1) :
    ev (sqp H) z = z ^ (H.length - 1) * (Complex.normSq (ev H z) : ℂ) := by
  rw [sqp, ev_nconv, ev_rc H z hz, ← Complex.mul_conj]
  ring
lemma ev_fpoly (d : ℕ) (H : List G4) (z : ℂ) (hz : z * (starRingEnd ℂ) z = 1) :
    ev (fpoly d H) z = z ^ (H.length - 1) * ((d : ℂ) + (Complex.normSq (ev H z) : ℂ)) := by
  rw [fpoly, ev_ladd, ev_sqp H z hz, ev_shiftR, ev_single, toC_ofNat, Nat.sub_eq]
  ring
lemma ev_subOff (m : ℕ) (P : List G4) (k : ℕ) (Q : List G4) (z : ℂ) (hz : z ≠ 0) :
    ev (subOff m P k Q).2 z / z ^ (subOff m P k Q).1 = ev P z / z ^ m - ev Q z / z ^ k := by
  unfold subOff
  cases h : Nat.ble k m
  · have hkm : m ≤ k := by
      rw [← Bool.not_eq_true, Nat.ble_eq] at h; omega
    simp only [cond_false, ev_lsub, ev_shiftR, Nat.sub_eq]
    have : z ^ k = z ^ (k - m) * z ^ m := by rw [← pow_add, Nat.sub_add_cancel hkm]
    rw [this]; field_simp
  · have hkm : k ≤ m := by
      rw [Nat.ble_eq] at h; exact h
    simp only [cond_true, ev_lsub, ev_shiftR, Nat.sub_eq]
    have : z ^ m = z ^ (m - k) * z ^ k := by rw [← pow_add, Nat.sub_add_cancel hkm]
    rw [this]; field_simp
lemma halve_spec (m : ℕ) (P : List G4) (w : ℂ) (hw : w ≠ 0) :
    ev P w / w ^ m + ev P (-w) / (-w) ^ m = 2 * (ev (halve m P).2 (w ^ 2) / (w ^ 2) ^ (halve m P).1) := by
  unfold halve
  cases h : Nat.beq (Nat.mod m 2) 0
  · have hm : m % 2 = 1 := by
      rw [← Bool.not_eq_true, Nat.beq_eq] at h; change ¬ m % 2 = 0 at h; omega
    simp only [cond_false, Nat.add_eq]
    have hodd : Odd m := Nat.odd_iff.2 hm
    have e2 : (w ^ 2) ^ Nat.div (m + 1) 2 = w ^ (m + 1) := by
      rw [← pow_mul]; congr 1; show 2 * ((m + 1) / 2) = m + 1; omega
    have hE := ev_evens (G4.zero :: P) w
    simp only [ev_cons, toC_zero] at hE
    have h2 : 2 * ev (evens (G4.zero :: P)) (w ^ 2) = w * (ev P w - ev P (-w)) := by
      linear_combination -hE
    rw [e2, hodd.neg_pow, mul_div_assoc', h2, pow_succ]
    have hm0 : w ^ m ≠ 0 := pow_ne_zero _ hw
    field_simp
    ring
  · have hm : m % 2 = 0 := by
      rw [Nat.beq_eq] at h; exact h
    simp only [cond_true]
    have hev : Even m := Nat.even_iff.2 hm
    have e2 : (w ^ 2) ^ Nat.div m 2 = w ^ m := by
      rw [← pow_mul]; congr 1; show 2 * (m / 2) = m; omega
    have hE := ev_evens P w
    rw [e2, hev.neg_pow]
    field_simp
    linear_combination hE
lemma fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fact, ih, Nat.factorial_succ]
lemma ev_map_range (f : ℕ → G4) (n : ℕ) (z : ℂ) :
    ev ((List.range n).map f) z = ∑ j ∈ range n, toC (f j) * z ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, ev_append, ih, Finset.sum_range_succ]
    simp; ring
lemma toC_gpow (q : G4) (j : ℕ) : toC (gpow q j) = toC q ^ j := by
  induction j with
  | zero => simp [gpow, toC_one]
  | succ j ih => simp [gpow, toC_gnorm, toC_gmul, ih, pow_succ]
def pOf (tx ty : Z2) : ℂ := toC (qOf tx ty) / 2048
lemma wt_cast (j : ℕ) (hj : j ≤ 20) :
    (wt j : ℂ) = (2 : ℂ) ^ 220 * (Nat.factorial 20 : ℂ) / ((2048 : ℂ) ^ j * (Nat.factorial j : ℂ)) := by
  have hd : (Nat.factorial j) ∣ (Nat.factorial 20) := Nat.factorial_dvd_factorial hj
  have hf : (Nat.factorial j : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h2 : (2 : ℂ) ^ 220 = 2 ^ (11 * (20 - j)) * 2048 ^ j := by
    rw [show (2048 : ℂ) = 2 ^ 11 by norm_num, ← pow_mul, ← pow_add]
    congr 1; omega
  simp only [wt, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, fact_eq, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [show (Nat.factorial 20).div j.factorial = Nat.factorial 20 / j.factorial from rfl,
    Nat.cast_div hd hf, h2]
  field_simp
lemma CE_def : CE = Nat.mul (Nat.pow 2 401) (Nat.mul (fact 20) (fact 20)) := by unfold CE; rfl
lemma DD_def : DD = Nat.mul (Nat.pow 2 220) (fact 20) := by unfold DD; rfl
lemma DD_real : (DD : ℝ) = (2 : ℝ) ^ 220 * (fact 20 : ℝ) := by
  rw [DD_def, Nat.mul_eq, Nat.cast_mul, Nat.pow_eq, Nat.cast_pow, Nat.cast_ofNat]
lemma ev_spoly (tx ty : Z2) (z : ℂ) :
    ev (spoly tx ty) z = (DD : ℂ) * ∑ j ∈ range 21, (pOf tx ty * z) ^ j / (Nat.factorial j : ℂ) := by
  rw [spoly, ev_map_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 20 := by simp at hj; omega
  rw [toC_gnsmul, toC_gpow, wt_cast j hj', pOf, mul_pow, div_pow]
  have hD : (DD : ℂ) = (2 : ℂ) ^ 220 * (Nat.factorial 20 : ℂ) := by
    rw [← fact_eq]; exact_mod_cast DD_real
  rw [hD]
  have hf : (Nat.factorial j : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp
lemma spoly_length (tx ty : Z2) : (spoly tx ty).length = 21 := by simp [spoly, NT]
lemma CE_eq : (CE : ℝ) = (DD : ℝ) ^ 2 / 2 ^ 39 := by
  have h : (CE : ℝ) * 2 ^ 39 = (DD : ℝ) ^ 2 := by
    rw [CE_def, DD_real, Nat.mul_eq, Nat.mul_eq, Nat.cast_mul, Nat.cast_mul, Nat.pow_eq, Nat.cast_pow,
      Nat.cast_ofNat]
    have e : (2:ℝ) ^ 401 * 2 ^ 39 = 2 ^ 220 * 2 ^ 220 := by rw [← pow_add, ← pow_add]
    linear_combination ((fact 20 : ℝ) * fact 20) * e
  rw [← h]; field_simp
lemma DD_pos : (0 : ℝ) < DD := by
  rw [DD_real, fact_eq]
  have := Nat.factorial_pos 20
  positivity
def eplus (tx ty : Z2) (x : ℝ) : ℝ :=
  Complex.normSq (∑ j ∈ range 21, (pOf tx ty * zc x) ^ j / (Nat.factorial j : ℂ)) + 1 / 2 ^ 39
lemma ev_epoly (tx ty : Z2) (x : ℝ) :
    ev (epoly tx ty) (zc x) = zc x ^ 20 * (((DD : ℝ) ^ 2 * eplus tx ty x : ℝ) : ℂ) := by
  rw [epoly, ev_ladd, ev_sqp _ _ (zc_conj x), ev_shiftR, ev_single, toC_ofNat, spoly_length, ev_spoly]
  simp only [NN, eplus, Complex.normSq_mul, Complex.normSq_natCast]
  have hce : (CE : ℂ) = ((CE : ℝ) : ℂ) := by simp
  rw [hce, CE_eq]
  push_cast
  ring
lemma tauOK_norm (tx ty : Z2) (h : tauOK tx ty = true) : ‖pOf tx ty‖ ≤ 2 := by
  unfold tauOK at h
  rw [Nat.ble_eq] at h
  have h' : ((adiff tx.p tx.n : ℕ) : ℝ) * (adiff tx.p tx.n : ℕ) + (adiff ty.p ty.n : ℕ) * (adiff ty.p ty.n : ℕ)
      ≤ 16777216 := by exact_mod_cast h
  rw [cast_adiff, cast_adiff] at h'
  have hsq : ‖pOf tx ty‖ ^ 2 ≤ 2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, pOf, Complex.normSq_div, Complex.normSq_apply, Complex.normSq_apply]
    simp only [toC_re, toC_im, qOf]
    have e1 : |(tx.p : ℝ) - tx.n| * |(tx.p : ℝ) - tx.n| = ((tx.p : ℝ) - tx.n) * ((tx.p : ℝ) - tx.n) :=
      abs_mul_abs_self _
    have e2 : |(ty.p : ℝ) - ty.n| * |(ty.p : ℝ) - ty.n| = ((ty.n : ℝ) - ty.p) * ((ty.n : ℝ) - ty.p) := by
      rw [abs_mul_abs_self]; ring
    norm_num
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 hsq
lemma exp_two_lt : Real.exp 2 < 15 / 2 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith
lemma tilt_le_eplus (tx ty : Z2) (h : tauOK tx ty = true) (x : ℝ) :
    tilt (zR tx / 1024) (zR ty / 1024) x ≤ eplus tx ty x := by
  obtain ⟨w, hw⟩ : ∃ w, w = pOf tx ty * zc x := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ range 21, w ^ j / (Nat.factorial j : ℂ) := ⟨_, rfl⟩
  have hwn : ‖w‖ ≤ 2 := by rw [hw, norm_mul, norm_zc, mul_one]; exact tauOK_norm tx ty h
  have hre : 2 * w.re = zR tx / 1024 * Real.cos (2 * Real.pi * x) + zR ty / 1024 * Real.sin (2 * Real.pi * x) := by
    rw [hw, Complex.mul_re, zc_re, zc_im, pOf]
    simp [qOf, zR]
    ring
  have htilt : tilt (zR tx / 1024) (zR ty / 1024) x = ‖Complex.exp w‖ ^ 2 := by
    rw [tilt, Complex.norm_exp, sq, ← Real.exp_add, ← two_mul, hre]
  have hb := Complex.exp_bound' (x := w) (n := 21) (by
    rw [div_le_iff₀ (by norm_num)]; norm_num; linarith)
  rw [← hS] at hb
  have hT : ‖w‖ ^ 21 / (Nat.factorial 21 : ℝ) * 2 ≤ 2 ^ 21 / (Nat.factorial 21 : ℝ) * 2 := by
    gcongr
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 2 ^ 21 / (Nat.factorial 21 : ℝ) * 2 := ⟨_, rfl⟩
  rw [← hTdef] at hT
  have hT0 : 0 ≤ T := by positivity
  have h1 : ‖Complex.exp w - S‖ ≤ T := hb.trans hT
  have hexp : ‖Complex.exp w‖ ≤ Real.exp 2 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm w).trans hwn)
  have hS8 : ‖S‖ ≤ 8 := by
    have := norm_sub_le_norm_sub_add_norm_sub (S) (Complex.exp w) 0
    have h2 : ‖S‖ ≤ ‖Complex.exp w‖ + T := by
      calc ‖S‖ = ‖(S - Complex.exp w) + Complex.exp w‖ := by ring_nf
        _ ≤ ‖S - Complex.exp w‖ + ‖Complex.exp w‖ := norm_add_le _ _
        _ ≤ T + ‖Complex.exp w‖ := by rw [norm_sub_rev]; gcongr
        _ = _ := by ring
    have hTs : T ≤ 1 / 10 := by rw [hTdef]; norm_num [Nat.factorial]
    have h7 := exp_two_lt
    linarith
  have h3 : ‖Complex.exp w‖ ≤ ‖S‖ + T := by
    calc ‖Complex.exp w‖ = ‖(Complex.exp w - S) + S‖ := by ring_nf
      _ ≤ ‖Complex.exp w - S‖ + ‖S‖ := norm_add_le _ _
      _ ≤ T + ‖S‖ := by gcongr
      _ = _ := by ring
  have hTT : 16 * T + T ^ 2 ≤ 1 / 2 ^ 39 := by rw [hTdef]; norm_num [Nat.factorial]
  rw [htilt, eplus, Complex.normSq_eq_norm_sq, ← hw, ← hS]
  have hS0 := norm_nonneg S
  have hE0 := norm_nonneg (Complex.exp w)
  calc ‖Complex.exp w‖ ^ 2 ≤ (‖S‖ + T) ^ 2 := by gcongr
    _ = ‖S‖ ^ 2 + 2 * T * ‖S‖ + T ^ 2 := by ring
    _ ≤ ‖S‖ ^ 2 + 2 * T * 8 + T ^ 2 := by gcongr
    _ ≤ ‖S‖ ^ 2 + 1 / 2 ^ 39 := by linarith
lemma sosOK_sound (G : ℕ × List G4) (s : Sos) (h : sosOK G s = true) (x : ℝ) :
    0 < (ev G.2 (zc x) / zc x ^ G.1).re := by
  unfold sosOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hd, hR⟩ := h
  have hz0 : zc x ≠ 0 := zc_ne x
  have hsub := ev_subOff G.1 G.2 (Nat.sub s.H.length 1) (lnsmul (Nat.pow 2 s.e) (fpoly s.d s.H)) (zc x) hz0
  set R := subOff G.1 G.2 (Nat.sub s.H.length 1) (lnsmul (Nat.pow 2 s.e) (fpoly s.d s.H))
  have hQ : ev (lnsmul (Nat.pow 2 s.e) (fpoly s.d s.H)) (zc x) / zc x ^ (Nat.sub s.H.length 1) =
      (((2 : ℝ) ^ s.e * (s.d + Complex.normSq (ev s.H (zc x))) : ℝ) : ℂ) := by
    rw [ev_lnsmul, ev_fpoly _ _ _ (zc_conj x), Nat.sub_eq]
    have : zc x ^ (s.H.length - 1) ≠ 0 := pow_ne_zero _ hz0
    field_simp
    simp only [Nat.pow_eq]; push_cast; ring
  have hG : ev G.2 (zc x) / zc x ^ G.1 = (((2 : ℝ) ^ s.e * (s.d + Complex.normSq (ev s.H (zc x))) : ℝ) : ℂ) +
      ev R.2 (zc x) / zc x ^ R.1 := by rw [hsub, hQ]; ring
  have hRn : ‖ev R.2 (zc x) / zc x ^ R.1‖ ≤ (l1 R.2 : ℝ) := by
    rw [norm_div, norm_pow, norm_zc, one_pow, div_one]
    exact norm_ev_le _ _ (by rw [norm_zc])
  have hR' : (2 : ℝ) * (l1 R.2 : ℝ) ≤ (2 : ℝ) ^ s.e * s.d := by
    have : 2 * l1 R.2 ≤ 2 ^ s.e * s.d := by simpa [Nat.mul_eq, Nat.pow_eq] using hR
    exact_mod_cast this
  have hd' : (1 : ℝ) ≤ s.d := by exact_mod_cast hd
  have hre : -(l1 R.2 : ℝ) ≤ (ev R.2 (zc x) / zc x ^ R.1).re :=
    neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hRn)
  rw [hG, Complex.add_re, Complex.ofReal_re]
  have hn := Complex.normSq_nonneg (ev s.H (zc x))
  have h2e : (0 : ℝ) < 2 ^ s.e := by positivity
  nlinarith
def fval (f : SquareWitness) (x : ℝ) : ℝ := (f.d : ℝ) + Complex.normSq (ev f.H (zc x))
lemma ev_fpoly_zc (f : SquareWitness) (x : ℝ) :
    ev (fpoly f.d f.H) (zc x) / zc x ^ (Nat.sub f.H.length 1) = ((fval f x : ℝ) : ℂ) := by
  rw [ev_fpoly _ _ _ (zc_conj x), Nat.sub_eq, fval]
  have : zc x ^ (f.H.length - 1) ≠ 0 := pow_ne_zero _ (zc_ne x)
  field_simp
  push_cast; ring
lemma fval_pos (f : SquareWitness) (h : 1 ≤ f.d) (x : ℝ) : 0 < fval f x := by
  have : (1 : ℝ) ≤ f.d := by exact_mod_cast h
  have := Complex.normSq_nonneg (ev f.H (zc x))
  unfold fval; linarith
lemma fval_periodic (f : SquareWitness) : Function.Periodic (fval f) 1 := by
  intro x; simp [fval, zc_add_one]
lemma fval_continuous (f : SquareWitness) : Continuous (fval f) := by
  unfold fval
  exact continuous_const.add (Complex.continuous_normSq.comp ((continuous_ev f.H).comp continuous_zc))
lemma prod_value (tx ty : Z2) (fb : SquareWitness) (u : ℝ) :
    ev (nconv (epoly tx ty) (fpoly fb.d fb.H)) (zc u) / zc u ^ (Nat.add NN (Nat.sub fb.H.length 1)) =
      ((((DD : ℝ) ^ 2 * eplus tx ty u) * fval fb u : ℝ) : ℂ) := by
  have h2 : zc u ^ (Nat.sub fb.H.length 1) ≠ 0 := pow_ne_zero _ (zc_ne u)
  have hF : ev (fpoly fb.d fb.H) (zc u) = ((fval fb u : ℝ) : ℂ) * zc u ^ (Nat.sub fb.H.length 1) := by
    rw [← ev_fpoly_zc fb u]; field_simp
  rw [ev_nconv, Nat.add_eq, pow_add, hF, ev_epoly]
  have h1 : zc u ^ 20 ≠ 0 := pow_ne_zero _ (zc_ne u)
  have h0 := zc_ne u
  simp only [NN]
  field_simp
  push_cast; ring
lemma transferSqFactor (m d a z e f g r : ℝ) :
    m * (d * d) * a - z * ((d ^ 2 * e * f + d ^ 2 * g * r) / 2) =
      d ^ 2 * (m * a - z * ((e * f + g * r) / 2)) := by ring

set_option maxHeartbeats 2000000 in
lemma transfer_bound (mn : ℕ) (fa fb : SquareWitness) (tx ty : Z2) (s : Sos) (ht : tauOK tx ty = true)
    (hb : 1 ≤ fb.d) (hG : sosOK (gpolyOf mn fa tx ty fb) s = true) (y : ℝ) :
    transfer (zR tx / 1024) (zR ty / 1024) (fval fb) y ≤ ((mn : ℝ) / 2 ^ 40) * fval fa y := by
  have hpos := sosOK_sound _ _ hG y
  set M := Nat.add NN (Nat.sub fb.H.length 1)
  set P := nconv (epoly tx ty) (fpoly fb.d fb.H)
  have hL : lprod tx ty fb = halve M P := rfl
  have hhalf := halve_spec M P (zc (y / 2)) (zc_ne _)
  rw [← zc_half, zc_sq, prod_value, prod_value] at hhalf
  have hGv : ev (gpolyOf mn fa tx ty fb).2 (zc y) / zc y ^ (gpolyOf mn fa tx ty fb).1 =
      ((mn : ℂ) * ((DD : ℂ) * DD)) * ((fval fa y : ℝ) : ℂ) -
        (TWO40 : ℂ) * (ev (halve M P).2 (zc y) / zc y ^ (halve M P).1) := by
    unfold gpolyOf
    rw [ev_subOff _ _ _ _ _ (zc_ne y), ev_lnsmul, ev_lnsmul, ← hL, mul_div_assoc, mul_div_assoc,
      ev_fpoly_zc]
    simp only [Nat.mul_eq]; push_cast; ring
  rw [hGv] at hpos
  have hre : (ev (halve M P).2 (zc y) / zc y ^ (halve M P).1).re =
      ((DD : ℝ) ^ 2 * eplus tx ty (y / 2) * fval fb (y / 2) +
        (DD : ℝ) ^ 2 * eplus tx ty (y / 2 + 1 / 2) * fval fb (y / 2 + 1 / 2)) / 2 := by
    have := congrArg Complex.re hhalf
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re] at this
    norm_num at this
    linarith
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero, zero_mul] at hpos
  rw [hre] at hpos
  have hT : (TWO40 : ℝ) = 2 ^ 40 := by simp [TWO40]; norm_num
  rw [hT] at hpos
  have e1 := tilt_le_eplus tx ty ht (y / 2)
  have e2 := tilt_le_eplus tx ty ht (y / 2 + 1 / 2)
  have p1 := fval_pos fb hb (y / 2)
  have p2 := fval_pos fb hb (y / 2 + 1 / 2)
  unfold transfer
  have k1 : tilt (zR tx / 1024) (zR ty / 1024) (y / 2) * fval fb (y / 2) ≤
      eplus tx ty (y / 2) * fval fb (y / 2) := mul_le_mul_of_nonneg_right e1 p1.le
  have k2 : tilt (zR tx / 1024) (zR ty / 1024) (y / 2 + 1 / 2) * fval fb (y / 2 + 1 / 2) ≤
      eplus tx ty (y / 2 + 1 / 2) * fval fb (y / 2 + 1 / 2) := mul_le_mul_of_nonneg_right e2 p2.le
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 40)]
  rw [transferSqFactor] at hpos
  have hD := DD_pos
  have hD2 : (0 : ℝ) < (DD : ℝ) ^ 2 := by positivity
  rw [mul_pos_iff_of_pos_left hD2, sub_pos] at hpos
  rw [mul_comm _ ((2 : ℝ) ^ 40)]
  exact (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add k1 k2) (by norm_num : (0 : ℝ) ≤ 2))
    (by positivity : (0 : ℝ) ≤ 2 ^ 40)).trans hpos.le
lemma nsum_append (a b : List ℕ) : nsum (a ++ b) = nsum a + nsum b := by
  induction a with
  | nil => simp [nsum]
  | cons x a ih => simp [nsum, ih, Nat.add_assoc]
lemma nsum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((nsum ((List.range n).map f) : ℕ) : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [nsum]
  | succ n ih =>
    rw [List.range_succ, List.map_append, nsum_append, Nat.cast_add, ih, Finset.sum_range_succ]
    simp [nsum]
lemma lterm_div (bn bd i : ℕ) (hbd : 1 ≤ bd) (hi : i ≤ 31) :
    (lterm bn bd i : ℝ) / (lden bd : ℝ) = (2 * (bn : ℝ) / bd) ^ i / (Nat.factorial i : ℝ) := by
  have hd : (Nat.factorial i) ∣ (Nat.factorial 31) := Nat.factorial_dvd_factorial hi
  have hf : (Nat.factorial i : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hf31 : (Nat.factorial 31 : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero 31
  have hb : (bd : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ bd := by exact_mod_cast hbd
                               positivity
  have hp : (bd : ℝ) ^ 31 = (bd : ℝ) ^ (31 - i) * (bd : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  simp only [lterm, lden, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, fact_eq, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [show (Nat.factorial 31).div (Nat.factorial i) = Nat.factorial 31 / Nat.factorial i from rfl,
    Nat.cast_div hd hf, hp, div_pow]
  field_simp
lemma lnum_le (bn bd : ℕ) (hbd : 1 ≤ bd) :
    (lnum bn bd : ℝ) / (lden bd : ℝ) ≤ Real.exp (2 * (bn : ℝ) / bd) := by
  have hb : (0 : ℝ) ≤ 2 * (bn : ℝ) / bd := by positivity
  rw [lnum, nsum_map_range, Finset.sum_div]
  calc ∑ i ∈ range KX, (lterm bn bd i : ℝ) / (lden bd : ℝ)
      = ∑ i ∈ range 32, (2 * (bn : ℝ) / bd) ^ i / (Nat.factorial i : ℝ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have : i ≤ 31 := by simp at hi; omega
        exact lterm_div bn bd i hbd this
    _ ≤ _ := Real.sum_le_exp_of_nonneg hb 32
lemma lden_pos (bd : ℕ) (hbd : 1 ≤ bd) : (0 : ℝ) < (lden bd : ℝ) := by
  simp only [lden, Nat.mul_eq, Nat.pow_eq, fact_eq, Nat.cast_mul, Nat.cast_pow]
  have : (1 : ℝ) ≤ bd := by exact_mod_cast hbd
  have := Nat.factorial_pos 31
  positivity
set_option maxRecDepth 100000 in
lemma logRatioPow {a b c n d z : ℝ} (k : ℕ) (hc : 0 < c) (hd : 0 < d)
    (h : (a * b) ^ k * z * d ^ k ≤ n ^ k * c ^ (2 * k)) :
    (a / c * (b / c)) ^ k * z ≤ (n / d) ^ k := by
  rw [div_pow n d k, div_mul_div_comm, div_pow, div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (pow_pos (mul_pos hc hc) k) (pow_pos hd k)).mpr
  rw [pow_mul c 2 k, pow_two] at h
  exact h

set_option maxRecDepth 100000 in
lemma log_bound (m1 m2 bn bd : ℕ) (h1 : 1 ≤ m1) (h2 : 1 ≤ m2) (hbd : 1 ≤ bd)
    (h : logOK m1 m2 bn bd = true) :
    Real.log ((m1 : ℝ) / 2 ^ 40 * ((m2 : ℝ) / 2 ^ 40)) / 2 + Linnik.rate * Real.log 2 ≤ (bn : ℝ) / bd := by
  unfold logOK at h
  rw [Nat.ble_eq] at h
  simp only [Nat.mul_eq, Nat.pow_eq] at h
  have hR := (Nat.cast_le (α := ℝ)).2 h
  push_cast at hR
  have hc : (2 : ℝ) ^ 8000 = ((2 : ℝ) ^ 40) ^ 200 := pow_mul (2 : ℝ) 40 200
  rw [hc] at hR
  have hl := lden_pos bd hbd
  have hm1 : (1 : ℝ) ≤ m1 := by exact_mod_cast h1
  have hm2 : (1 : ℝ) ≤ m2 := by exact_mod_cast h2
  have hLe := lnum_le bn bd hbd
  have hL0 : 0 ≤ (lnum bn bd : ℝ) / (lden bd : ℝ) := div_nonneg (Nat.cast_nonneg _) hl.le
  have hc0 : (0 : ℝ) < (2 : ℝ) ^ 40 := by positivity
  generalize (2 : ℝ) ^ 40 = c at hR hc0 ⊢
  have hX0 : 0 < (m1 : ℝ) / c * ((m2 : ℝ) / c) := by positivity
  have hXp : ((m1 : ℝ) / c * ((m2 : ℝ) / c)) ^ 100 * 2 ^ 67 ≤ ((lnum bn bd : ℝ) / (lden bd : ℝ)) ^ 100 := by
    have hz : (2 : ℝ) ^ 67 = 147573952589676412928 := by norm_num
    exact logRatioPow (a := (m1 : ℝ)) (b := (m2 : ℝ)) (c := c) (n := (lnum bn bd : ℝ))
      (d := (lden bd : ℝ)) (z := (2 : ℝ) ^ 67) 100 hc0 hl
      (by simpa only [hz] using hR)
  have hfin : ((m1 : ℝ) / c * ((m2 : ℝ) / c)) ^ 100 * 2 ^ 67 ≤ Real.exp (2 * (bn : ℝ) / bd) ^ 100 :=
    hXp.trans (pow_le_pow_left₀ hL0 hLe 100)
  have hlog := Real.log_le_log (by positivity) hfin
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, ← Real.exp_nat_mul,
    Real.log_exp] at hlog
  unfold Linnik.rate
  push_cast at hlog
  have e2 : 2 * (bn : ℝ) / bd = 2 * ((bn : ℝ) / bd) := by ring
  rw [e2] at hlog
  linarith
theorem cwcert_of_check (c : Cert) (hc : checkCert c = true) (h : HalfSpace)
    (h1 : h.a1 = zR c.t0 / 1024) (h2 : h.a2 = zR c.t1 / 1024) (h3 : h.a3 = zR c.t2 / 1024)
    (h4 : h.a4 = zR c.t3 / 1024) (hb : (c.bn : ℝ) / c.bd ≤ h.b) : CWCert h := by
  unfold checkCert at hc
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht1, ht2⟩, hf1⟩, hf2⟩, hm1⟩, hm2⟩, hbd⟩, hg1⟩, hg2⟩, hlog⟩ := hc
  have hm1' : (1 : ℝ) ≤ c.m1 := by exact_mod_cast hm1
  have hm2' : (1 : ℝ) ≤ c.m2 := by exact_mod_cast hm2
  refine ⟨fval c.f1, fval c.f2, (c.m1 : ℝ) / 2 ^ 40, (c.m2 : ℝ) / 2 ^ 40, fval_continuous _,
    fval_continuous _, fval_periodic _, fval_periodic _, fval_pos _ hf1, fval_pos _ hf2,
    by positivity, by positivity, ?_, ?_, ?_⟩
  · intro y
    rw [h1, h2]
    exact transfer_bound c.m1 c.f1 c.f2 c.t0 c.t1 c.g1 ht1 hf2 hg1 y
  · intro y
    rw [h3, h4]
    exact transfer_bound c.m2 c.f2 c.f1 c.t2 c.t3 c.g2 ht2 hf1 hg2 y
  · exact (log_bound c.m1 c.m2 c.bn c.bd hm1 hm2 hbd hlog).trans hb
def conjH (h : HalfSpace) : HalfSpace := ⟨h.a1, -h.a2, h.a3, -h.a4, h.b⟩
lemma tilt_neg (a b x : ℝ) : tilt a (-b) x = tilt a b (-x) := by
  unfold tilt
  rw [mul_neg, Real.cos_neg, Real.sin_neg]
  ring_nf
lemma tilt_add_one (a b x : ℝ) : tilt a b (x + 1) = tilt a b x := by
  unfold tilt
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi,
    Real.sin_add_two_pi]
lemma transfer_conj (a b : ℝ) (f : ℝ → ℝ) (hf : Function.Periodic f 1) (y : ℝ) :
    transfer a (-b) (fun x => f (-x)) y = transfer a b f (-y) := by
  unfold transfer
  have e : -y / 2 + 1 / 2 = -(y / 2 + 1 / 2) + 1 := by ring
  rw [tilt_neg, tilt_neg, e, tilt_add_one, hf, neg_div]
theorem cwcert_conj (h : HalfSpace) (hh : CWCert h) : CWCert (conjH h) := by
  obtain ⟨f₁, f₂, μ₁, μ₂, c1, c2, p1, p2, q1, q2, m1, m2, i1, i2, hl⟩ := hh
  refine ⟨fun x => f₁ (-x), fun x => f₂ (-x), μ₁, μ₂, c1.comp continuous_neg, c2.comp continuous_neg,
    ?_, ?_, fun x => q1 _, fun x => q2 _, m1, m2, ?_, ?_, hl⟩
  · intro x; simp only; rw [neg_add, ← sub_eq_add_neg, p1.sub_eq]
  · intro x; simp only; rw [neg_add, ← sub_eq_add_neg, p2.sub_eq]
  · intro y; simp only [conjH]; rw [transfer_conj _ _ _ p2]; exact i1 _
  · intro y; simp only [conjH]; rw [transfer_conj _ _ _ p1]; exact i2 _
theorem cwcert_swap (h : HalfSpace) (hh : CWCert h) : CWCert h.swap := by
  obtain ⟨f₁, f₂, μ₁, μ₂, c1, c2, p1, p2, q1, q2, m1, m2, i1, i2, hl⟩ := hh
  refine ⟨f₂, f₁, μ₂, μ₁, c2, c1, p2, p1, q2, q1, m2, m1, i2, i1, ?_⟩
  simpa [HalfSpace.swap, mul_comm] using hl
def certHS (c : Cert) : HalfSpace :=
  ⟨zR c.t0 / 1024, zR c.t1 / 1024, zR c.t2 / 1024, zR c.t3 / 1024, (c.bn : ℝ) / c.bd⟩
def allCerts : List Cert :=
  Check01.certs ++ Check02.certs ++ Check03.certs ++ Check04.certs ++ Check05.certs ++
    Check06.certs ++ Check07.certs ++ Check08.certs
theorem allCerts_ok : allOK allCerts = true :=
  allOK_append (allOK_append (allOK_append (allOK_append (allOK_append (allOK_append
    (allOK_append Check01.ok Check02.ok) Check03.ok) Check04.ok) Check05.ok) Check06.ok) Check07.ok)
    Check08.ok
theorem cwcert_certHS (c : Cert) (hc : c ∈ allCerts) : CWCert (certHS c) := by
  have h := allCerts_ok
  simp only [allOK, List.all_eq_true] at h
  exact cwcert_of_check c (h c hc) (certHS c) rfl rfl rfl rfl le_rfl
def orbitHS (h : HalfSpace) : List HalfSpace := [h, conjH h, h.swap, (conjH h).swap]
theorem cwcert_orbit (h : HalfSpace) (hh : CWCert h) : ∀ g ∈ orbitHS h, CWCert g := by
  intro g hg
  simp only [orbitHS, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact hh
  · exact cwcert_conj _ hh
  · exact cwcert_swap _ hh
  · exact cwcert_swap _ (cwcert_conj _ hh)
theorem lk4_cw_of_orbits (F : List HalfSpace)
    (hF : ∀ g ∈ F, ∃ c ∈ allCerts, g ∈ orbitHS (certHS c)) : lk4_cw F := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := hF g hg
  exact cwcert_orbit _ (cwcert_certHS c hc) g hgc
def matchB (c : Cert) (f : BaseFacet) : Bool :=
  Nat.beq c.t0.p f.a1.p && Nat.beq c.t0.n f.a1.n && Nat.beq c.t1.p f.a2.p && Nat.beq c.t1.n f.a2.n &&
  Nat.beq c.t2.p f.a3.p && Nat.beq c.t2.n f.a3.n && Nat.beq c.t3.p f.a4.p && Nat.beq c.t3.n f.a4.n &&
  Nat.beq c.bn f.bn && Nat.beq c.bd 1000000000000000
def matchAll : List Cert → List BaseFacet → Bool
  | [], [] => true
  | c :: l, f :: m => matchB c f && matchAll l m
  | _, _ => false
theorem matchAll_mem : ∀ (l : List Cert) (m : List BaseFacet), matchAll l m = true →
    ∀ f ∈ m, ∃ c ∈ l, matchB c f = true
  | [], [], _, f, hf => by simp at hf
  | c :: l, f' :: m, h, f, hf => by
    simp only [matchAll, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨c, List.mem_cons_self .., h.1⟩
    · obtain ⟨c', hc', h'⟩ := matchAll_mem l m h.2 f hf
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩
  | [], _ :: _, h, _, _ => by simp [matchAll] at h
  | _ :: _, [], h, _, _ => by simp [matchAll] at h
theorem certHS_of_match (c : Cert) (f : BaseFacet) (h : matchB c f = true) : certHS c = f.toHS := by
  simp only [matchB, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  simp only [certHS, BaseFacet.toHS, zR, MCore.Z2.val, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  norm_num
set_option maxRecDepth 100000 in
theorem matchAll_ok : matchAll allCerts baseFacets = true := by decide +kernel
lemma orbit_toHS (f : BaseFacet) : ∀ g ∈ f.orbit, g.toHS ∈ orbitHS f.toHS := by
  intro g hg
  simp only [BaseFacet.orbit, List.mem_cons, List.not_mem_nil, or_false] at hg
  simp only [orbitHS, List.mem_cons, List.not_mem_nil, or_false]
  rcases hg with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (toHS_conj f))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · refine Or.inr (Or.inr (Or.inr ?_))
    show f.conj.toHS.swap = (conjH f.toHS).swap
    rw [toHS_conj]; rfl
theorem lk4_cw_of : lk4_cw facets := by
  apply lk4_cw_of_orbits
  intro h hh
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hh
  obtain ⟨f, hf, hgf⟩ := mem_facetsB.1 hg
  obtain ⟨c, hc, hm⟩ := matchAll_mem _ _ matchAll_ok f hf
  exact ⟨c, hc, by rw [certHS_of_match c f hm]; exact orbit_toHS f g hgf⟩
end
end Goldbach.Linnik4.CW
end

section
namespace Goldbach.Linnik4
open MCore Complex
open scoped ComplexConjugate
set_option maxRecDepth 100000 in
def rootBox : Nat → MCore.Box
  | 0 => ⟨16777216, 33554432, 0, 33554432, 0, 33554432, 0, 16777216⟩
  | 1 => ⟨0, 33554432, 0, 33554432, 0, 33554432, 0, 16777216⟩
  | _ => ⟨0, 33554432, 16777216, 33554432, 0, 33554432, 0, 16777216⟩
set_option maxRecDepth 100000 in
def FacesGood : Prop :=
  Good desK4 chkLit 0 true (rootBox 0) ∧ Good desK4 chkLit 0 false (rootBox 0) ∧
  Good desK4 chkLit 1 true (rootBox 1) ∧ Good desK4 chkLit 2 true (rootBox 2) ∧
  Good desK4 chkLit 2 false (rootBox 2) ∧ Good desK4 chkLit 3 true (rootBox 3) ∧
  Good desK4 chkLit 3 false (rootBox 3)
set_option maxRecDepth 100000 in
def refsOf (L : List (List (MCore.Tree × MCore.Box))) : List MCore.Box := L.flatMap (fun l => l.map Prod.snd)
set_option maxRecDepth 100000 in
lemma refs_good {P : MCore.Box → Prop} {L : List (List (MCore.Tree × MCore.Box))} (h : ∀ l ∈ L, ∀ it ∈ l, P it.2) :
    ∀ b ∈ refsOf L, P b := by
  intro b hb
  simp only [refsOf, List.mem_flatMap, List.mem_map] at hb
  obtain ⟨l, hl, it, hit, rfl⟩ := hb
  exact h l hl it hit
set_option maxRecDepth 100000 in
lemma fm_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (h1 : P a) (h2 : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := List.forall_mem_cons.2 ⟨h1, h2⟩
set_option maxRecDepth 100000 in
lemma fm_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by simp
noncomputable section
set_option maxRecDepth 100000 in
lemma Mono.eval_conj (m : Mono) (p : ℂ × ℂ) : m.eval (conj p.1, conj p.2) = conj (m.eval p) := by
  simp [Mono.eval, map_mul, map_pow]
set_option maxRecDepth 100000 in
lemma symbol_conj (D : Design) (p : ℂ × ℂ) : symbol D (conj p.1, conj p.2) = conj (symbol D p) := by
  induction D with
  | nil => simp [symbol]
  | cons mc D ih =>
    simp only [symbol, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Mono.eval_conj, map_add, map_mul, Complex.conj_ofReal]
set_option maxRecDepth 100000 in
lemma majorant_conj (p : ℂ × ℂ) : majorant (conj p.1, conj p.2) = majorant p := by
  unfold majorant
  have : (conj p.1 * conj (conj p.2)).re = (p.1 * conj p.2).re := by
    simp only [Complex.conj_conj, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  simp only [Complex.norm_conj] at *
  rw [this]
set_option maxRecDepth 100000 in
lemma region_conj {p : ℂ × ℂ} {c : ℝ} (hp : p ∈ region2 facets c) : (conj p.1, conj p.2) ∈ region2 facets c := by
  intro h hh
  have := hp (hconj h) (facets_conj h hh)
  have e : h.eval (conj p.1, conj p.2) = (hconj h).eval p := by
    simp [HalfSpace.eval, hconj]
  rw [e]; simpa [hconj] using this
set_option maxRecDepth 100000 in
lemma symbol_zero : symbol designK4 (0, 0) = 0 := by
  simp [symbol, designK4, Mono.eval]
set_option maxRecDepth 100000 in
lemma qval_id (W D : ℂ) (s : ℝ) :
    ((s ^ 2 : ℝ) : ℂ) * qval desK4 ((Uc : ℂ) * W) ((Uc : ℂ) * D) (Uc * s) =
      ((1600000000000 * Uc ^ 6 : ℝ) : ℂ) * symbol designK4 (((s : ℂ) * W + s * D) / 2, ((s : ℂ) * W - s * D) / 2) := by
  simp only [qval, symbol, designK4, Mono.eval, desK4, Z2.val, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, map_mul, map_div₀, map_add, map_sub, Complex.conj_ofReal, map_ofNat, U4, U2, Uc]
  push_cast
  ring
set_option maxRecDepth 100000 in
lemma norm_sq_mul_ofReal (a : ℝ) (W : ℂ) : ‖(a : ℂ) * W‖ ^ 2 = a ^ 2 * (W.re ^ 2 + W.im ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
set_option maxRecDepth 100000 in
lemma pval_id (W D : ℂ) (s : ℝ) :
    s ^ 2 * pval desK4 ((Uc : ℂ) * W) ((Uc : ℂ) * D) =
      1600000000000 * Uc ^ 6 * ((1 - slack4) * majorant (((s : ℂ) * W + s * D) / 2, ((s : ℂ) * W - s * D) / 2)) := by
  simp only [pval, majorant, norm_sq_mul_ofReal]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, desK4, majA, majB, slack4, U4, Uc]
  push_cast
  ring
set_option maxRecDepth 100000 in
lemma inI_of_abs {y : ℝ} (h : |y| ≤ 1) : inI 0 33554432 y := by
  rw [abs_le] at h
  constructor <;> push_cast <;> linarith [h.1, h.2]
set_option maxRecDepth 100000 in
lemma cube_good (hF : FacesGood) (z : Pt) (h0 : |z.y0| ≤ 1) (h1 : 0 ≤ z.y1) (h1' : z.y1 ≤ 1) (h2 : |z.y2| ≤ 1)
    (h3 : |z.y3| ≤ 1) (hface : |z.y0| = 1 ∨ z.y1 = 1 ∨ |z.y2| = 1 ∨ |z.y3| = 1) (hs0 : 0 ≤ z.s) (hs1 : z.s ≤ 1)
    (hsat : ∀ f ∈ chkLit, sat f z) :
    z.s < 1 ∧ ‖qval desK4 (vW z) (vD z) (vS z)‖ ≤ pval desK4 (vW z) (vD z) := by
  obtain ⟨g00, g01, g1, g20, g21, g30, g31⟩ := hF
  have i0 := inI_of_abs h0
  have i1 : inI 16777216 33554432 z.y1 := by constructor <;> push_cast <;> linarith
  have i2 := inI_of_abs h2
  have i3 := inI_of_abs h3
  have is : inS 0 16777216 z.s := by constructor <;> push_cast <;> linarith
  rcases hface with h | h | h | h
  · rcases (abs_eq (zero_le_one)).1 h with h | h
    · exact g00 z ⟨i1, i2, i3, by simp [fixc, sgv, h], is⟩ hsat
    · exact g01 z ⟨i1, i2, i3, by simp [fixc, sgv, h], is⟩ hsat
  · exact g1 z ⟨i0, i2, i3, by simp [fixc, sgv, h], is⟩ hsat
  · rcases (abs_eq (zero_le_one)).1 h with h | h
    · exact g20 z ⟨i0, i1, i3, by simp [fixc, sgv, h], is⟩ hsat
    · exact g21 z ⟨i0, i1, i3, by simp [fixc, sgv, h], is⟩ hsat
  · rcases (abs_eq (zero_le_one)).1 h with h | h
    · exact g30 z ⟨i0, i1, i2, by simp [fixc, sgv, h], is⟩ hsat
    · exact g31 z ⟨i0, i1, i2, by simp [fixc, sgv, h], is⟩ hsat
set_option maxRecDepth 100000 in
lemma chart_facets {p : ℂ × ℂ} (hp : p ∈ region2 facets (1 + dil)) :
    ∀ f ∈ chkLit, f.t0.val * (p.1 + p.2).re + f.t1.val * (p.1 + p.2).im + f.t2.val * (p.1 - p.2).re +
      f.t3.val * (p.1 - p.2).im ≤ (f.b : ℝ) / 536870912 := by
  intro f hf
  rw [← chkFacets_eq] at hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  rw [chk_eval]
  have := hp g.toHS (List.mem_map.2 ⟨g, hg, rfl⟩)
  linarith [chk_b g]
set_option maxRecDepth 100000 in
lemma chart_bound (hF : FacesGood) (p : ℂ × ℂ) (hp : p ∈ region2 facets (1 + dil))
    (him : 0 ≤ (p.1 + p.2).im) : ‖symbol designK4 p‖ ≤ (1 - slack4) * majorant p := by
  have hT := chart_facets hp
  generalize hX0 : (p.1 + p.2).re = X0 at hT
  generalize hX1 : (p.1 + p.2).im = X1 at hT him
  generalize hX2 : (p.1 - p.2).re = X2 at hT
  generalize hX3 : (p.1 - p.2).im = X3 at hT
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = max (max |X0| |X1|) (max |X2| |X3|) := ⟨_, rfl⟩
  have a0 : |X0| ≤ s := by rw [hs]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have a1 : |X1| ≤ s := by rw [hs]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have a2 : |X2| ≤ s := by rw [hs]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have a3 : |X3| ≤ s := by rw [hs]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hs0 : 0 ≤ s := (abs_nonneg _).trans a0
  by_cases hz : s = 0
  ·
    rw [hz] at a0 a1 a2 a3
    have z0 : X0 = 0 := abs_eq_zero.1 (le_antisymm a0 (abs_nonneg _))
    have z1 : X1 = 0 := abs_eq_zero.1 (le_antisymm a1 (abs_nonneg _))
    have z2 : X2 = 0 := abs_eq_zero.1 (le_antisymm a2 (abs_nonneg _))
    have z3 : X3 = 0 := abs_eq_zero.1 (le_antisymm a3 (abs_nonneg _))
    have w0 : p.1 + p.2 = 0 := Complex.ext (by rw [hX0, z0]; simp) (by rw [hX1, z1]; simp)
    have d0 : p.1 - p.2 = 0 := Complex.ext (by rw [hX2, z2]; simp) (by rw [hX3, z3]; simp)
    have hp0 : p = (0, 0) := by
      have e1 : p.1 = 0 := by linear_combination (w0 + d0) / 2
      have e2 : p.2 = 0 := by linear_combination (w0 - d0) / 2
      exact Prod.ext e1 e2
    rw [hp0, symbol_zero]
    simp [majorant]
  have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hz)
  have e1 : (s : ℂ) * ⟨X0 / s, X1 / s⟩ = p.1 + p.2 := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [mul_div_cancel₀ _ hz, ← hX0]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [mul_div_cancel₀ _ hz, ← hX1]
  have e2 : (s : ℂ) * ⟨X2 / s, X3 / s⟩ = p.1 - p.2 := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [mul_div_cancel₀ _ hz, ← hX2]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [mul_div_cancel₀ _ hz, ← hX3]
  have hpq : p = (((s : ℂ) * ⟨X0 / s, X1 / s⟩ + (s : ℂ) * ⟨X2 / s, X3 / s⟩) / 2,
      ((s : ℂ) * ⟨X0 / s, X1 / s⟩ - (s : ℂ) * ⟨X2 / s, X3 / s⟩) / 2) := by
    rw [e1, e2]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  have bnd : ∀ X : ℝ, |X| ≤ s → |X / s| ≤ 1 := fun X hX => by
    rw [abs_div, abs_of_pos hspos, div_le_one hspos]; exact hX
  have b1 : 0 ≤ X1 / s := div_nonneg him hspos.le
  have b1' : X1 / s ≤ 1 := (le_abs_self _).trans (bnd X1 a1)
  have hface : |X0 / s| = 1 ∨ X1 / s = 1 ∨ |X2 / s| = 1 ∨ |X3 / s| = 1 := by
    have one : ∀ X : ℝ, |X| = s → |X / s| = 1 := fun X hX => by
      rw [abs_div, abs_of_pos hspos, hX, div_self hz]
    rcases max_choice (max |X0| |X1|) (max |X2| |X3|) with h | h <;> rw [← hs] at h
    · rcases max_choice |X0| |X1| with h' | h' <;> rw [h'] at h
      · exact Or.inl (one X0 h.symm)
      · right; left
        rw [abs_of_nonneg him] at h
        rw [← h, div_self hz]
    · rcases max_choice |X2| |X3| with h' | h' <;> rw [h'] at h
      · exact Or.inr (Or.inr (Or.inl (one X2 h.symm)))
      · exact Or.inr (Or.inr (Or.inr (one X3 h.symm)))
  have hsat : ∀ σ : ℝ, 0 ≤ σ → σ ≤ s → ∀ f ∈ chkLit, sat f ⟨X0 / s, X1 / s, X2 / s, X3 / s, σ⟩ := by
    intro σ hσ0 hσs f hf
    have h := hT f hf
    unfold sat vS
    dsimp only
    have e : Uc * σ * (f.t0.val * (Uc * (X0 / s)) + f.t1.val * (Uc * (X1 / s)) + f.t2.val * (Uc * (X2 / s)) +
        f.t3.val * (Uc * (X3 / s))) =
        Uc ^ 2 * (σ / s * (f.t0.val * X0 + f.t1.val * X1 + f.t2.val * X2 + f.t3.val * X3)) := by
      field_simp
    rw [e]
    have hr0 : 0 ≤ σ / s := div_nonneg hσ0 hspos.le
    have hr1 : σ / s ≤ 1 := (div_le_one hspos).2 hσs
    have hB : (0 : ℝ) ≤ f.b := Nat.cast_nonneg _
    have hm : σ / s * (f.t0.val * X0 + f.t1.val * X1 + f.t2.val * X2 + f.t3.val * X3) ≤
        (f.b : ℝ) / 536870912 := by
      rcases le_total 0 (f.t0.val * X0 + f.t1.val * X1 + f.t2.val * X2 + f.t3.val * X3) with hT0 | hT0
      · nlinarith [mul_le_mul_of_nonneg_right hr1 hT0]
      · nlinarith [mul_nonneg hr0 (neg_nonneg.2 hT0)]
    simp only [Uc]
    nlinarith
  have hs1 : s < 1 := by
    by_contra hge
    have hge := not_lt.1 hge
    have := cube_good hF ⟨X0 / s, X1 / s, X2 / s, X3 / s, 1⟩ (bnd X0 a0) b1 b1' (bnd X2 a2) (bnd X3 a3) hface
      zero_le_one le_rfl (hsat 1 zero_le_one hge)
    exact absurd this.1 (lt_irrefl _)
  have hmain := (cube_good hF ⟨X0 / s, X1 / s, X2 / s, X3 / s, s⟩ (bnd X0 a0) b1 b1' (bnd X2 a2) (bnd X3 a3) hface
      hs0 hs1.le (hsat s hs0 le_rfl)).2
  have eW : vW ⟨X0 / s, X1 / s, X2 / s, X3 / s, s⟩ = (Uc : ℂ) * ⟨X0 / s, X1 / s⟩ := by
    apply Complex.ext <;> simp [vW]
  have eD : vD ⟨X0 / s, X1 / s, X2 / s, X3 / s, s⟩ = (Uc : ℂ) * ⟨X2 / s, X3 / s⟩ := by
    apply Complex.ext <;> simp [vD]
  have eS : vS ⟨X0 / s, X1 / s, X2 / s, X3 / s, s⟩ = Uc * s := rfl
  rw [eW, eD, eS] at hmain
  have hq := qval_id ⟨X0 / s, X1 / s⟩ ⟨X2 / s, X3 / s⟩ s
  have hpv := pval_id ⟨X0 / s, X1 / s⟩ ⟨X2 / s, X3 / s⟩ s
  rw [← hpq] at hq hpv
  have hc : (0 : ℝ) < 1600000000000 * Uc ^ 6 := by norm_num [Uc]
  have hn : (1600000000000 * Uc ^ 6) * ‖symbol designK4 p‖ =
      s ^ 2 * ‖qval desK4 ((Uc : ℂ) * ⟨X0 / s, X1 / s⟩) ((Uc : ℂ) * ⟨X2 / s, X3 / s⟩) (Uc * s)‖ := by
    have := congrArg (‖·‖) hq
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg s), abs_of_nonneg hc.le] at this
    linarith
  have : (1600000000000 * Uc ^ 6) * ‖symbol designK4 p‖ ≤
      (1600000000000 * Uc ^ 6) * ((1 - slack4) * majorant p) := by
    rw [hn, ← hpv]
    exact mul_le_mul_of_nonneg_left hmain (sq_nonneg s)
  exact le_of_mul_le_mul_left this hc
set_option maxRecDepth 100000 in
theorem lk4_majorant_of_faces (hF : FacesGood) : lk4_majorant facets := by
  intro p hp
  by_cases him : 0 ≤ (p.1 + p.2).im
  · exact chart_bound hF p hp him
  · have hc := region_conj hp
    have him' : 0 ≤ (conj p.1 + conj p.2).im := by
      simp only [Complex.add_im, Complex.conj_im]; simp only [Complex.add_im] at him; linarith
    have := chart_bound hF _ hc him'
    rwa [symbol_conj, Complex.norm_conj, majorant_conj] at this
end
end Goldbach.Linnik4
namespace Goldbach.Linnik4
open MCore
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def itemsF0 : List (List (MCore.Tree × MCore.Box)) :=
  [items_c000, items_c001, items_c002, items_c003, items_c004, items_c005, items_c006, items_c007, items_c008, items_c009, items_c010, items_c011, items_c012, items_c013]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem itemsF0_good : ∀ l ∈ itemsF0, ∀ it ∈ l, Good desK4 chkLit 0 true it.2 := by
  unfold itemsF0
  exact fm_cons good_c000 (fm_cons good_c001 (fm_cons good_c002 (fm_cons good_c003 (fm_cons good_c004 (fm_cons good_c005 (fm_cons good_c006 (fm_cons good_c007 (fm_cons good_c008 (fm_cons good_c009 (fm_cons good_c010 (fm_cons good_c011 (fm_cons good_c012 (fm_cons good_c013 fm_nil)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def facSk0 : List Facet :=
  [⟨⟨1495, 0⟩, ⟨7, 0⟩, ⟨51, 0⟩, ⟨111, 0⟩, 461993836173⟩,
   ⟨⟨1486, 0⟩, ⟨657, 0⟩, ⟨60, 0⟩, ⟨67, 0⟩, 484763318692⟩,
   ⟨⟨1449, 0⟩, ⟨1404, 0⟩, ⟨31, 0⟩, ⟨74, 0⟩, 555101769808⟩,
   ⟨⟨1497, 0⟩, ⟨6, 0⟩, ⟨207, 0⟩, ⟨0, 40⟩, 463590313966⟩,
   ⟨⟨1371, 0⟩, ⟨1991, 0⟩, ⟨167, 0⟩, ⟨63, 0⟩, 627378713084⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def skel0 : Tree :=
  (.split 0 (.split 1 (.split 1 (.split 2 (.split 2 (.ref 3) (.ref 5)) (.split 2 (.ref 2) (.ref 0))) (.split 2 (.split 2 (.ref 1) (.ref 17)) (.split 2 (.ref 20) (.ref 4)))) (.split 1 (.split 2 (.split 2 (.ref 6) (.clip 3 (.split 3 (.ref 29) (.split 0 (.ref 30) (.ref 31))))) (.split 2 (.clip 0 (.split 3 (.ref 32) (.split 0 (.ref 33) (.clip 1 (.split 3 (.ref 34) (.ref 35)))))) (.ref 8))) (.split 2 (.split 2 (.ref 7) (.ref 11)) (.split 2 (.ref 10) (.ref 9))))) (.split 1 (.split 1 (.split 2 (.split 2 (.ref 12) (.ref 15)) (.split 2 (.ref 14) (.ref 13))) (.split 2 (.split 2 (.ref 16) (.ref 26)) (.split 2 (.ref 28) (.ref 19)))) (.split 1 (.split 2 (.split 2 (.ref 18) (.ref 27)) (.split 2 (.clip 2 (.split 3 (.ref 36) (.split 0 (.split 3 (.ref 37) (.split 0 (.ref 38) (.ref 39))) (.clip 4 (.split 3 (.ref 40) (.split 0 (.ref 41) (.ref 42))))))) (.ref 21))) (.split 2 (.split 2 (.ref 22) (.ref 24)) (.split 2 (.ref 23) (.ref 25))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skel0_ok : check desK4 facSk0 0 true (refsOf itemsF0) skel0 (rootBox 0) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subSk0 : ∀ f ∈ facSk0, f ∈ chkLit := by
  have h : facSk0 = pickL chkLit 0 [1844, 5180, 5232, 5517, 5740] := by decide +kernel
  rw [h]; exact pickL_sub _ _ _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem good_root0 : Good desK4 chkLit 0 true (rootBox 0) :=
  check_sound desK4 facSk0 chkLit 0 true (refsOf itemsF0) subSk0 (refs_good itemsF0_good)
    skel0 (rootBox 0) skel0_ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def itemsF1 : List (List (MCore.Tree × MCore.Box)) :=
  [items_c014, items_c015, items_c016, items_c017, items_c018, items_c019, items_c020, items_c021]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem itemsF1_good : ∀ l ∈ itemsF1, ∀ it ∈ l, Good desK4 chkLit 0 false it.2 := by
  unfold itemsF1
  exact fm_cons good_c014 (fm_cons good_c015 (fm_cons good_c016 (fm_cons good_c017 (fm_cons good_c018 (fm_cons good_c019 (fm_cons good_c020 (fm_cons good_c021 fm_nil)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def facSk1 : List Facet :=
  []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def skel1 : Tree :=
  (.split 0 (.split 1 (.split 1 (.split 2 (.split 2 (.ref 6) (.ref 0)) (.split 2 (.ref 1) (.ref 4))) (.split 2 (.split 2 (.ref 2) (.ref 5)) (.split 2 (.ref 3) (.ref 10)))) (.split 1 (.split 2 (.split 2 (.ref 8) (.ref 7)) (.split 2 (.ref 9) (.ref 11))) (.split 2 (.split 2 (.ref 13) (.ref 14)) (.split 2 (.ref 15) (.ref 12))))) (.split 1 (.split 1 (.split 2 (.split 2 (.ref 18) (.ref 19)) (.split 2 (.ref 17) (.ref 16))) (.split 2 (.split 2 (.ref 21) (.ref 29)) (.split 2 (.ref 23) (.ref 26)))) (.split 1 (.split 2 (.split 2 (.ref 22) (.ref 20)) (.split 2 (.ref 24) (.ref 28))) (.split 2 (.split 2 (.ref 30) (.ref 27)) (.split 2 (.ref 25) (.ref 31))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skel1_ok : check desK4 facSk1 0 false (refsOf itemsF1) skel1 (rootBox 0) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subSk1 : ∀ f ∈ facSk1, f ∈ chkLit := by
  have h : facSk1 = pickL chkLit 0 [] := by decide +kernel
  rw [h]; exact pickL_sub _ _ _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem good_root1 : Good desK4 chkLit 0 false (rootBox 0) :=
  check_sound desK4 facSk1 chkLit 0 false (refsOf itemsF1) subSk1 (refs_good itemsF1_good)
    skel1 (rootBox 0) skel1_ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def itemsF2 : List (List (MCore.Tree × MCore.Box)) :=
  [items_c022, items_c023, items_c024, items_c025, items_c026, items_c027, items_c028, items_c029, items_c030, items_c031, items_c032, items_c033, items_c034, items_c035, items_c036, items_c037, items_c038, items_c039, items_c040, items_c041, items_c042, items_c043, items_c044, items_c045, items_c046, items_c047, items_c048, items_c049, items_c050, items_c051, items_c052, items_c053, items_c054, items_c055, items_c056, items_c057, items_c058]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem itemsF2_good : ∀ l ∈ itemsF2, ∀ it ∈ l, Good desK4 chkLit 1 true it.2 := by
  unfold itemsF2
  exact fm_cons good_c022 (fm_cons good_c023 (fm_cons good_c024 (fm_cons good_c025 (fm_cons good_c026 (fm_cons good_c027 (fm_cons good_c028 (fm_cons good_c029 (fm_cons good_c030 (fm_cons good_c031 (fm_cons good_c032 (fm_cons good_c033 (fm_cons good_c034 (fm_cons good_c035 (fm_cons good_c036 (fm_cons good_c037 (fm_cons good_c038 (fm_cons good_c039 (fm_cons good_c040 (fm_cons good_c041 (fm_cons good_c042 (fm_cons good_c043 (fm_cons good_c044 (fm_cons good_c045 (fm_cons good_c046 (fm_cons good_c047 (fm_cons good_c048 (fm_cons good_c049 (fm_cons good_c050 (fm_cons good_c051 (fm_cons good_c052 (fm_cons good_c053 (fm_cons good_c054 (fm_cons good_c055 (fm_cons good_c056 (fm_cons good_c057 (fm_cons good_c058 fm_nil))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def facSk2 : List Facet :=
  [⟨⟨0, 380⟩, ⟨3269, 0⟩, ⟨204, 0⟩, ⟨829, 0⟩, 751369943887⟩,
   ⟨⟨697, 0⟩, ⟨3272, 0⟩, ⟨219, 0⟩, ⟨120, 0⟩, 773270868066⟩,
   ⟨⟨0, 1548⟩, ⟨3741, 0⟩, ⟨16, 0⟩, ⟨13, 0⟩, 830266800149⟩,
   ⟨⟨1082, 0⟩, ⟨2818, 0⟩, ⟨148, 0⟩, ⟨114, 0⟩, 727778753046⟩,
   ⟨⟨312, 0⟩, ⟨3608, 0⟩, ⟨28, 0⟩, ⟨0, 24⟩, 808238492389⟩,
   ⟨⟨0, 166⟩, ⟨3678, 0⟩, ⟨172, 0⟩, ⟨280, 0⟩, 805866566952⟩,
   ⟨⟨152, 0⟩, ⟨3618, 0⟩, ⟨0, 20⟩, ⟨436, 0⟩, 806915582463⟩,
   ⟨⟨0, 523⟩, ⟨3850, 0⟩, ⟨45, 0⟩, ⟨0, 24⟩, 828688825075⟩,
   ⟨⟨0, 542⟩, ⟨3853, 0⟩, ⟨0, 104⟩, ⟨59, 0⟩, 829329355398⟩,
   ⟨⟨0, 1119⟩, ⟨3834, 0⟩, ⟨99, 0⟩, ⟨0, 24⟩, 831538163477⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def skel2 : Tree :=
  (.split 0 (.split 0 (.split 1 (.split 1 (.split 2 (.split 2 (.ref 1) (.ref 5)) (.split 2 (.ref 2) (.ref 0))) (.split 2 (.split 2 (.ref 4) (.ref 10)) (.split 2 (.ref 14) (.ref 6)))) (.split 1 (.split 2 (.split 2 (.ref 3) (.ref 8)) (.split 2 (.ref 16) (.ref 25))) (.split 2 (.split 2 (.ref 7) (.ref 9)) (.split 2 (.ref 11) (.ref 12))))) (.split 1 (.split 1 (.split 2 (.split 2 (.ref 13) (.ref 20)) (.split 2 (.ref 18) (.ref 15))) (.split 2 (.split 2 (.ref 17) (.ref 23)) (.split 2 (.clip 8 (.split 3 (.ref 36) (.split 0 (.ref 37) (.ref 38)))) (.ref 21)))) (.split 1 (.split 2 (.split 2 (.ref 19) (.ref 27)) (.split 2 (.clip 7 (.split 3 (.ref 65) (.split 0 (.clip 2 (.split 0 (.ref 66) (.ref 67))) (.split 3 (.ref 68) (.split 0 (.clip 9 (.split 3 (.ref 69) (.split 0 (.ref 70) (.ref 71)))) (.split 3 (.ref 72) (.split 0 (.ref 73) (.ref 74)))))))) (.clip 0 (.split 3 (.ref 50) (.split 0 (.ref 51) (.ref 52)))))) (.split 2 (.split 2 (.ref 22) (.ref 24)) (.split 2 (.ref 26) (.ref 33)))))) (.split 0 (.split 1 (.split 1 (.split 2 (.split 2 (.ref 28) (.ref 29)) (.split 2 (.ref 31) (.ref 30))) (.split 2 (.split 2 (.ref 32) (.ref 39)) (.split 2 (.ref 54) (.ref 34)))) (.split 1 (.split 2 (.split 2 (.ref 35) (.ref 41)) (.split 2 (.clip 6 (.split 3 (.ref 75) (.split 0 (.clip 5 (.split 3 (.ref 76) (.split 0 (.ref 77) (.split 3 (.ref 78) (.split 0 (.ref 79) (.ref 80)))))) (.clip 4 (.split 3 (.ref 81) (.split 0 (.split 3 (.ref 82) (.split 0 (.ref 83) (.ref 84))) (.ref 85))))))) (.ref 44))) (.split 2 (.split 2 (.ref 40) (.ref 42)) (.split 2 (.ref 43) (.ref 47))))) (.split 1 (.split 1 (.split 2 (.split 2 (.ref 46) (.ref 45)) (.split 2 (.ref 48) (.ref 49))) (.split 2 (.split 2 (.ref 53) (.ref 59)) (.split 2 (.ref 64) (.ref 55)))) (.split 1 (.split 2 (.split 2 (.ref 56) (.ref 63)) (.split 2 (.clip 1 (.split 3 (.ref 86) (.split 0 (.split 3 (.ref 87) (.split 0 (.ref 88) (.ref 89))) (.clip 3 (.split 3 (.ref 90) (.split 0 (.split 3 (.ref 91) (.split 0 (.ref 92) (.ref 93))) (.ref 94))))))) (.ref 58))) (.split 2 (.split 2 (.ref 57) (.ref 60)) (.split 2 (.ref 61) (.ref 62)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skel2_ok : check desK4 facSk2 1 true (refsOf itemsF2) skel2 (rootBox 1) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subSk2 : ∀ f ∈ facSk2, f ∈ chkLit := by
  have h : facSk2 = pickL chkLit 0 [510, 587, 1320, 1539, 1956, 4480, 4896, 5522, 5588, 5710] := by decide +kernel
  rw [h]; exact pickL_sub _ _ _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem good_root2 : Good desK4 chkLit 1 true (rootBox 1) :=
  check_sound desK4 facSk2 chkLit 1 true (refsOf itemsF2) subSk2 (refs_good itemsF2_good)
    skel2 (rootBox 1) skel2_ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def itemsF3 : List (List (MCore.Tree × MCore.Box)) :=
  [items_c059, items_c060, items_c061, items_c062, items_c063, items_c064, items_c065, items_c066, items_c067, items_c068, items_c069, items_c070, items_c071, items_c072, items_c073, items_c074, items_c075, items_c076, items_c077, items_c078, items_c079, items_c080, items_c081, items_c082, items_c083, items_c084, items_c085, items_c086, items_c087, items_c088, items_c089, items_c090, items_c091, items_c092, items_c093, items_c094, items_c095, items_c096, items_c097, items_c098, items_c099, items_c100, items_c101, items_c102, items_c103, items_c104, items_c105, items_c106, items_c107, items_c108, items_c109, items_c110, items_c111, items_c112, items_c113, items_c114, items_c115, items_c116, items_c117, items_c118, items_c119, items_c120, items_c121, items_c122, items_c123, items_c124]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem itemsF3_good : ∀ l ∈ itemsF3, ∀ it ∈ l, Good desK4 chkLit 2 true it.2 := by
  unfold itemsF3
  exact fm_cons good_c059 (fm_cons good_c060 (fm_cons good_c061 (fm_cons good_c062 (fm_cons good_c063 (fm_cons good_c064 (fm_cons good_c065 (fm_cons good_c066 (fm_cons good_c067 (fm_cons good_c068 (fm_cons good_c069 (fm_cons good_c070 (fm_cons good_c071 (fm_cons good_c072 (fm_cons good_c073 (fm_cons good_c074 (fm_cons good_c075 (fm_cons good_c076 (fm_cons good_c077 (fm_cons good_c078 (fm_cons good_c079 (fm_cons good_c080 (fm_cons good_c081 (fm_cons good_c082 (fm_cons good_c083 (fm_cons good_c084 (fm_cons good_c085 (fm_cons good_c086 (fm_cons good_c087 (fm_cons good_c088 (fm_cons good_c089 (fm_cons good_c090 (fm_cons good_c091 (fm_cons good_c092 (fm_cons good_c093 (fm_cons good_c094 (fm_cons good_c095 (fm_cons good_c096 (fm_cons good_c097 (fm_cons good_c098 (fm_cons good_c099 (fm_cons good_c100 (fm_cons good_c101 (fm_cons good_c102 (fm_cons good_c103 (fm_cons good_c104 (fm_cons good_c105 (fm_cons good_c106 (fm_cons good_c107 (fm_cons good_c108 (fm_cons good_c109 (fm_cons good_c110 (fm_cons good_c111 (fm_cons good_c112 (fm_cons good_c113 (fm_cons good_c114 (fm_cons good_c115 (fm_cons good_c116 (fm_cons good_c117 (fm_cons good_c118 (fm_cons good_c119 (fm_cons good_c120 (fm_cons good_c121 (fm_cons good_c122 (fm_cons good_c123 (fm_cons good_c124 fm_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def facSk3 : List Facet :=
  [⟨⟨0, 51⟩, ⟨164, 0⟩, ⟨2817, 0⟩, ⟨0, 1322⟩, 711699120147⟩,
   ⟨⟨0, 51⟩, ⟨0, 164⟩, ⟨2817, 0⟩, ⟨1322, 0⟩, 711699120147⟩,
   ⟨⟨206, 0⟩, ⟨75, 0⟩, ⟨3532, 0⟩, ⟨51, 0⟩, 767941772962⟩,
   ⟨⟨657, 0⟩, ⟨522, 0⟩, ⟨3605, 0⟩, ⟨0, 1456⟩, 832479587272⟩,
   ⟨⟨46, 0⟩, ⟨726, 0⟩, ⟨2818, 0⟩, ⟨0, 1456⟩, 720082688600⟩,
   ⟨⟨0, 162⟩, ⟨259, 0⟩, ⟨3014, 0⟩, ⟨891, 0⟩, 724042193268⟩,
   ⟨⟨129, 0⟩, ⟨1254, 0⟩, ⟨3363, 0⟩, ⟨644, 0⟩, 813876595625⟩,
   ⟨⟨0, 7⟩, ⟨0, 59⟩, ⟨2629, 0⟩, ⟨1515, 0⟩, 701672154547⟩,
   ⟨⟨0, 320⟩, ⟨343, 0⟩, ⟨2804, 0⟩, ⟨0, 935⟩, 690058323813⟩,
   ⟨⟨681, 0⟩, ⟨0, 106⟩, ⟨3539, 0⟩, ⟨1746, 0⟩, 850402883034⟩,
   ⟨⟨0, 1099⟩, ⟨238, 0⟩, ⟨2435, 0⟩, ⟨0, 40⟩, 648047605423⟩,
   ⟨⟨1099, 0⟩, ⟨165, 0⟩, ⟨4121, 0⟩, ⟨1917, 0⟩, 971129692121⟩,
   ⟨⟨1571, 0⟩, ⟨98, 0⟩, ⟨4587, 0⟩, ⟨2286, 0⟩, 1087985519902⟩,
   ⟨⟨1762, 0⟩, ⟨57, 0⟩, ⟨5244, 0⟩, ⟨77, 0⟩, 1102600722139⟩,
   ⟨⟨1818, 0⟩, ⟨22, 0⟩, ⟨5310, 0⟩, ⟨0, 4⟩, 1117267959260⟩,
   ⟨⟨1755, 0⟩, ⟨111, 0⟩, ⟨5231, 0⟩, ⟨0, 23⟩, 1099998233066⟩,
   ⟨⟨1790, 0⟩, ⟨0, 2⟩, ⟨5198, 0⟩, ⟨1052, 0⟩, 1116264256161⟩,
   ⟨⟨0, 35⟩, ⟨11, 0⟩, ⟨3303, 0⟩, ⟨0, 3⟩, 733475812806⟩,
   ⟨⟨8, 0⟩, ⟨132, 0⟩, ⟨3338, 0⟩, ⟨0, 160⟩, 739280675889⟩,
   ⟨⟨0, 35⟩, ⟨38, 0⟩, ⟨3303, 0⟩, ⟨12, 0⟩, 733526870188⟩,
   ⟨⟨203, 0⟩, ⟨297, 0⟩, ⟨3451, 0⟩, ⟨0, 655⟩, 766347334786⟩,
   ⟨⟨360, 0⟩, ⟨175, 0⟩, ⟨3670, 0⟩, ⟨0, 273⟩, 791930559640⟩,
   ⟨⟨401, 0⟩, ⟨213, 0⟩, ⟨3661, 0⟩, ⟨0, 627⟩, 798406006181⟩,
   ⟨⟨1299, 0⟩, ⟨318, 0⟩, ⟨4505, 0⟩, ⟨0, 1162⟩, 976914911769⟩,
   ⟨⟨1340, 0⟩, ⟨375, 0⟩, ⟨4220, 0⟩, ⟨0, 1919⟩, 977180167651⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def skel3 : Tree :=
  (.split 0 (.split 0 (.split 1 (.split 2 (.split 2 (.clip 8 (.split 3 (.ref 13) (.split 0 (.ref 14) (.ref 15)))) (.clip 10 (.split 3 (.ref 6) (.split 0 (.ref 7) (.split 1 (.ref 8) (.ref 9)))))) (.split 2 (.ref 5) (.ref 3))) (.split 2 (.split 2 (.ref 2) (.ref 0)) (.split 2 (.ref 1) (.ref 4)))) (.split 1 (.split 2 (.split 2 (.clip 4 (.split 3 (.ref 55) (.split 0 (.clip 0 (.split 1 (.split 3 (.ref 56) (.split 2 (.ref 57) (.split 0 (.ref 58) (.ref 59)))) (.ref 60))) (.clip 3 (.split 1 (.split 2 (.ref 61) (.split 0 (.ref 62) (.ref 63))) (.ref 64)))))) (.clip 18 (.split 3 (.ref 85) (.split 0 (.clip 17 (.split 1 (.split 0 (.clip 17 (.split 3 (.ref 86) (.split 2 (.ref 87) (.ref 88)))) (.split 2 (.clip 20 (.split 1 (.ref 89) (.ref 90))) (.split 1 (.ref 91) (.ref 92)))) (.ref 93))) (.clip 21 (.split 1 (.split 2 (.clip 22 (.split 0 (.ref 94) (.ref 95))) (.split 0 (.ref 96) (.ref 97))) (.ref 98))))))) (.split 2 (.clip 19 (.split 3 (.ref 24) (.split 0 (.clip 19 (.split 1 (.split 3 (.ref 25) (.split 0 (.ref 26) (.split 2 (.ref 27) (.ref 28)))) (.ref 29))) (.clip 2 (.split 1 (.split 2 (.split 0 (.ref 30) (.ref 31)) (.ref 32)) (.ref 33)))))) (.clip 7 (.split 3 (.ref 37) (.split 0 (.clip 5 (.split 1 (.clip 1 (.split 3 (.ref 38) (.ref 39))) (.ref 40))) (.clip 11 (.split 1 (.clip 9 (.split 2 (.ref 41) (.ref 42))) (.ref 43)))))))) (.split 2 (.split 2 (.ref 10) (.ref 11)) (.split 2 (.ref 12) (.clip 6 (.split 3 (.ref 16) (.split 1 (.ref 17) (.ref 18)))))))) (.split 0 (.split 1 (.split 2 (.split 2 (.clip 24 (.split 3 (.ref 19) (.split 0 (.split 1 (.split 2 (.ref 20) (.ref 21)) (.ref 22)) (.ref 23)))) (.clip 15 (.split 3 (.ref 46) (.split 0 (.split 1 (.split 2 (.clip 23 (.split 0 (.ref 47) (.ref 48))) (.split 0 (.ref 49) (.clip 14 (.split 1 (.ref 50) (.ref 51))))) (.ref 52)) (.ref 53))))) (.split 2 (.clip 13 (.split 3 (.ref 76) (.split 0 (.split 1 (.split 2 (.split 0 (.ref 77) (.clip 13 (.split 1 (.ref 78) (.ref 79)))) (.clip 16 (.split 0 (.ref 80) (.ref 81)))) (.ref 82)) (.clip 14 (.split 1 (.ref 83) (.ref 84)))))) (.clip 12 (.split 3 (.ref 68) (.split 0 (.split 1 (.split 2 (.ref 69) (.ref 70)) (.ref 71)) (.ref 72)))))) (.split 2 (.split 2 (.ref 34) (.ref 35)) (.split 2 (.ref 36) (.ref 66)))) (.split 1 (.split 2 (.split 2 (.ref 44) (.ref 54)) (.split 2 (.ref 45) (.ref 65))) (.split 2 (.split 2 (.ref 67) (.ref 73)) (.split 2 (.ref 75) (.ref 74))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skel3_ok : check desK4 facSk3 2 true (refsOf itemsF3) skel3 (rootBox 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subSk3 : ∀ f ∈ facSk3, f ∈ chkLit := by
  have h : facSk3 = pickL chkLit 0 [34, 35, 188, 283, 366, 1455, 1651, 2159, 2771, 3378, 3523, 4107, 4283, 4302, 4422, 4446, 4451, 5008, 5089, 5220, 5301, 5801, 6025, 6369, 6378] := by decide +kernel
  rw [h]; exact pickL_sub _ _ _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem good_root3 : Good desK4 chkLit 2 true (rootBox 2) :=
  check_sound desK4 facSk3 chkLit 2 true (refsOf itemsF3) subSk3 (refs_good itemsF3_good)
    skel3 (rootBox 2) skel3_ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def itemsF4 : List (List (MCore.Tree × MCore.Box)) :=
  [items_c125, items_c126, items_c127, items_c128, items_c129, items_c130, items_c131, items_c132, items_c133, items_c134, items_c135, items_c136, items_c137, items_c138, items_c139, items_c140, items_c141, items_c142, items_c143, items_c144, items_c145, items_c146, items_c147, items_c148, items_c149, items_c150, items_c151, items_c152, items_c153, items_c154, items_c155, items_c156, items_c157, items_c158, items_c159, items_c160, items_c161, items_c162, items_c163, items_c164, items_c165, items_c166, items_c167, items_c168, items_c169, items_c170, items_c171, items_c172, items_c173, items_c174, items_c175, items_c176, items_c177, items_c178, items_c179, items_c180, items_c181, items_c182, items_c183]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem itemsF4_good : ∀ l ∈ itemsF4, ∀ it ∈ l, Good desK4 chkLit 2 false it.2 := by
  unfold itemsF4
  exact fm_cons good_c125 (fm_cons good_c126 (fm_cons good_c127 (fm_cons good_c128 (fm_cons good_c129 (fm_cons good_c130 (fm_cons good_c131 (fm_cons good_c132 (fm_cons good_c133 (fm_cons good_c134 (fm_cons good_c135 (fm_cons good_c136 (fm_cons good_c137 (fm_cons good_c138 (fm_cons good_c139 (fm_cons good_c140 (fm_cons good_c141 (fm_cons good_c142 (fm_cons good_c143 (fm_cons good_c144 (fm_cons good_c145 (fm_cons good_c146 (fm_cons good_c147 (fm_cons good_c148 (fm_cons good_c149 (fm_cons good_c150 (fm_cons good_c151 (fm_cons good_c152 (fm_cons good_c153 (fm_cons good_c154 (fm_cons good_c155 (fm_cons good_c156 (fm_cons good_c157 (fm_cons good_c158 (fm_cons good_c159 (fm_cons good_c160 (fm_cons good_c161 (fm_cons good_c162 (fm_cons good_c163 (fm_cons good_c164 (fm_cons good_c165 (fm_cons good_c166 (fm_cons good_c167 (fm_cons good_c168 (fm_cons good_c169 (fm_cons good_c170 (fm_cons good_c171 (fm_cons good_c172 (fm_cons good_c173 (fm_cons good_c174 (fm_cons good_c175 (fm_cons good_c176 (fm_cons good_c177 (fm_cons good_c178 (fm_cons good_c179 (fm_cons good_c180 (fm_cons good_c181 (fm_cons good_c182 (fm_cons good_c183 fm_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def facSk4 : List Facet :=
  [⟨⟨0, 51⟩, ⟨0, 164⟩, ⟨0, 2817⟩, ⟨0, 1322⟩, 711699120147⟩,
   ⟨⟨206, 0⟩, ⟨75, 0⟩, ⟨0, 3532⟩, ⟨0, 51⟩, 767941772962⟩,
   ⟨⟨0, 84⟩, ⟨657, 0⟩, ⟨0, 3154⟩, ⟨0, 823⟩, 757039318018⟩,
   ⟨⟨46, 0⟩, ⟨726, 0⟩, ⟨0, 2818⟩, ⟨1456, 0⟩, 720082688600⟩,
   ⟨⟨0, 162⟩, ⟨259, 0⟩, ⟨0, 3014⟩, ⟨0, 891⟩, 724042193268⟩,
   ⟨⟨19, 0⟩, ⟨2114, 0⟩, ⟨0, 3029⟩, ⟨0, 4⟩, 809503111712⟩,
   ⟨⟨0, 573⟩, ⟨377, 0⟩, ⟨0, 2561⟩, ⟨0, 891⟩, 675926770204⟩,
   ⟨⟨0, 7⟩, ⟨0, 59⟩, ⟨0, 2629⟩, ⟨0, 1515⟩, 701672154547⟩,
   ⟨⟨611, 0⟩, ⟨958, 0⟩, ⟨0, 3877⟩, ⟨60, 0⟩, 852007226342⟩,
   ⟨⟨681, 0⟩, ⟨0, 106⟩, ⟨0, 3539⟩, ⟨0, 1746⟩, 850402883034⟩,
   ⟨⟨0, 1064⟩, ⟨1935, 0⟩, ⟨0, 2788⟩, ⟨0, 177⟩, 804869145491⟩,
   ⟨⟨0, 80⟩, ⟨497, 0⟩, ⟨0, 3278⟩, ⟨0, 25⟩, 738307002881⟩,
   ⟨⟨1099, 0⟩, ⟨165, 0⟩, ⟨0, 4121⟩, ⟨0, 1917⟩, 971129692121⟩,
   ⟨⟨782, 0⟩, ⟨429, 0⟩, ⟨0, 3960⟩, ⟨0, 1361⟩, 906515085314⟩,
   ⟨⟨1668, 0⟩, ⟨49, 0⟩, ⟨0, 4420⟩, ⟨0, 2653⟩, 1098553495879⟩,
   ⟨⟨1571, 0⟩, ⟨98, 0⟩, ⟨0, 4587⟩, ⟨0, 2286⟩, 1087985519902⟩,
   ⟨⟨1762, 0⟩, ⟨57, 0⟩, ⟨0, 5244⟩, ⟨0, 77⟩, 1102600722139⟩,
   ⟨⟨1755, 0⟩, ⟨111, 0⟩, ⟨0, 5231⟩, ⟨23, 0⟩, 1099998233066⟩,
   ⟨⟨1790, 0⟩, ⟨0, 2⟩, ⟨0, 5198⟩, ⟨0, 1052⟩, 1116264256161⟩,
   ⟨⟨8, 0⟩, ⟨132, 0⟩, ⟨0, 3338⟩, ⟨160, 0⟩, 739280675889⟩,
   ⟨⟨0, 35⟩, ⟨38, 0⟩, ⟨0, 3303⟩, ⟨0, 12⟩, 733526870188⟩,
   ⟨⟨360, 0⟩, ⟨175, 0⟩, ⟨0, 3670⟩, ⟨273, 0⟩, 791930559640⟩,
   ⟨⟨376, 0⟩, ⟨0, 63⟩, ⟨0, 3672⟩, ⟨0, 455⟩, 795783407749⟩,
   ⟨⟨1299, 0⟩, ⟨318, 0⟩, ⟨0, 4505⟩, ⟨1162, 0⟩, 976914911769⟩,
   ⟨⟨1340, 0⟩, ⟨375, 0⟩, ⟨0, 4220⟩, ⟨1919, 0⟩, 977180167651⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def skel4 : Tree :=
  (.split 0 (.split 0 (.split 1 (.split 2 (.split 2 (.clip 4 (.split 3 (.ref 17) (.split 0 (.ref 18) (.split 1 (.ref 19) (.clip 6 (.split 3 (.ref 20) (.ref 21))))))) (.ref 4)) (.split 2 (.ref 1) (.ref 0))) (.split 2 (.split 2 (.clip 10 (.split 3 (.ref 6) (.split 3 (.ref 7) (.ref 8)))) (.ref 5)) (.split 2 (.ref 3) (.ref 2)))) (.split 1 (.split 2 (.split 2 (.clip 7 (.split 3 (.ref 76) (.split 0 (.clip 4 (.split 1 (.clip 0 (.split 3 (.ref 77) (.ref 78))) (.clip 2 (.split 3 (.ref 79) (.split 2 (.ref 80) (.ref 81)))))) (.clip 12 (.split 1 (.clip 9 (.split 2 (.ref 82) (.ref 83))) (.clip 13 (.split 3 (.ref 84) (.ref 85)))))))) (.clip 20 (.split 3 (.ref 46) (.split 0 (.clip 20 (.split 1 (.ref 47) (.clip 11 (.split 3 (.ref 48) (.ref 49))))) (.clip 1 (.split 1 (.split 2 (.clip 22 (.split 0 (.ref 50) (.ref 51))) (.ref 52)) (.clip 8 (.split 1 (.split 2 (.ref 53) (.ref 54)) (.ref 55))))))))) (.split 2 (.clip 19 (.split 3 (.ref 24) (.split 0 (.ref 25) (.clip 21 (.split 1 (.split 2 (.ref 26) (.ref 27)) (.ref 28)))))) (.clip 3 (.split 3 (.ref 10) (.ref 11))))) (.split 2 (.split 2 (.ref 9) (.clip 5 (.split 3 (.ref 13) (.split 1 (.ref 14) (.ref 15))))) (.split 2 (.ref 16) (.ref 12))))) (.split 0 (.split 1 (.split 2 (.split 2 (.clip 15 (.split 3 (.ref 38) (.split 1 (.split 0 (.split 2 (.clip 14 (.split 0 (.ref 39) (.ref 40))) (.split 3 (.ref 41) (.split 0 (.ref 42) (.ref 43)))) (.ref 44)) (.ref 45)))) (.clip 16 (.split 3 (.ref 62) (.split 0 (.split 1 (.split 2 (.clip 18 (.split 0 (.ref 63) (.ref 64))) (.split 0 (.ref 65) (.ref 66))) (.ref 67)) (.ref 68))))) (.split 2 (.clip 17 (.split 3 (.ref 69) (.split 0 (.split 1 (.split 2 (.split 0 (.ref 70) (.ref 71)) (.clip 23 (.split 0 (.ref 72) (.ref 73)))) (.ref 74)) (.ref 75)))) (.clip 24 (.split 3 (.ref 57) (.split 0 (.split 1 (.split 2 (.ref 58) (.ref 59)) (.ref 60)) (.ref 61)))))) (.split 2 (.split 2 (.ref 22) (.ref 23)) (.split 2 (.ref 29) (.ref 32)))) (.split 1 (.split 2 (.split 2 (.ref 30) (.ref 31)) (.split 2 (.ref 33) (.ref 36))) (.split 2 (.split 2 (.ref 34) (.ref 35)) (.split 2 (.ref 37) (.ref 56))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skel4_ok : check desK4 facSk4 2 false (refsOf itemsF4) skel4 (rootBox 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subSk4 : ∀ f ∈ facSk4, f ∈ chkLit := by
  have h : facSk4 = pickL chkLit 0 [33, 190, 322, 364, 1453, 1510, 1546, 2157, 2511, 3376, 3616, 3696, 4105, 4245, 4257, 4281, 4300, 4444, 4449, 5091, 5222, 5803, 6010, 6371, 6376] := by decide +kernel
  rw [h]; exact pickL_sub _ _ _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem good_root4 : Good desK4 chkLit 2 false (rootBox 2) :=
  check_sound desK4 facSk4 chkLit 2 false (refsOf itemsF4) subSk4 (refs_good itemsF4_good)
    skel4 (rootBox 2) skel4_ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def itemsF5 : List (List (MCore.Tree × MCore.Box)) :=
  [items_c184, items_c185, items_c186, items_c187, items_c188, items_c189, items_c190, items_c191, items_c192, items_c193, items_c194, items_c195, items_c196, items_c197, items_c198, items_c199, items_c200, items_c201, items_c202, items_c203, items_c204, items_c205, items_c206, items_c207, items_c208, items_c209, items_c210, items_c211, items_c212, items_c213, items_c214, items_c215, items_c216, items_c217, items_c218, items_c219, items_c220, items_c221, items_c222, items_c223, items_c224, items_c225, items_c226, items_c227, items_c228, items_c229, items_c230, items_c231, items_c232, items_c233, items_c234, items_c235, items_c236, items_c237, items_c238, items_c239, items_c240, items_c241, items_c242, items_c243, items_c244, items_c245, items_c246, items_c247, items_c248, items_c249, items_c250, items_c251, items_c252, items_c253, items_c254, items_c255, items_c256, items_c257, items_c258, items_c259, items_c260, items_c261, items_c262, items_c263, items_c264, items_c265, items_c266, items_c267, items_c268, items_c269, items_c270, items_c271]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem itemsF5_good : ∀ l ∈ itemsF5, ∀ it ∈ l, Good desK4 chkLit 3 true it.2 := by
  unfold itemsF5
  exact fm_cons good_c184 (fm_cons good_c185 (fm_cons good_c186 (fm_cons good_c187 (fm_cons good_c188 (fm_cons good_c189 (fm_cons good_c190 (fm_cons good_c191 (fm_cons good_c192 (fm_cons good_c193 (fm_cons good_c194 (fm_cons good_c195 (fm_cons good_c196 (fm_cons good_c197 (fm_cons good_c198 (fm_cons good_c199 (fm_cons good_c200 (fm_cons good_c201 (fm_cons good_c202 (fm_cons good_c203 (fm_cons good_c204 (fm_cons good_c205 (fm_cons good_c206 (fm_cons good_c207 (fm_cons good_c208 (fm_cons good_c209 (fm_cons good_c210 (fm_cons good_c211 (fm_cons good_c212 (fm_cons good_c213 (fm_cons good_c214 (fm_cons good_c215 (fm_cons good_c216 (fm_cons good_c217 (fm_cons good_c218 (fm_cons good_c219 (fm_cons good_c220 (fm_cons good_c221 (fm_cons good_c222 (fm_cons good_c223 (fm_cons good_c224 (fm_cons good_c225 (fm_cons good_c226 (fm_cons good_c227 (fm_cons good_c228 (fm_cons good_c229 (fm_cons good_c230 (fm_cons good_c231 (fm_cons good_c232 (fm_cons good_c233 (fm_cons good_c234 (fm_cons good_c235 (fm_cons good_c236 (fm_cons good_c237 (fm_cons good_c238 (fm_cons good_c239 (fm_cons good_c240 (fm_cons good_c241 (fm_cons good_c242 (fm_cons good_c243 (fm_cons good_c244 (fm_cons good_c245 (fm_cons good_c246 (fm_cons good_c247 (fm_cons good_c248 (fm_cons good_c249 (fm_cons good_c250 (fm_cons good_c251 (fm_cons good_c252 (fm_cons good_c253 (fm_cons good_c254 (fm_cons good_c255 (fm_cons good_c256 (fm_cons good_c257 (fm_cons good_c258 (fm_cons good_c259 (fm_cons good_c260 (fm_cons good_c261 (fm_cons good_c262 (fm_cons good_c263 (fm_cons good_c264 (fm_cons good_c265 (fm_cons good_c266 (fm_cons good_c267 (fm_cons good_c268 (fm_cons good_c269 (fm_cons good_c270 (fm_cons good_c271 fm_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def facSk5 : List Facet :=
  [⟨⟨0, 424⟩, ⟨47, 0⟩, ⟨158, 0⟩, ⟨1489, 0⟩, 467015555548⟩,
   ⟨⟨0, 161⟩, ⟨456, 0⟩, ⟨0, 133⟩, ⟨1670, 0⟩, 484396309726⟩,
   ⟨⟨221, 0⟩, ⟨997, 0⟩, ⟨99, 0⟩, ⟨1919, 0⟩, 542055810714⟩,
   ⟨⟨0, 26⟩, ⟨636, 0⟩, ⟨628, 0⟩, ⟨1722, 0⟩, 520822883512⟩,
   ⟨⟨109, 0⟩, ⟨120, 0⟩, ⟨0, 337⟩, ⟨1852, 0⟩, 495119752325⟩,
   ⟨⟨272, 0⟩, ⟨206, 0⟩, ⟨1630, 0⟩, ⟨1950, 0⟩, 615377000198⟩,
   ⟨⟨1085, 0⟩, ⟨363, 0⟩, ⟨1927, 0⟩, ⟨2581, 0⟩, 738324806062⟩,
   ⟨⟨0, 1387⟩, ⟨1016, 0⟩, ⟨17, 0⟩, ⟨990, 0⟩, 517352566658⟩,
   ⟨⟨0, 609⟩, ⟨1062, 0⟩, ⟨0, 351⟩, ⟨1436, 0⟩, 513649655653⟩,
   ⟨⟨0, 244⟩, ⟨721, 0⟩, ⟨0, 1488⟩, ⟨1657, 0⟩, 575286835075⟩,
   ⟨⟨84, 0⟩, ⟨312, 0⟩, ⟨1140, 0⟩, ⟨1808, 0⟩, 553376291860⟩,
   ⟨⟨0, 489⟩, ⟨2198, 0⟩, ⟨0, 659⟩, ⟨1654, 0⟩, 655977927250⟩,
   ⟨⟨671, 0⟩, ⟨39, 0⟩, ⟨1043, 0⟩, ⟨2281, 0⟩, 587450189454⟩,
   ⟨⟨16, 0⟩, ⟨438, 0⟩, ⟨0, 962⟩, ⟨1818, 0⟩, 529837898830⟩,
   ⟨⟨0, 1240⟩, ⟨634, 0⟩, ⟨0, 132⟩, ⟨1048, 0⟩, 487178152744⟩,
   ⟨⟨0, 168⟩, ⟨897, 0⟩, ⟨0, 34⟩, ⟨1671, 0⟩, 509615274153⟩,
   ⟨⟨0, 365⟩, ⟨102, 0⟩, ⟨0, 89⟩, ⟨1528, 0⟩, 467941946704⟩,
   ⟨⟨1724, 0⟩, ⟨0, 32⟩, ⟨2064, 0⟩, ⟨3136, 0⟩, 830495732379⟩,
   ⟨⟨0, 768⟩, ⟨1377, 0⟩, ⟨1010, 0⟩, ⟨1195, 0⟩, 583793940747⟩,
   ⟨⟨0, 1080⟩, ⟨1815, 0⟩, ⟨104, 0⟩, ⟨1149, 0⟩, 587655158189⟩,
   ⟨⟨155, 0⟩, ⟨1110, 0⟩, ⟨1237, 0⟩, ⟨1704, 0⟩, 603391087430⟩,
   ⟨⟨71, 0⟩, ⟨180, 0⟩, ⟨287, 0⟩, ⟨1818, 0⟩, 493383801046⟩,
   ⟨⟨0, 866⟩, ⟨226, 0⟩, ⟨0, 78⟩, ⟨1230, 0⟩, 464596774336⟩,
   ⟨⟨0, 0⟩, ⟨1745, 0⟩, ⟨0, 0⟩, ⟨1745, 0⟩, 598545281032⟩,
   ⟨⟨0, 1135⟩, ⟨385, 0⟩, ⟨0, 651⟩, ⟨1095, 0⟩, 492147780562⟩,
   ⟨⟨0, 520⟩, ⟨1161, 0⟩, ⟨8, 0⟩, ⟨1457, 0⟩, 520723305580⟩,
   ⟨⟨0, 932⟩, ⟨1343, 0⟩, ⟨16, 0⟩, ⟨1233, 0⟩, 535388287733⟩,
   ⟨⟨1571, 0⟩, ⟨136, 0⟩, ⟨0, 165⟩, ⟨3078, 0⟩, 685052559481⟩,
   ⟨⟨1508, 0⟩, ⟨587, 0⟩, ⟨0, 1748⟩, ⟨2979, 0⟩, 756992069471⟩,
   ⟨⟨0, 1983⟩, ⟨49, 0⟩, ⟨0, 3⟩, ⟨689, 0⟩, 512564588430⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def skel5 : Tree :=
  (.split 0 (.split 0 (.split 1 (.split 2 (.split 2 (.clip 9 (.split 3 (.ref 2) (.split 0 (.ref 3) (.ref 4)))) (.clip 16 (.split 3 (.ref 104) (.split 3 (.split 0 (.split 1 (.split 0 (.ref 105) (.ref 106)) (.ref 107)) (.ref 108)) (.split 1 (.split 0 (.clip 29 (.split 1 (.ref 109) (.ref 110))) (.split 2 (.clip 13 (.split 1 (.split 0 (.clip 24 (.split 3 (.ref 111) (.ref 112))) (.ref 113)) (.ref 114))) (.split 0 (.clip 22 (.split 1 (.split 3 (.ref 115) (.ref 116)) (.clip 14 (.split 3 (.ref 117) (.ref 118))))) (.split 1 (.split 3 (.ref 119) (.split 2 (.ref 120) (.ref 121))) (.clip 1 (.split 3 (.ref 122) (.split 2 (.ref 123) (.ref 124)))))))) (.clip 8 (.split 0 (.ref 125) (.split 0 (.ref 126) (.ref 127))))))))) (.split 2 (.clip 0 (.split 3 (.ref 88) (.split 0 (.ref 89) (.split 1 (.split 3 (.ref 90) (.split 0 (.ref 91) (.split 2 (.split 1 (.ref 92) (.ref 93)) (.ref 94)))) (.clip 25 (.split 3 (.ref 95) (.split 0 (.clip 7 (.split 1 (.ref 96) (.ref 97))) (.split 2 (.clip 15 (.split 1 (.split 3 (.ref 98) (.split 0 (.ref 99) (.ref 100))) (.clip 25 (.split 3 (.ref 101) (.ref 102))))) (.ref 103))))))))) (.ref 1))) (.split 2 (.split 2 (.ref 0) (.clip 11 (.split 3 (.ref 10) (.split 3 (.ref 11) (.ref 12))))) (.split 2 (.clip 26 (.split 3 (.ref 39) (.split 3 (.split 1 (.ref 40) (.split 0 (.ref 41) (.ref 42))) (.split 1 (.split 0 (.ref 43) (.split 1 (.split 0 (.ref 44) (.ref 45)) (.clip 19 (.split 0 (.ref 46) (.ref 47))))) (.ref 48))))) (.clip 18 (.split 3 (.ref 6) (.split 3 (.ref 7) (.ref 8))))))) (.split 1 (.split 2 (.split 2 (.ref 5) (.clip 4 (.split 3 (.ref 14) (.split 1 (.split 0 (.split 3 (.ref 15) (.split 2 (.ref 16) (.ref 17))) (.ref 18)) (.ref 19))))) (.split 2 (.clip 21 (.split 3 (.ref 74) (.split 1 (.split 0 (.split 3 (.ref 75) (.split 2 (.split 0 (.ref 76) (.ref 77)) (.ref 78))) (.ref 79)) (.clip 2 (.split 0 (.split 3 (.ref 80) (.split 2 (.split 1 (.split 0 (.ref 81) (.ref 82)) (.ref 83)) (.clip 3 (.split 0 (.clip 3 (.split 1 (.ref 84) (.ref 85))) (.ref 86))))) (.ref 87)))))) (.clip 5 (.split 3 (.ref 31) (.split 0 (.split 1 (.ref 32) (.clip 10 (.split 3 (.ref 33) (.ref 34)))) (.clip 12 (.split 1 (.ref 35) (.clip 6 (.split 3 (.ref 36) (.ref 37)))))))))) (.split 2 (.split 2 (.ref 9) (.ref 13)) (.split 2 (.clip 23 (.split 3 (.ref 49) (.split 1 (.split 0 (.split 3 (.ref 50) (.split 1 (.split 0 (.split 2 (.ref 51) (.ref 52)) (.ref 53)) (.ref 54))) (.ref 55)) (.clip 23 (.split 0 (.ref 56) (.ref 57)))))) (.clip 20 (.split 3 (.ref 24) (.split 3 (.ref 25) (.split 0 (.split 1 (.ref 26) (.ref 27)) (.ref 28))))))))) (.split 0 (.split 1 (.split 2 (.split 2 (.clip 28 (.split 3 (.ref 20) (.split 0 (.split 1 (.ref 21) (.ref 22)) (.ref 23)))) (.clip 27 (.split 3 (.ref 29) (.ref 30)))) (.split 2 (.ref 38) (.clip 17 (.split 3 (.ref 67) (.split 0 (.split 1 (.ref 68) (.ref 69)) (.ref 70)))))) (.split 2 (.split 2 (.ref 58) (.ref 59)) (.split 2 (.ref 61) (.ref 73)))) (.split 1 (.split 2 (.split 2 (.ref 63) (.ref 60)) (.split 2 (.ref 62) (.ref 64))) (.split 2 (.split 2 (.ref 66) (.ref 65)) (.split 2 (.ref 71) (.ref 72))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skel5_ok : check desK4 facSk5 3 true (refsOf itemsF5) skel5 (rootBox 3) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subSk5 : ∀ f ∈ facSk5, f ∈ chkLit := by
  have h : facSk5 = pickL chkLit 0 [101, 231, 298, 548, 568, 902, 1000, 1349, 1711, 1962, 2099, 2288, 2327, 2430, 2539, 2618, 2719, 2807, 2900, 3135, 3437, 3487, 3799, 3880, 4544, 5072, 5988, 6116, 6179, 6284] := by decide +kernel
  rw [h]; exact pickL_sub _ _ _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem good_root5 : Good desK4 chkLit 3 true (rootBox 3) :=
  check_sound desK4 facSk5 chkLit 3 true (refsOf itemsF5) subSk5 (refs_good itemsF5_good)
    skel5 (rootBox 3) skel5_ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def itemsF6 : List (List (MCore.Tree × MCore.Box)) :=
  [items_c272, items_c273, items_c274, items_c275, items_c276, items_c277, items_c278, items_c279, items_c280, items_c281, items_c282, items_c283, items_c284, items_c285, items_c286, items_c287, items_c288, items_c289, items_c290, items_c291, items_c292, items_c293, items_c294, items_c295, items_c296, items_c297, items_c298, items_c299, items_c300, items_c301, items_c302, items_c303, items_c304, items_c305, items_c306, items_c307, items_c308, items_c309, items_c310, items_c311, items_c312, items_c313, items_c314, items_c315, items_c316, items_c317, items_c318, items_c319, items_c320, items_c321, items_c322, items_c323, items_c324, items_c325, items_c326, items_c327, items_c328, items_c329, items_c330, items_c331, items_c332, items_c333, items_c334, items_c335, items_c336, items_c337, items_c338, items_c339, items_c340, items_c341, items_c342, items_c343, items_c344, items_c345, items_c346, items_c347, items_c348, items_c349, items_c350]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem itemsF6_good : ∀ l ∈ itemsF6, ∀ it ∈ l, Good desK4 chkLit 3 false it.2 := by
  unfold itemsF6
  exact fm_cons good_c272 (fm_cons good_c273 (fm_cons good_c274 (fm_cons good_c275 (fm_cons good_c276 (fm_cons good_c277 (fm_cons good_c278 (fm_cons good_c279 (fm_cons good_c280 (fm_cons good_c281 (fm_cons good_c282 (fm_cons good_c283 (fm_cons good_c284 (fm_cons good_c285 (fm_cons good_c286 (fm_cons good_c287 (fm_cons good_c288 (fm_cons good_c289 (fm_cons good_c290 (fm_cons good_c291 (fm_cons good_c292 (fm_cons good_c293 (fm_cons good_c294 (fm_cons good_c295 (fm_cons good_c296 (fm_cons good_c297 (fm_cons good_c298 (fm_cons good_c299 (fm_cons good_c300 (fm_cons good_c301 (fm_cons good_c302 (fm_cons good_c303 (fm_cons good_c304 (fm_cons good_c305 (fm_cons good_c306 (fm_cons good_c307 (fm_cons good_c308 (fm_cons good_c309 (fm_cons good_c310 (fm_cons good_c311 (fm_cons good_c312 (fm_cons good_c313 (fm_cons good_c314 (fm_cons good_c315 (fm_cons good_c316 (fm_cons good_c317 (fm_cons good_c318 (fm_cons good_c319 (fm_cons good_c320 (fm_cons good_c321 (fm_cons good_c322 (fm_cons good_c323 (fm_cons good_c324 (fm_cons good_c325 (fm_cons good_c326 (fm_cons good_c327 (fm_cons good_c328 (fm_cons good_c329 (fm_cons good_c330 (fm_cons good_c331 (fm_cons good_c332 (fm_cons good_c333 (fm_cons good_c334 (fm_cons good_c335 (fm_cons good_c336 (fm_cons good_c337 (fm_cons good_c338 (fm_cons good_c339 (fm_cons good_c340 (fm_cons good_c341 (fm_cons good_c342 (fm_cons good_c343 (fm_cons good_c344 (fm_cons good_c345 (fm_cons good_c346 (fm_cons good_c347 (fm_cons good_c348 (fm_cons good_c349 (fm_cons good_c350 fm_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def facSk6 : List Facet :=
  [⟨⟨0, 424⟩, ⟨47, 0⟩, ⟨0, 158⟩, ⟨0, 1489⟩, 467015555548⟩,
   ⟨⟨0, 390⟩, ⟨407, 0⟩, ⟨0, 1320⟩, ⟨0, 1471⟩, 555286780384⟩,
   ⟨⟨221, 0⟩, ⟨997, 0⟩, ⟨0, 99⟩, ⟨0, 1919⟩, 542055810714⟩,
   ⟨⟨109, 0⟩, ⟨120, 0⟩, ⟨337, 0⟩, ⟨0, 1852⟩, 495119752325⟩,
   ⟨⟨0, 396⟩, ⟨160, 0⟩, ⟨0, 1438⟩, ⟨0, 1474⟩, 559311231317⟩,
   ⟨⟨0, 1297⟩, ⟨0, 101⟩, ⟨0, 755⟩, ⟨0, 991⟩, 500522845154⟩,
   ⟨⟨272, 0⟩, ⟨206, 0⟩, ⟨0, 1630⟩, ⟨0, 1950⟩, 615377000198⟩,
   ⟨⟨669, 0⟩, ⟨512, 0⟩, ⟨479, 0⟩, ⟨0, 2304⟩, 560415817478⟩,
   ⟨⟨84, 0⟩, ⟨312, 0⟩, ⟨0, 1140⟩, ⟨0, 1808⟩, 553376291860⟩,
   ⟨⟨1115, 0⟩, ⟨0, 18⟩, ⟨0, 799⟩, ⟨0, 2660⟩, 626948338904⟩,
   ⟨⟨1115, 0⟩, ⟨18, 0⟩, ⟨799, 0⟩, ⟨0, 2660⟩, 626948338904⟩,
   ⟨⟨1724, 0⟩, ⟨0, 32⟩, ⟨0, 2064⟩, ⟨0, 3136⟩, 830495732379⟩,
   ⟨⟨1149, 0⟩, ⟨0, 210⟩, ⟨0, 1525⟩, ⟨0, 2706⟩, 689152686793⟩,
   ⟨⟨0, 1460⟩, ⟨281, 0⟩, ⟨0, 954⟩, ⟨0, 885⟩, 528966802178⟩,
   ⟨⟨0, 1833⟩, ⟨7, 0⟩, ⟨0, 1085⟩, ⟨0, 691⟩, 557633270441⟩,
   ⟨⟨14, 0⟩, ⟨0, 36⟩, ⟨0, 606⟩, ⟨0, 1784⟩, 500941350579⟩,
   ⟨⟨71, 0⟩, ⟨180, 0⟩, ⟨0, 287⟩, ⟨0, 1818⟩, 493383801046⟩,
   ⟨⟨0, 10⟩, ⟨0, 169⟩, ⟨0, 1426⟩, ⟨0, 1773⟩, 568125987935⟩,
   ⟨⟨0, 10⟩, ⟨169, 0⟩, ⟨1426, 0⟩, ⟨0, 1773⟩, 568125987935⟩,
   ⟨⟨800, 0⟩, ⟨1348, 0⟩, ⟨2050, 0⟩, ⟨0, 2446⟩, 730342701264⟩,
   ⟨⟨1583, 0⟩, ⟨0, 115⟩, ⟨0, 2397⟩, ⟨0, 3053⟩, 848966334013⟩,
   ⟨⟨0, 1168⟩, ⟨0, 23⟩, ⟨0, 1024⟩, ⟨0, 1039⟩, 517531097088⟩,
   ⟨⟨1587, 0⟩, ⟨0, 140⟩, ⟨0, 1673⟩, ⟨0, 3054⟩, 768168938718⟩,
   ⟨⟨1571, 0⟩, ⟨136, 0⟩, ⟨165, 0⟩, ⟨0, 3078⟩, 685052559481⟩,
   ⟨⟨1566, 0⟩, ⟨130, 0⟩, ⟨170, 0⟩, ⟨0, 3074⟩, 684183024201⟩,
   ⟨⟨1588, 0⟩, ⟨0, 12⟩, ⟨0, 408⟩, ⟨0, 3086⟩, 691907102564⟩,
   ⟨⟨1402, 0⟩, ⟨565, 0⟩, ⟨1848, 0⟩, ⟨0, 2901⟩, 752249233395⟩,
   ⟨⟨1508, 0⟩, ⟨587, 0⟩, ⟨1748, 0⟩, ⟨0, 2979⟩, 756992069471⟩,
   ⟨⟨1568, 0⟩, ⟨47, 0⟩, ⟨0, 58⟩, ⟨0, 3075⟩, 683569243262⟩,
   ⟨⟨0, 2024⟩, ⟨24, 0⟩, ⟨0, 26⟩, ⟨0, 672⟩, 515792051883⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def skel6 : Tree :=
  (.split 0 (.split 0 (.split 1 (.split 2 (.split 2 (.clip 4 (.split 3 (.ref 99) (.split 3 (.split 0 (.split 1 (.ref 100) (.split 3 (.ref 101) (.ref 102))) (.ref 103)) (.split 0 (.clip 14 (.split 1 (.clip 21 (.split 1 (.ref 104) (.clip 13 (.split 0 (.ref 105) (.ref 106))))) (.ref 107))) (.split 1 (.clip 17 (.split 2 (.ref 108) (.split 1 (.ref 109) (.clip 4 (.split 0 (.ref 110) (.ref 111)))))) (.clip 1 (.split 2 (.ref 112) (.ref 113)))))))) (.clip 0 (.split 3 (.ref 85) (.split 0 (.clip 29 (.split 1 (.split 3 (.ref 86) (.split 1 (.split 0 (.ref 87) (.split 2 (.ref 88) (.ref 89))) (.ref 90))) (.ref 91))) (.split 1 (.split 3 (.ref 92) (.split 2 (.clip 15 (.split 1 (.clip 15 (.split 0 (.clip 5 (.split 3 (.ref 93) (.ref 94))) (.ref 95))) (.ref 96))) (.ref 97))) (.ref 98)))))) (.split 2 (.ref 0) (.ref 1))) (.split 2 (.split 2 (.ref 2) (.ref 3)) (.split 2 (.ref 4) (.ref 5)))) (.split 1 (.split 2 (.split 2 (.clip 6 (.split 3 (.ref 17) (.split 1 (.clip 17 (.split 0 (.clip 17 (.split 3 (.ref 18) (.split 2 (.ref 19) (.ref 20)))) (.clip 12 (.split 2 (.ref 21) (.split 1 (.ref 22) (.ref 23)))))) (.clip 8 (.split 0 (.split 3 (.ref 24) (.ref 25)) (.ref 26)))))) (.clip 16 (.split 3 (.ref 28) (.split 1 (.split 0 (.split 3 (.ref 29) (.split 2 (.ref 30) (.ref 31))) (.clip 28 (.split 2 (.clip 9 (.split 1 (.ref 32) (.ref 33))) (.split 1 (.ref 34) (.ref 35))))) (.clip 2 (.split 0 (.ref 36) (.ref 37))))))) (.split 2 (.clip 3 (.split 3 (.ref 6) (.split 0 (.split 1 (.ref 7) (.ref 8)) (.clip 24 (.split 1 (.split 2 (.split 1 (.ref 9) (.ref 10)) (.clip 10 (.split 1 (.ref 11) (.ref 12)))) (.clip 7 (.split 2 (.ref 13) (.ref 14)))))))) (.clip 18 (.split 3 (.ref 39) (.split 0 (.clip 18 (.split 1 (.split 3 (.ref 40) (.ref 41)) (.ref 42))) (.clip 26 (.split 1 (.split 2 (.split 1 (.ref 43) (.ref 44)) (.ref 45)) (.clip 19 (.split 3 (.ref 46) (.ref 47)))))))))) (.split 2 (.split 2 (.ref 15) (.ref 16)) (.split 2 (.ref 27) (.ref 38))))) (.split 0 (.split 1 (.split 2 (.split 2 (.clip 11 (.split 3 (.ref 70) (.split 1 (.clip 22 (.split 0 (.split 2 (.clip 20 (.split 3 (.ref 71) (.ref 72))) (.split 3 (.ref 73) (.split 0 (.ref 74) (.ref 75)))) (.ref 76))) (.ref 77)))) (.clip 28 (.split 3 (.ref 78) (.split 1 (.split 0 (.split 2 (.clip 25 (.split 1 (.ref 79) (.ref 80))) (.split 1 (.ref 81) (.ref 82))) (.ref 83)) (.ref 84))))) (.split 2 (.clip 23 (.split 3 (.ref 56) (.split 1 (.split 0 (.split 2 (.ref 57) (.ref 58)) (.ref 59)) (.ref 60)))) (.clip 27 (.split 3 (.ref 50) (.split 1 (.split 0 (.split 2 (.ref 51) (.ref 52)) (.ref 53)) (.ref 54)))))) (.split 2 (.split 2 (.ref 48) (.ref 49)) (.split 2 (.ref 55) (.ref 61)))) (.split 1 (.split 2 (.split 2 (.ref 63) (.ref 64)) (.split 2 (.ref 62) (.ref 65))) (.split 2 (.split 2 (.ref 67) (.ref 66)) (.split 2 (.ref 68) (.ref 69))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skel6_ok : check desK4 facSk6 3 false (refsOf itemsF6) skel6 (rootBox 3) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subSk6 : ∀ f ∈ facSk6, f ∈ chkLit := by
  have h : facSk6 = pickL chkLit 0 [103, 224, 296, 570, 615, 800, 900, 2049, 2097, 2796, 2799, 2805, 2917, 3117, 3145, 3215, 3485, 3513, 3514, 3832, 4357, 4917, 5897, 6118, 6137, 6146, 6150, 6177, 6181, 6394] := by decide +kernel
  rw [h]; exact pickL_sub _ _ _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem good_root6 : Good desK4 chkLit 3 false (rootBox 3) :=
  check_sound desK4 facSk6 chkLit 3 false (refsOf itemsF6) subSk6 (refs_good itemsF6_good)
    skel6 (rootBox 3) skel6_ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem faces_good : FacesGood :=
  ⟨good_root0, good_root1, good_root2, good_root3, good_root4, good_root5, good_root6⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lk4_majorant_of : lk4_majorant facets := lk4_majorant_of_faces faces_good
end Goldbach.Linnik4
end
