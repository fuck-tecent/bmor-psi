import Conjectures.Goldbach.F2tExp2SubquadraticBreakthrough.ThreeWaySelberg
import Conjectures.Goldbach.F2tExp2SubquadraticBreakthrough.FibreCancellation

namespace F2tQ4b1

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2B
open Char2Chowla.Part27b2C
open scoped Classical

section ParameterAndAsymptotics

def J0_param (L m : ℕ) : ℕ :=
  100 * 2 ^ (240 * L + 12) * (Nat.log 2 (m + 2) + 1)

theorem J0_param_pos (L m : ℕ) : 1 ≤ J0_param L m := by
  unfold J0_param
  have h1 : 1 ≤ 2 ^ (240 * L + 12) := Nat.one_le_pow _ _ (by decide)
  have h2 : 1 ≤ Nat.log 2 (m + 2) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  nlinarith

theorem J0_param_ge {L K m : ℕ} (hL : 1 ≤ L) (hK : K ≤ 4 * L) :
    20 * (61 * K + 5) ≤ J0_param L m := by
  unfold J0_param
  have hpow : 240 * L + 12 < 2 ^ (240 * L + 12) := Nat.lt_two_pow_self
  have hlog : 1 ≤ Nat.log 2 (m + 2) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have h1 : 20 * (61 * K + 5) ≤ 100 * (240 * L + 12) := by omega
  have h2 : 100 * (240 * L + 12) ≤ 100 * 2 ^ (240 * L + 12) := by omega
  nlinarith

theorem zpow_two_neg_antitone {a b : ℕ} (h : a ≤ b) :
    (2 : ℝ) ^ (-(b : ℤ)) ≤ (2 : ℝ) ^ (-(a : ℤ)) := by
  have h1 : (-(b : ℤ)) ≤ (-(a : ℤ)) := by omega
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1

theorem m_le_two_pow_log (m : ℕ) :
    (m : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (m + 2) + 1) := by
  have hlt : m + 2 < 2 ^ (Nat.log 2 (m + 2) + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 2)
  have hle : m ≤ 2 ^ (Nat.log 2 (m + 2) + 1) := by omega
  exact_mod_cast hle

theorem two_neg_half_J0_le_inv_m16 {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m) :
    (2 : ℝ) ^ (-((J0_param L m / 2 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-16 : ℤ) := by
  set J0 := J0_param L m
  set lg := Nat.log 2 (m + 2) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h16lg : 16 * lg ≤ J0 / 2 := by
    set P := 2 ^ (240 * L + 12)
    have hpow : 1 ≤ P := Nat.one_le_pow _ _ (by decide)
    have hJ : J0 = 2 * (50 * P * lg) := by dsimp only [J0, J0_param, lg, P]; ring
    rw [hJ, Nat.mul_div_cancel_left _ (by decide)]
    exact Nat.mul_le_mul_right lg (by omega)
  have hm16 : (m : ℝ) ^ (16 : ℕ) ≤ (2 : ℝ) ^ (16 * lg) := by
    calc (m : ℝ) ^ (16 : ℕ) ≤ ((2 : ℝ) ^ lg) ^ (16 : ℕ) :=
          pow_le_pow_left₀ (by positivity) (m_le_two_pow_log m) 16
      _ = (2 : ℝ) ^ (lg * 16) := by rw [← pow_mul]
      _ = (2 : ℝ) ^ (16 * lg) := by ring_nf
  have h2le : (2 : ℝ) ^ (16 * lg) ≤ (2 : ℝ) ^ (J0 / 2) :=
    pow_le_pow_right₀ (by norm_num) h16lg
  rw [zpow_neg, zpow_natCast, show (-16 : ℤ) = -((16 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  exact inv_anti₀ (by positivity) (hm16.trans h2le)

theorem two_neg_J0_le_inv_m16 {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m) :
    (2 : ℝ) ^ (-(J0_param L m : ℤ)) ≤ (m : ℝ) ^ (-16 : ℤ) := by
  refine (zpow_two_neg_antitone (Nat.div_le_self _ 2)).trans (two_neg_half_J0_le_inv_m16 hL hm)

theorem good_fibre_to_inv_m16 {L K m : ℕ} (hL : 1 ≤ L) (hK1 : 1 ≤ K) (hKL : K ≤ 4 * L)
    (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 ≤ x)
    (hpow : x ^ (2 ^ (60 * K + 4)) ≤
      (2 : ℝ) ^ (60 * K + 12) * (K : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-((J0_param L m / 2 : ℕ) : ℤ))) :
    x ≤ (m : ℝ) ^ (-16 : ℤ) := by
  set J0 := J0_param L m
  set lg := Nat.log 2 (m + 2) + 1
  set E := 2 ^ (60 * K + 4)
  have hEpos : E ≠ 0 := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hE_le : 16 * E ≤ 2 ^ (240 * L + 8) := by
    have h1 : 16 * E = 2 ^ (60 * K + 8) := by
      calc 16 * E = 2 ^ 4 * 2 ^ (60 * K + 4) := by dsimp only [E]; norm_num
        _ = 2 ^ (4 + (60 * K + 4)) := (pow_add 2 4 _).symm
        _ = 2 ^ (60 * K + 8) := by congr 1; omega
    rw [h1]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hK_le : (K : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * K) := by
    have h1 : K ≤ 2 ^ K := Nat.lt_two_pow_self.le
    calc (K : ℝ) ^ 2 ≤ ((2 : ℝ) ^ K) ^ 2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1) 2
      _ = (2 : ℝ) ^ (2 * K) := by rw [← pow_mul, mul_comm]
  have hcoeff_le : (2 : ℝ) ^ (60 * K + 12) * (K : ℝ) ^ 2 ≤ (2 : ℝ) ^ (248 * L + 12) := by
    calc (2 : ℝ) ^ (60 * K + 12) * (K : ℝ) ^ 2
        ≤ (2 : ℝ) ^ (60 * K + 12) * (2 : ℝ) ^ (2 * K) := mul_le_mul_of_nonneg_left hK_le (by positivity)
      _ = (2 : ℝ) ^ (62 * K + 12) := by rw [← pow_add]; congr 1; omega
      _ ≤ (2 : ℝ) ^ (248 * L + 12) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow_m : (m : ℝ) ^ (16 * E + 1) ≤ (2 : ℝ) ^ ((16 * E + 1) * lg) := by
    calc (m : ℝ) ^ (16 * E + 1) ≤ ((2 : ℝ) ^ lg) ^ (16 * E + 1) :=
          pow_le_pow_left₀ (by positivity) (m_le_two_pow_log m) _
      _ = (2 : ℝ) ^ (lg * (16 * E + 1)) := by rw [← pow_mul]
      _ = (2 : ℝ) ^ ((16 * E + 1) * lg) := by ring_nf
  have hexp_le : (248 * L + 12) + (16 * E + 1) * lg ≤ J0 / 2 := by
    set P8 := 2 ^ (240 * L + 8)
    have h2_12 : 2 ^ (240 * L + 12) = 16 * P8 := by
      dsimp only [P8]; rw [show 240 * L + 12 = 4 + (240 * L + 8) by omega, pow_add, show (2 : ℕ) ^ 4 = 16 by norm_num]
    have hJ : J0 / 2 = 50 * (16 * P8) * lg := by
      have : J0 = 2 * (50 * (16 * P8) * lg) := by dsimp only [J0, J0_param, lg]; rw [h2_12]; ring
      rw [this, Nat.mul_div_cancel_left _ (by decide)]
    have h248 : 248 * L + 12 ≤ 2 * P8 := by
      have hlt : 240 * L + 8 < P8 := Nat.lt_two_pow_self
      omega
    have hlg1 : 1 ≤ lg := Nat.succ_le_succ (Nat.zero_le _)
    have h2pos : 1 ≤ P8 := Nat.one_le_pow _ _ (by decide)
    rw [hJ]
    nlinarith
  have hrhs_le : (2 : ℝ) ^ (60 * K + 12) * (K : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) ≤
      ((m : ℝ) ^ (-16 : ℤ)) ^ E := by
    have hrhs_eq : ((m : ℝ) ^ (-16 : ℤ)) ^ E = ((m : ℝ) ^ (16 * E))⁻¹ := by
      rw [show (-16 : ℤ) = -((16 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow, ← pow_mul]
    rw [hrhs_eq, ← one_div, le_div_iff₀ (by positivity)]
    have hrew : (2 : ℝ) ^ (60 * K + 12) * (K : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) *
        (m : ℝ) ^ (16 * E) =
        ((2 : ℝ) ^ (60 * K + 12) * (K : ℝ) ^ 2) * (m : ℝ) ^ (16 * E + 1) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
      rw [pow_succ]; ring
    rw [hrew]
    calc ((2 : ℝ) ^ (60 * K + 12) * (K : ℝ) ^ 2) * (m : ℝ) ^ (16 * E + 1) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ))
        ≤ (2 : ℝ) ^ (248 * L + 12) * (2 : ℝ) ^ ((16 * E + 1) * lg) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hcoeff_le hpow_m (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((248 * L + 12) + (16 * E + 1) * lg) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
          rw [← pow_add]
      _ ≤ (2 : ℝ) ^ (J0 / 2) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hexp_le) (by positivity)
      _ = 1 := by
          rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
  exact le_of_pow_le_pow_left₀ hEpos (by positivity) (hpow.trans hrhs_le)

theorem pow3_le_two_pow {r : ℕ} (hr : 16 ≤ r) : 4 * (r + 1) ^ 3 ≤ 2 ^ r := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 16
    · have hk15 : k = 15 := by omega
      subst hk15; norm_num
    · have hih := ih (by omega)
      have hstep : (k + 2) ^ 3 ≤ 2 * (k + 1) ^ 3 := by
        have h1 : (k + 2) ^ 3 = (k + 1) ^ 3 + 3 * (k + 1) ^ 2 + 3 * (k + 1) + 1 := by ring
        have h2 : (k + 1) ^ 3 = (k + 1) * (k + 1) ^ 2 := by ring
        have hk16 : 16 ≤ k := by omega
        nlinarith
      calc 4 * (k + 1 + 1) ^ 3 = 4 * (k + 2) ^ 3 := by ring
        _ ≤ 4 * (2 * (k + 1) ^ 3) := Nat.mul_le_mul_left 4 hstep
        _ = (4 * (k + 1) ^ 3) * 2 := by ring
        _ ≤ 2 ^ k * 2 := Nat.mul_le_mul_right 2 hih
        _ = 2 ^ (k + 1) := (pow_succ 2 k).symm

theorem pow7_le_two_pow {r : ℕ} (hr : 40 ≤ r) : (r + 1) ^ 7 ≤ 2 ^ r := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 40
    · have hk39 : k = 39 := by omega
      subst hk39; norm_num
    · have hih := ih (by omega)
      have h10 : 10 * (k + 2) ≤ 11 * (k + 1) := by omega
      have h10_7 : (10 * (k + 2)) ^ 7 ≤ (11 * (k + 1)) ^ 7 := Nat.pow_le_pow_left h10 7
      have hnum : 11 ^ 7 ≤ 2 * 10 ^ 7 := by norm_num
      have hstep : (k + 2) ^ 7 ≤ 2 * (k + 1) ^ 7 := by
        have h1 : 10 ^ 7 * (k + 2) ^ 7 ≤ 11 ^ 7 * (k + 1) ^ 7 := by
          simpa [mul_pow] using h10_7
        have h2 : 11 ^ 7 * (k + 1) ^ 7 ≤ 2 * 10 ^ 7 * (k + 1) ^ 7 := Nat.mul_le_mul_right _ hnum
        have h3 : 10 ^ 7 * (k + 2) ^ 7 ≤ 10 ^ 7 * (2 * (k + 1) ^ 7) := by linarith
        exact Nat.le_of_mul_le_mul_left h3 (by norm_num)
      calc (k + 1 + 1) ^ 7 = (k + 2) ^ 7 := by ring
        _ ≤ 2 * (k + 1) ^ 7 := hstep
        _ = (k + 1) ^ 7 * 2 := by ring
        _ ≤ 2 ^ k * 2 := Nat.mul_le_mul_right 2 hih
        _ = 2 ^ (k + 1) := (pow_succ 2 k).symm

theorem exists_M0_for_params (L S : ℕ) (_hL : 1 ≤ L) :
    ∃ M0 : ℕ, 16 ≤ M0 ∧ ∀ m : ℕ, M0 ≤ m →
      4000 * L * (J0_param L m) ^ 2 ≤ m ∧ S ≤ J0_param L m := by
  set C := 4000 * L * (100 * 2 ^ (240 * L + 12)) ^ 2 + S + 16
  refine ⟨2 ^ (C + 16), ?_, fun m hm => ?_⟩
  · exact le_trans (by norm_num : 16 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by decide) (by omega))
  · set r := Nat.log 2 (m + 2)
    have hr_ge : C + 16 ≤ r := by
      have hle : 2 ^ (C + 16) ≤ m + 2 := by omega
      exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : m + 2 ≠ 0)).mpr hle
    have h2r_le : 2 ^ r ≤ m + 2 := Nat.pow_log_le_self 2 (by omega : m + 2 ≠ 0)
    have hpow3 := pow3_le_two_pow (r := r) (by omega)
    have hC_le : 4 * (4000 * L * (100 * 2 ^ (240 * L + 12)) ^ 2) * (r + 1) ^ 2 ≤ 4 * (r + 1) ^ 3 := by
      have h1 : 4000 * L * (100 * 2 ^ (240 * L + 12)) ^ 2 ≤ r + 1 := by dsimp only [C] at hr_ge; omega
      have h2 := Nat.mul_le_mul_right ((r + 1) ^ 2) h1
      calc 4 * (4000 * L * (100 * 2 ^ (240 * L + 12)) ^ 2) * (r + 1) ^ 2
          = 4 * ((4000 * L * (100 * 2 ^ (240 * L + 12)) ^ 2) * (r + 1) ^ 2) := by ring
        _ ≤ 4 * ((r + 1) * (r + 1) ^ 2) := Nat.mul_le_mul_left 4 h2
        _ = 4 * (r + 1) ^ 3 := by ring
    have h1 : 4000 * L * (J0_param L m) ^ 2 ≤ m := by
      have hJ : 4000 * L * (J0_param L m) ^ 2 =
          4000 * L * (100 * 2 ^ (240 * L + 12)) ^ 2 * (r + 1) ^ 2 := by
        unfold J0_param; dsimp only [r]; ring
      rw [hJ]
      have h4 : 4 * (4000 * L * (100 * 2 ^ (240 * L + 12)) ^ 2 * (r + 1) ^ 2) ≤ m + 2 := by
        have : 4 * (4000 * L * (100 * 2 ^ (240 * L + 12)) ^ 2 * (r + 1) ^ 2) =
            4 * (4000 * L * (100 * 2 ^ (240 * L + 12)) ^ 2) * (r + 1) ^ 2 := by ring
        omega
      have hm_ge2 : 2 ≤ m := by
        have : 2 ^ 16 ≤ 2 ^ (C + 16) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega
    have h2 : S ≤ J0_param L m := by
      unfold J0_param
      have h1' : 1 ≤ 2 ^ (240 * L + 12) := Nat.one_le_pow _ _ (by decide)
      have hSr : S ≤ r + 1 := by dsimp only [C] at hr_ge; omega
      have h100 : 1 ≤ 100 * 2 ^ (240 * L + 12) := by omega
      nlinarith
    exact ⟨h1, h2⟩

theorem exists_M1_for_log6_over_m (D : ℕ) :
    ∃ M1 : ℕ, 16 ≤ M1 ∧ ∀ m : ℕ, M1 ≤ m →
      D * (Nat.log 2 (2 * m + 2) + 1) ^ 6 ≤ m := by
  refine ⟨2 ^ (4 * D + 40), ?_, fun m hm => ?_⟩
  · exact le_trans (by norm_num : 16 ≤ 2 ^ 40) (Nat.pow_le_pow_right (by decide) (by omega))
  · set r := Nat.log 2 (2 * m + 2)
    have hr_ge : 4 * D + 40 ≤ r := by
      have hle : 2 ^ (4 * D + 40) ≤ 2 * m + 2 := by omega
      exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : 2 * m + 2 ≠ 0)).mpr hle
    have h2r_le : 2 ^ r ≤ 2 * m + 2 := Nat.pow_log_le_self 2 (by omega : 2 * m + 2 ≠ 0)
    have hpow7 := pow7_le_two_pow (r := r) (by omega)
    have h4D : 4 * D ≤ r + 1 := by omega
    have hmul : 4 * (D * (r + 1) ^ 6) ≤ (r + 1) ^ 7 := by
      calc 4 * (D * (r + 1) ^ 6) = (4 * D) * (r + 1) ^ 6 := by ring
        _ ≤ (r + 1) * (r + 1) ^ 6 := Nat.mul_le_mul_right _ h4D
        _ = (r + 1) ^ 7 := by ring
    have hm16 : 16 ≤ m := le_trans (by norm_num : 16 ≤ 2 ^ 40)
      (le_trans (Nat.pow_le_pow_right (by decide) (by omega : 40 ≤ 4 * D + 40)) hm)
    omega

end ParameterAndAsymptotics

section TinyBadAndCollision

def TinyBadPoly (m L J0 : ℕ) (F : F2Poly) : Prop :=
  F = 0 ∨ F.natDegree < m - J0 ∨ J0 < (sqfullPartK F).natDegree ∨
    m / (160 * L) < (j0SmoothSqfK J0 F).natDegree

theorem sqfull_monicDeg_F2_tail (d J0 : ℕ) :
    letI : Fintype (MonicDegK F2 d) := fintypeMonicDegK F2 d
    (((Finset.univ : Finset (MonicDegK F2 d)).filter
      (fun M => J0 < (sqfullPartK M.1).natDegree)).card : ℝ) / (2 : ℝ) ^ d ≤
      (13 : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
  let _ : Fintype (MonicDegK F2 d) := fintypeMonicDegK F2 d
  have h := sqfull_monicDegK_tail (K := F2) d J0
  have hq : (qK F2 : ℝ) = 2 := by unfold qK; norm_num
  rw [hq] at h
  refine h.trans ?_
  have hsqrt : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hr_eq : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
  have hr_le : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 5 / 7 := by
    rw [hr_eq]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 5) hsqrt
    linarith [show ((7 / 5 : ℝ))⁻¹ = 5 / 7 by norm_num]
  have hden_ge : (2 / 7 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
  have hinv_le : (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 7 / 2 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 7) hden_ge
    linarith [show ((2 / 7 : ℝ))⁻¹ = 7 / 2 by norm_num]
  have hsq_le : (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 ≤ 13 := by
    have h1 : (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 ≤ (7 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv_le 2
    linarith [show (7 / 2 : ℝ) ^ 2 = 49 / 4 by norm_num]
  have hexp_le : (2 : ℝ) ^ (-(J0 : ℝ) / 2) ≤ (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
    rw [← Real.rpow_intCast (2 : ℝ) (-((J0 / 2 : ℕ) : ℤ))]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hdiv : 2 * (J0 / 2) ≤ J0 := Nat.mul_div_le J0 2
    have hdivR : (2 : ℝ) * ((J0 / 2 : ℕ) : ℝ) ≤ (J0 : ℝ) := by exact_mod_cast hdiv
    rw [Int.cast_neg, Int.cast_natCast]; linarith
  exact mul_le_mul hsq_le hexp_le (by positivity) (by norm_num)

theorem rankin_smooth_monicDeg_F2_tail {m L J0 : ℕ} (hL : 1 ≤ L) (hJ0 : 1 ≤ J0)
    (hm : 4000 * L * J0 ^ 2 ≤ m) (d : ℕ) :
    letI : Fintype (MonicDegK F2 d) := fintypeMonicDegK F2 d
    (((Finset.univ : Finset (MonicDegK F2 d)).filter
      (fun M => m / (160 * L) < (j0SmoothSqfK J0 M.1).natDegree)).card : ℝ) / (2 : ℝ) ^ d ≤
      (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
  let _ : Fintype (MonicDegK F2 d) := fintypeMonicDegK F2 d
  set α : ℝ := 1 / (2 * (J0 : ℝ))
  have hJ0_pos : (0 : ℝ) < (J0 : ℝ) := by exact_mod_cast hJ0
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have h := rankin_j0_smooth_tail_K (K := F2) d J0 (m / (160 * L)) hα_pos
  have hq : (qK F2 : ℝ) = 2 := by unfold qK; norm_num
  rw [hq] at h
  refine h.trans ?_
  have hαJ : α * (J0 : ℝ) = 1 / 2 := by dsimp only [α]; field_simp [hJ0_pos.ne']
  have h2half : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
  have hexp_le : Real.exp ((J0 : ℝ) * (2 : ℝ) ^ (α * (J0 : ℝ))) ≤ (2 : ℝ) ^ (3 * (J0 : ℝ)) := by
    rw [hαJ]
    have h1 : (J0 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (J0 : ℝ) := by nlinarith
    have h2 : Real.exp ((J0 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) ≤ Real.exp (2 * (J0 : ℝ)) :=
      Real.exp_le_exp.mpr h1
    have he1 : Real.exp 1 ≤ 2.8 := (Real.exp_one_lt_d9.trans (by norm_num)).le
    have he2 : Real.exp 2 ≤ 8 := by
      rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have hsq : (Real.exp 1) ^ 2 ≤ (2.8 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 2
      linarith [show (2.8 : ℝ) ^ 2 = 7.84 by norm_num]
    have h3 : Real.exp (2 * (J0 : ℝ)) ≤ (2 : ℝ) ^ (3 * (J0 : ℝ)) := by
      rw [mul_comm (2 : ℝ) (J0 : ℝ), Real.exp_nat_mul, show (3 : ℝ) * (J0 : ℝ) = ((3 * J0 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, show (2 : ℝ) ^ (3 * J0) = (8 : ℝ) ^ J0 by
          rw [pow_mul]; norm_num]
      exact pow_le_pow_left₀ (Real.exp_pos 2).le he2 J0
    exact h2.trans h3
  have hD0_ge : 24 * J0 ^ 2 ≤ m / (160 * L) := by
    have hmul : 160 * L * (24 * J0 ^ 2) ≤ m := by
      calc 160 * L * (24 * J0 ^ 2) = 3840 * L * J0 ^ 2 := by ring
        _ ≤ 4000 * L * J0 ^ 2 := by nlinarith
        _ ≤ m := hm
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 160 * L)).mpr (by linarith)
  have hD0_R : (24 : ℝ) * (J0 : ℝ) ^ 2 ≤ ((m / (160 * L) : ℕ) : ℝ) := by exact_mod_cast hD0_ge
  have hneg_le : -α * ((m / (160 * L) : ℕ) : ℝ) + 3 * (J0 : ℝ) ≤ -((J0 / 2 : ℕ) : ℝ) := by
    have h1 : (12 : ℝ) * (J0 : ℝ) ≤ α * ((m / (160 * L) : ℕ) : ℝ) := by
      dsimp only [α]
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (J0 : ℝ))]
      nlinarith
    have hdiv : ((J0 / 2 : ℕ) : ℝ) ≤ (J0 : ℝ) := by exact_mod_cast Nat.div_le_self J0 2
    linarith
  calc (2 : ℝ) ^ (-α * ((m / (160 * L) : ℕ) : ℝ)) * Real.exp ((J0 : ℝ) * (2 : ℝ) ^ (α * (J0 : ℝ)))
      ≤ (2 : ℝ) ^ (-α * ((m / (160 * L) : ℕ) : ℝ)) * (2 : ℝ) ^ (3 * (J0 : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (2 : ℝ) ^ (-α * ((m / (160 * L) : ℕ) : ℝ) + 3 * (J0 : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hneg_le
    _ = (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
        rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]

theorem card_tinyBad_le {m L J0 : ℕ} (hL : 1 ≤ L) (hJ0 : 1 ≤ J0)
    (hm : 4000 * L * J0 ^ 2 ≤ m) {a0 : F2Poly} (ha0 : a0.natDegree ≤ m) :
    letI : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
    (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter
      (fun u => TinyBadPoly m L J0 (a0 + u.1))).card : ℝ) / (2 : ℝ) ^ m ≤
      (16 : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
  let _ : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
  have hJ0_le_m : J0 ≤ m := by
    have : J0 ≤ J0 ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) J0
    nlinarith
  rcases f2_eq_zero_or_one (a0.coeff m) with hc0 | hc1
  · -- Case 1: a0.coeff m = 0, so a0 ∈ degreeLT F2 m, hence u ↦ a0 + u is a bijection on degreeLT F2 m
    have ha0_mem : a0 ∈ Polynomial.degreeLT F2 m := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      by_cases hjm : j = m
      · subst hjm; exact hc0
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    let a0' : Polynomial.degreeLT F2 m := ⟨a0, ha0_mem⟩
    have hcard_eq : ((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter
        (fun u => TinyBadPoly m L J0 (a0 + u.1))).card =
        ((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter
          (fun v => TinyBadPoly m L J0 v.1)).card := by
      refine Finset.card_bij (fun u _ => a0' + u) ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
      · intro u1 _ u2 _ h; exact add_left_cancel h
      · intro v hv
        refine ⟨a0' + v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have heq : a0 + (a0' + v).1 = v.1 := by
            change a0 + (a0 + v.1) = v.1
            rw [← add_assoc, add_self_polyK, zero_add]
          rw [heq]; exact (Finset.mem_filter.mp hv).2
        · apply Subtype.ext; change a0 + (a0 + v.1) = v.1
          rw [← add_assoc, add_self_polyK, zero_add]
    rw [hcard_eq]
    -- Split into deg < m - J0 (at most 2^(m - J0)) and deg = d ∈ [m - J0, m - 1]
    set Sbad := (Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun v => TinyBadPoly m L J0 v.1)
    set Slow := Sbad.filter (fun v => v.1 = 0 ∨ v.1.natDegree < m - J0)
    set Shi := Sbad.filter (fun v => ¬ (v.1 = 0 ∨ v.1.natDegree < m - J0))
    have hsplit : Sbad.card ≤ Slow.card + Shi.card := by
      have hsub : Sbad ⊆ Slow ∪ Shi := fun v hv => by
        by_cases h : v.1 = 0 ∨ v.1.natDegree < m - J0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hSlow_card : Slow.card ≤ 2 ^ (m - J0) := by
      let _ : Fintype (Polynomial.degreeLT F2 (m - J0)) := fintypeDegreeLTK F2 (m - J0)
      have hsub : Slow.card ≤ (Finset.univ : Finset (Polynomial.degreeLT F2 (m - J0))).card := by
        refine Finset.card_le_card_of_injOn
          (fun v => if h : v.1 ∈ Polynomial.degreeLT F2 (m - J0) then ⟨v.1, h⟩ else ⟨0, by simp⟩)
          (fun _ _ => Finset.mem_univ _) ?_
        intro v1 hv1 v2 hv2 heq
        have hm1 : v1.1 ∈ Polynomial.degreeLT F2 (m - J0) := by
          rw [Polynomial.mem_degreeLT]
          rcases (Finset.mem_filter.mp hv1).2 with h0 | hlt
          · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · by_cases h0' : v1.1 = 0
            · rw [h0', Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_eq_natDegree h0']; exact WithBot.coe_lt_coe.mpr hlt
        have hm2 : v2.1 ∈ Polynomial.degreeLT F2 (m - J0) := by
          rw [Polynomial.mem_degreeLT]
          rcases (Finset.mem_filter.mp hv2).2 with h0 | hlt
          · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · by_cases h0' : v2.1 = 0
            · rw [h0', Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_eq_natDegree h0']; exact WithBot.coe_lt_coe.mpr hlt
        simp only [dite_eq_left hm1, dite_eq_left hm2] at heq
        exact Subtype.ext (congrArg (Subtype.val : Polynomial.degreeLT F2 (m - J0) → F2Poly) heq)
      refine hsub.trans_eq ?_
      rw [Finset.card_univ, card_degreeLTK]; unfold qK; norm_num
    have hShi_card : (Shi.card : ℝ) ≤ (14 : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) * (2 : ℝ) ^ m := by
      -- Partition Shi by d = v.1.natDegree ∈ Finset.range m
      have hcov : Shi ⊆ (Finset.range m).biUnion (fun d => Shi.filter (fun v => v.1.natDegree = d)) := by
        intro v hv
        have hne : v.1 ≠ 0 := fun h0 => (Finset.mem_filter.mp hv).2 (Or.inl h0)
        have hlt := natDegree_lt_of_mem_degreeLTK v.2 hne
        exact Finset.mem_biUnion.mpr ⟨v.1.natDegree, Finset.mem_range.mpr hlt, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
      have hle_sum : (Shi.card : ℝ) ≤ ∑ d ∈ Finset.range m, ((Shi.filter (fun v => v.1.natDegree = d)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      have hd_le : ∀ d ∈ Finset.range m,
          ((Shi.filter (fun v => v.1.natDegree = d)).card : ℝ) ≤
            (14 : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) * (2 : ℝ) ^ d := fun d _ => by
        let _ : Fintype (MonicDegK F2 d) := fintypeMonicDegK F2 d
        set Fd := Shi.filter (fun v => v.1.natDegree = d)
        set Msq := (Finset.univ : Finset (MonicDegK F2 d)).filter (fun M => J0 < (sqfullPartK M.1).natDegree)
        set Msm := (Finset.univ : Finset (MonicDegK F2 d)).filter (fun M => m / (160 * L) < (j0SmoothSqfK J0 M.1).natDegree)
        have hcard_le : Fd.card ≤ (Msq ∪ Msm).card := by
          refine Finset.card_le_card_of_injOn
            (fun v => if h : v.1.Monic ∧ v.1.natDegree = d then ⟨v.1, h⟩ else ⟨Polynomial.X ^ d, Polynomial.monic_X_pow d, Polynomial.natDegree_X_pow d⟩)
            ?_ ?_
          · intro v hv
            have h1 := Finset.mem_filter.mp hv
            have h2 := Finset.mem_filter.mp h1.1
            have h3 := Finset.mem_filter.mp h2.1
            have hne : v.1 ≠ 0 := fun h0 => h2.2 (Or.inl h0)
            have hcond : v.1.Monic ∧ v.1.natDegree = d := ⟨monic_of_ne_zero_F2 hne, h1.2⟩
            dsimp only; rw [dite_eq_left hcond]
            rcases h3.2 with h0 | hlt | hsq | hsm
            · exact absurd (Or.inl h0) h2.2
            · exact absurd (Or.inr hlt) h2.2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm⟩)
          · intro v1 hv1 v2 hv2 heq
            have h1 := Finset.mem_filter.mp hv1
            have h2 := Finset.mem_filter.mp hv2
            have hc1 : v1.1.Monic ∧ v1.1.natDegree = d := ⟨monic_of_ne_zero_F2 (fun h0 => (Finset.mem_filter.mp h1.1).2 (Or.inl h0)), h1.2⟩
            have hc2 : v2.1.Monic ∧ v2.1.natDegree = d := ⟨monic_of_ne_zero_F2 (fun h0 => (Finset.mem_filter.mp h2.1).2 (Or.inl h0)), h2.2⟩
            simp only [dite_eq_left hc1, dite_eq_left hc2] at heq
            exact Subtype.ext (congrArg (Subtype.val : MonicDegK F2 d → F2Poly) heq)
        have hsq := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)).mp (sqfull_monicDeg_F2_tail d J0)
        have hsm := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)).mp (rankin_smooth_monicDeg_F2_tail hL hJ0 hm d)
        have hcu : (Fd.card : ℝ) ≤ (Msq.card : ℝ) + (Msm.card : ℝ) := by
          exact_mod_cast hcard_le.trans (Finset.card_union_le Msq Msm)
        linarith
      refine hle_sum.trans ((Finset.sum_le_sum hd_le).trans ?_)
      rw [← Finset.mul_sum]
      have hgeom : (∑ d ∈ Finset.range m, (2 : ℝ) ^ d) ≤ (2 : ℝ) ^ m := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
        linarith
      exact mul_le_mul_of_nonneg_left hgeom (by positivity)
    have hSlow_R : (Slow.card : ℝ) ≤ (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) * (2 : ℝ) ^ m := by
      have h1 : (Slow.card : ℝ) ≤ (2 : ℝ) ^ (m - J0) := by exact_mod_cast hSlow_card
      refine h1.trans ?_
      have h2 : (2 : ℝ) ^ (m - J0) = (2 : ℝ) ^ (-(J0 : ℤ)) * (2 : ℝ) ^ m := by
        rw [zpow_neg, zpow_natCast, ← zpow_natCast (2 : ℝ) m, ← zpow_natCast (2 : ℝ) (m - J0),
          show ((m - J0 : ℕ) : ℤ) = -(J0 : ℤ) + (m : ℤ) by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          zpow_neg, zpow_natCast]
      rw [h2]
      exact mul_le_mul_of_nonneg_right (zpow_two_neg_antitone (Nat.div_le_self J0 2)) (by positivity)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    have hspR : (Sbad.card : ℝ) ≤ (Slow.card : ℝ) + (Shi.card : ℝ) := by exact_mod_cast hsplit
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) * (2 : ℝ) ^ m := by positivity
    linarith
  · -- Case 2: a0.coeff m = 1, so u ↦ a0 + u is a bijection degreeLT F2 m ≃ MonicDegK F2 m
    let _ : Fintype (MonicDegK F2 m) := fintypeMonicDegK F2 m
    set Sbad := (Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun u => TinyBadPoly m L J0 (a0 + u.1))
    set Msq := (Finset.univ : Finset (MonicDegK F2 m)).filter (fun M => J0 < (sqfullPartK M.1).natDegree)
    set Msm := (Finset.univ : Finset (MonicDegK F2 m)).filter (fun M => m / (160 * L) < (j0SmoothSqfK J0 M.1).natDegree)
    have hmon_of : ∀ u : Polynomial.degreeLT F2 m, (a0 + u.1).Monic ∧ (a0 + u.1).natDegree = m := fun u => by
      have hu_m : u.1.coeff m = 0 :=
        (Polynomial.degree_lt_iff_coeff_zero u.1 m).mp (Polynomial.mem_degreeLT.mp u.2) m le_rfl
      have hcm : (a0 + u.1).coeff m = 1 := by rw [Polynomial.coeff_add, hc1, hu_m, add_zero]
      have hdeg_le : (a0 + u.1).natDegree ≤ m := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ha0 ?_)
        by_cases h0 : u.1 = 0
        · rw [h0, Polynomial.natDegree_zero]; omega
        · exact (natDegree_lt_of_mem_degreeLTK u.2 h0).le
      have hdeg_ge : m ≤ (a0 + u.1).natDegree :=
        Polynomial.le_natDegree_of_ne_zero (by rw [hcm]; exact one_ne_zero)
      have hdeg : (a0 + u.1).natDegree = m := by omega
      exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcm], hdeg⟩
    have hcard_le : Sbad.card ≤ (Msq ∪ Msm).card := by
      refine Finset.card_le_card_of_injOn (fun u => ⟨a0 + u.1, hmon_of u⟩) ?_ ?_
      · intro u hu
        have hm1 := hmon_of u
        rcases (Finset.mem_filter.mp hu).2 with h0 | hlt | hsq | hsm
        · exact absurd h0 hm1.1.ne_zero
        · omega
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm⟩)
      · intro u1 _ u2 _ heq
        have hadd : a0 + u1.1 = a0 + u2.1 := congrArg Subtype.val heq
        exact Subtype.ext (add_left_cancel hadd)
    have hsq := sqfull_monicDeg_F2_tail m J0
    have hsm := rankin_smooth_monicDeg_F2_tail hL hJ0 hm m
    have hcu : (Sbad.card : ℝ) / (2 : ℝ) ^ m ≤ (Msq.card : ℝ) / (2 : ℝ) ^ m + (Msm.card : ℝ) / (2 : ℝ) ^ m := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hcard_le.trans (Finset.card_union_le Msq Msm)
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by positivity
    linarith

theorem collision_density_le {m J0 : ℕ} (F a : F2Poly) (hF0 : F ≠ 0) (hFdeg : F.natDegree ≤ m) :
    letI : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
    (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter
      (fun u => ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧ P ∣ F ∧ P ∣ a + u.1)).card : ℝ) /
      (2 : ℝ) ^ m ≤ (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := by
  let _ : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
  set S := (irredSuppK F).filter (fun P => J0 < P.natDegree)
  set T := (Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter
    (fun u => ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧ P ∣ F ∧ P ∣ a + u.1)
  have hcov : T ⊆ S.biUnion (fun P => (Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun u => P ∣ a + u.1)) := by
    intro u hu
    obtain ⟨P, hPirr, hPgt, hPF, hPu⟩ := (Finset.mem_filter.mp hu).2
    have hPm := monic_of_ne_zero_F2 hPirr.ne_zero
    have hPmem : P ∈ S := Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff hF0).mpr ⟨hPm, hPirr, hPF⟩, hPgt⟩
    exact Finset.mem_biUnion.mpr ⟨P, hPmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPu⟩⟩
  have hcard_le : (T.card : ℝ) ≤ ∑ P ∈ S,
      (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun u => P ∣ a + u.1)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hterm : ∀ P ∈ S,
      (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun u => P ∣ a + u.1)).card : ℝ) ≤
        (2 : ℝ) ^ m * (2 : ℝ) ^ (-(J0 : ℤ)) := fun P hP => by
    have h1 := Finset.mem_filter.mp hP
    have hPm := monic_of_mem_irredSuppK h1.1
    have hPpr := prime_of_mem_irredSuppK h1.1
    have hPF := (mem_irredSuppK_iff hF0).mp h1.1 |>.2.2
    have hPdeg : P.natDegree ≤ m := (Polynomial.natDegree_le_of_dvd hPF hF0).trans hFdeg
    have hEq := card_degreeLT_one_linear_dvd (N := m) (A := 1) (r := a) {P}
      (fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact hPm)
      (fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact hPpr)
      (fun Q hQ h1d => by rw [Finset.mem_singleton.mp hQ] at h1d; exact hPpr.not_isUnit (isUnit_of_dvd_one h1d))
      (by simpa using hPdeg)
    have hrew : (Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun u => P ∣ a + u.1) =
        (Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun t => (∏ Q ∈ ({P} : Finset F2Poly), Q) ∣ 1 * t.1 + a) := by
      ext u; simp [add_comm]
    rw [hrew, hEq]
    unfold oneSelbergG
    rw [Finset.prod_singleton, one_div, ← zpow_natCast (2 : ℝ) P.natDegree, ← zpow_neg]
    exact mul_le_mul_of_nonneg_left (zpow_two_neg_antitone h1.2.le) (by positivity)
  have hScard : S.card ≤ m := by
    have hsub : S ⊆ irredSuppK F := Finset.filter_subset _ _
    have hdeg1 : ∀ P ∈ S, 1 ≤ P.natDegree := fun P hP => by
      have h := (Finset.mem_filter.mp hP).2; omega
    have hsum1 : S.card ≤ ∑ P ∈ S, P.natDegree := by
      calc S.card = ∑ _P ∈ S, 1 := by simp
        _ ≤ ∑ P ∈ S, P.natDegree := Finset.sum_le_sum hdeg1
    have hprod_dvd : (∏ P ∈ S, P) ∣ F :=
      (prod_monic_primes_dvd_iff_K (fun P hP => monic_of_mem_irredSuppK (hsub hP))
        (fun P hP => prime_of_mem_irredSuppK (hsub hP)) F).mpr
        (fun P hP => ((mem_irredSuppK_iff hF0).mp (hsub hP)).2.2)
    have hsum_le : (∑ P ∈ S, P.natDegree) ≤ F.natDegree := by
      rw [← Polynomial.natDegree_prod_of_monic S (fun P => P) (fun P hP => monic_of_mem_irredSuppK (hsub hP))]
      exact Polynomial.natDegree_le_of_dvd hprod_dvd hF0
    omega
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  calc (T.card : ℝ)
      ≤ ∑ _P ∈ S, (2 : ℝ) ^ m * (2 : ℝ) ^ (-(J0 : ℤ)) := hcard_le.trans (Finset.sum_le_sum hterm)
    _ = (S.card : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(J0 : ℤ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(J0 : ℤ))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) (by positivity)
    _ = (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) * (2 : ℝ) ^ m := by ring

theorem hasLargePrime_sigmaEquiv_iff (m J : ℕ) (F : F2Poly) :
    HasLargePrime m J (sigmaEquiv F) ↔ HasLargePrime m J F := by
  have himp : ∀ G : F2Poly, HasLargePrime m J G → HasLargePrime m J (sigmaEquiv G) := fun G hG => by
    obtain ⟨S, P, hEq, hSm, hSd, hPm, hPi, hPd⟩ := hG
    refine ⟨sigmaEquiv S, sigmaEquiv P, ?_, (sigmaEquiv_monic_iff S).mpr hSm, ?_,
      (sigmaEquiv_monic_iff P).mpr hPm, (sigmaEquiv_irreducible_iff P).mpr hPi, ?_⟩
    · rw [hEq, map_mul]
    · rwa [sigmaEquiv_natDegree]
    · rwa [sigmaEquiv_natDegree]
  exact ⟨fun h => by simpa [sigmaEquiv_invol] using himp (sigmaEquiv F) h, himp F⟩

theorem no_large_prime_of_not_hasLargePrime {m J : ℕ} {F : F2Poly}
    (hFm : F.Monic) (hFd : F.natDegree ≤ m) (hn : ¬ HasLargePrime m J F) :
    ∀ P ∈ irredSuppK F, P.natDegree < m - J := by
  intro P hP
  by_contra hge; push Not at hge
  apply hn
  have hPm := monic_of_mem_irredSuppK hP
  have hPi := irreducible_of_mem_irredSuppK hP
  have hPF := ((mem_irredSuppK_iff hFm.ne_zero).mp hP).2.2
  set S := F /ₘ P
  have hSP : F = S * P := by
    have h := Polynomial.modByMonic_add_div F P
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hPF, zero_add] at h
    rw [mul_comm]; exact h.symm
  have hSm : S.Monic := monic_of_ne_zero_F2 (fun h0 => hFm.ne_zero (by rw [hSP, h0, zero_mul]))
  have hSd : S.natDegree ≤ J := by
    have h := congrArg Polynomial.natDegree hSP
    rw [Polynomial.natDegree_mul hSm.ne_zero hPm.ne_zero] at h
    omega
  exact ⟨S, P, hSP, hSm, hSd, hPm, hPi, hge⟩

theorem exists_gt_J0_prime_of_not_tinyBad {m L J0 : ℕ} (hL : 1 ≤ L) (hJ0 : 1 ≤ J0)
    (hm : 4000 * L * J0 ^ 2 ≤ m) {F : F2Poly} (hnt : ¬ TinyBadPoly m L J0 F) :
    ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧ P ∣ F := by
  unfold TinyBadPoly at hnt; push Not at hnt
  obtain ⟨hF0, hFlo, hsqf, hsm⟩ := hnt
  have hFm := monic_of_ne_zero_F2 hF0
  have hfac := monic_eq_sqfreePartK_mul_sqfullPartK hFm
  have hdeg_split : F.natDegree = (sqfreePartK F).natDegree + (sqfullPartK F).natDegree := by
    rw [← Polynomial.natDegree_mul (sqfreePartK_monic F).ne_zero (sqfullPartK_monic F).ne_zero, ← hfac]
  have hsqf_deg : (sqfreePartK F).natDegree = ∑ P ∈ irredSuppK (sqfreePartK F), P.natDegree := by
    have hprod : sqfreePartK F = ∏ P ∈ irredSuppK (sqfreePartK F), P := by
      have hset : (irredSuppK F).filter (fun P => multK F P = 1) = irredSuppK (sqfreePartK F) := by
        ext P; simp only [Finset.mem_filter, mem_irredSuppK_sqfreePartK]
      rw [← hset]; rfl
    conv_lhs => rw [hprod]
    exact Polynomial.natDegree_prod_of_monic _ (fun P => P) (fun P hP => monic_of_mem_irredSuppK hP)
  have hsm_deg : (j0SmoothSqfK J0 F).natDegree =
      ∑ P ∈ (irredSuppK (sqfreePartK F)).filter (fun P => P.natDegree ≤ J0), P.natDegree := by
    unfold j0SmoothSqfK
    exact Polynomial.natDegree_prod_of_monic _ (fun P => P)
      (fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
  have hsplit := Finset.sum_filter_add_sum_filter_not (irredSuppK (sqfreePartK F))
    (fun P => P.natDegree ≤ J0) (fun P : F2Poly => P.natDegree)
  set big := (irredSuppK (sqfreePartK F)).filter (fun P => ¬ P.natDegree ≤ J0)
  have hbig_pos : 0 < ∑ P ∈ big, P.natDegree := by
    have h1 : J0 ≤ J0 ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) J0
    have h2 : 4000 * J0 ≤ m := by nlinarith
    have h3 : m / (160 * L) ≤ m / 160 := Nat.div_le_div_left (by omega) (by omega)
    set s1 := ∑ P ∈ (irredSuppK (sqfreePartK F)).filter (fun P => P.natDegree ≤ J0), P.natDegree
    set s2 := ∑ P ∈ big, P.natDegree
    have hs12 : s1 + s2 = (sqfreePartK F).natDegree := by rw [hsqf_deg]; exact hsplit
    omega
  have hbig_ne : big.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hbig_pos
    omega
  obtain ⟨P, hP⟩ := hbig_ne
  have hm1 := Finset.mem_filter.mp hP
  have hPF_mem := (mem_irredSuppK_sqfreePartK.mp hm1.1).1
  refine ⟨P, irreducible_of_mem_irredSuppK hPF_mem, by omega, ((mem_irredSuppK_iff hF0).mp hPF_mem).2.2⟩

noncomputable def sigmaDegLTEquiv (m : ℕ) :
    Polynomial.degreeLT F2 m ≃ Polynomial.degreeLT F2 m where
  toFun x := ⟨sigmaEquiv x.1, by
    rw [Polynomial.mem_degreeLT]
    by_cases h0 : x.1 = 0
    · rw [h0, map_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hs0 : sigmaEquiv x.1 ≠ 0 := by intro h; exact h0 (sigmaEquiv.injective (h.trans (map_zero _).symm))
      rw [Polynomial.degree_eq_natDegree hs0, sigmaEquiv_natDegree]
      exact WithBot.coe_lt_coe.mpr (natDegree_lt_of_mem_degreeLTK x.2 h0)⟩
  invFun x := ⟨sigmaEquiv x.1, by
    rw [Polynomial.mem_degreeLT]
    by_cases h0 : x.1 = 0
    · rw [h0, map_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hs0 : sigmaEquiv x.1 ≠ 0 := by intro h; exact h0 (sigmaEquiv.injective (h.trans (map_zero _).symm))
      rw [Polynomial.degree_eq_natDegree hs0, sigmaEquiv_natDegree]
      exact WithBot.coe_lt_coe.mpr (natDegree_lt_of_mem_degreeLTK x.2 h0)⟩
  left_inv x := Subtype.ext (sigmaEquiv_invol x.1)
  right_inv x := Subtype.ext (sigmaEquiv_invol x.1)

end TinyBadAndCollision

end F2tQ4b1
