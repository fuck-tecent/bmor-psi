import Conjectures.Goldbach.PcFixedShiftApDistribution.Spacing
import Conjectures.Goldbach.PcFixedShiftApDistribution.Divisor

noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

def saving (b k : ℕ) := (b:ℝ)^(-(k:ℝ)/50)

variable {b X D H Y n k L r : ℕ} {U C : ℝ} {m : ℕ → ℕ}

theorem large_rate (hb : 100 ≤ b) (h : k ≤ n) :
    ((b:ℝ)^n)^(-(99/100):ℝ) * ((b:ℝ)^(12/25:ℝ))^(2*n+3) ≤
      (b:ℝ)^2 * saving b k := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hp : (0:ℝ) < b := by positivity
  rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add hp,saving,← Real.rpow_natCast (b:ℝ) 2,← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hb'
  push_cast
  linarith [show (k:ℝ) ≤ n by exact_mod_cast h,Nat.cast_nonneg (α := ℝ) n]

theorem small_rate (hb : 100 ≤ b) (h : n < k) :
    (b:ℝ)^(2*n+3) * (((b:ℝ)^k)^4)⁻¹ ≤ (b:ℝ)^2 * saving b k := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hp : (0:ℝ) < b := by positivity
  rw [← pow_mul,← Real.rpow_natCast (b:ℝ) (k*4),← Real.rpow_neg hp.le,
    ← Real.rpow_natCast (b:ℝ) (2*n+3),← Real.rpow_add hp,saving,
    ← Real.rpow_natCast (b:ℝ) 2,← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hb'
  push_cast
  linarith [show (n:ℝ)+1 ≤ k by exact_mod_cast h,Nat.cast_nonneg (α := ℝ) n]

def tauWeight (r : ℕ) := (r.divisors.card:ℝ) * (r:ℝ)⁻¹

theorem tau_nn (r : ℕ) : 0 ≤ tauWeight r := by unfold tauWeight; positivity

def TauBound (C : ℝ) := ∀ r : ℕ, 0 < r → (r.divisors.card:ℝ) ≤ C * (r:ℝ)^(1/100 : ℝ)

theorem tau_rate (hc : 1 ≤ C) (hC : TauBound C) (hb : 100 ≤ b)
    (hr : 0 < r) (he : Nat.log b r = n) :
    tauWeight r ≤ C * ((b:ℝ)^n)^(-(99/100):ℝ) := by
  have hp : (0:ℝ) < r := by positivity
  have hl := Nat.pow_log_le_self b hr.ne'
  rw [he] at hl
  refine (mul_le_mul_of_nonneg_right (hC r hr) (by positivity : 0 ≤ (r:ℝ)⁻¹)).trans ?_
  rw [mul_assoc,← Real.rpow_neg_one,← Real.rpow_add hp,
    show (1/100:ℝ)+ -1 = -(99/100) by norm_num]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hl) (by norm_num))
    (zero_le_one.trans hc)

theorem tau_simple (hr : 0 < r) : tauWeight r ≤ 1 := by
  have hs : r.divisors ⊆ Icc 1 r := fun d hd =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd hr (Nat.mem_divisors.mp hd).1⟩
  have h := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  unfold tauWeight
  rw [← div_eq_mul_inv]
  exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)

def Centers (U : ℝ) (Y : ℕ) := ∀ j : ℕ, Center U (grid Y j)

theorem band (s : Scale b X D U) (he : X = b*b^H) (hm : Valid b m H)
    (hL : rho b ^ L ≤ ((b:ℝ)^4)⁻¹) (hk : 0 < k) (hH : 5 * (L*k*k) ≤ H)
    (hc : 1 ≤ C) (hC : TauBound C)
    (c : Centers U (b^H)) (w : Finset ℕ)
    (hw : ∀ j ∈ w, j < b^H)
    (ha : ∀ j ∈ w, 1 < (c j).r ∧ (c j).r.Coprime b)
    (hn : ∀ j ∈ w, Nat.log b (c j).r = n)
    (hd : ∀ i ∈ w, ∀ j ∈ w, |diff (b^H) i (c i) - diff (b^H) j (c j)| < 1) :
    ∑ j ∈ w, A b m H (grid (b^H) j) * tauWeight (c j).r ≤
      C * ((b:ℝ)^2 * saving b k) := by
  have hb := s.base
  have hb' := s.bp
  have hy := pow_pos hb' H
  have hs : 0 ≤ (b:ℝ)^2 * saving b k := by unfold saving; positivity
  have hu : ∀ j ∈ w, 0 ≤ grid (b^H) j ∧ grid (b^H) j < 1 :=
    fun j hj => grid_unit (hw j hj)
  have hg := fun i (hi : i ∈ w) j (hj : j ∈ w) (hij : i ≠ j) =>
    band_gap hb hy hij (c i) (c j) (hn i hi) (hn j hj) (hd i hi j hj)
  rcases lt_or_ge n k with hnk|hnk
  · refine le_trans ?_ (le_mul_of_one_le_left hs hc)
    calc
      _ ≤ ∑ _j ∈ w, (((b:ℝ)^k)^4)⁻¹ := by
        refine sum_le_sum fun j hj => ?_
        have hr := Nat.lt_pow_succ_log_self (by omega : 1 < b) (c j).r
        rw [hn j hj] at hr
        have hle := hr.le.trans (Nat.pow_le_pow_right hb' hnk)
        refine (mul_le_of_le_one_right (A_nn _ _ _ _) (tau_simple (c j).pos)).trans ?_
        exact small_r s he hm (c j) (ha j hj).1 (ha j hj).2 hle hL hk hH
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (card_by_spacing b (2*n+3) w _ hu hg hb')
          (by positivity)).trans (small_rate hb hnk)
  · rcases w.eq_empty_or_nonempty with h|⟨j,hj⟩
    · rw [h,sum_empty]
      exact mul_nonneg (zero_le_one.trans hc) hs
    have hdepth := band_depth s he (c j) (hn j hj)
    have hv : Valid b m (2*n+3) := fun i hi => hm i (hi.trans_le hdepth)
    have hsep := separated hb hv w _ hu hg
    have hc' := zero_le_one.trans hc
    calc
      _ ≤ ∑ j ∈ w, (C * ((b:ℝ)^n)^(-(99/100):ℝ)) * A b m (2*n+3) (grid (b^H) j) := by
        refine sum_le_sum fun l hl => ?_
        rw [mul_comm]
        exact mul_le_mul (tau_rate hc hC hb (c l).pos (hn l hl)) (A_cut b m hdepth _)
          (A_nn _ _ _ _) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum,mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hsep (by positivity)).trans (large_rate hb hnk)) hc'

end PCDist
