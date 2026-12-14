import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.MobiusDensity
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.HarmonicApprox
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Sqrt

open Finset Real
namespace Estermann
noncomputable section

theorem reciprocalSum_eq_harmonic (N : ℕ) : reciprocalSum N = (harmonic N:ℝ) := by
  simp [reciprocalSum,harmonic_eq_sum_Icc,one_div]

theorem floor_real_sqrt (n : ℕ) : ⌊Real.sqrt n⌋₊ = n.sqrt := by
  apply (Nat.floor_eq_iff (Real.sqrt_nonneg _)).2
  constructor
  · apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' n
  · apply (Real.sqrt_lt' (by positivity)).2
    exact_mod_cast Nat.sqrt_lt'.mp (show n.sqrt < n.sqrt+1 by omega)

def logDensity (x : ℝ) := ∑' r : ℕ, (ArithmeticFunction.moebius r:ℝ)/(r:ℝ)^2 *
    (Real.log x - Real.log r + Real.eulerMascheroniConstant)^2

def majorSum := ∑' r : ℕ, (r:ℝ)^(-(3/2):ℝ)

private theorem layer_approx {x : ℝ} (hx : 0 < x)
    :
    |(∑ r ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius r:ℝ)/(r:ℝ)^2 *
        (reciprocalSum (⌊x⌋₊/r))^2) - logDensity x| ≤ 25*x^(-(1/2):ℝ)*majorSum := by
  let F (r : ℕ) : ℝ := (ArithmeticFunction.moebius r:ℝ)/(r:ℝ)^2 * (reciprocalSum (⌊x⌋₊/r))^2
  let P (r : ℕ) : ℝ := (ArithmeticFunction.moebius r:ℝ)/(r:ℝ)^2 *
      (Real.log x - Real.log r + Real.eulerMascheroniConstant)^2
  let D (r : ℕ) : ℝ := F r - P r
  let B (r : ℕ) : ℝ := 25*x^(-(1/2):ℝ) * (r:ℝ)^(-(3/2):ℝ)
  have hzero : ∀ r ∉ Icc 1 ⌊x⌋₊, F r = 0 := by
    intro r hr
    by_cases h : r = 0
    · simp [F,h]
    · have he : ⌊x⌋₊ < r := by simp only [mem_Icc] at hr; omega
      simp [F,Nat.div_eq_of_lt he,reciprocalSum]
  have hF : Summable F := summable_of_ne_finset_zero hzero
  have hB : Summable B := (Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).mul_left _
  have hDle (r : ℕ) : ‖D r‖ ≤ B r := by
    by_cases hr : r = 0
    · simp [hr,D,F,P,B]
    have hrp : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    have hk := harmonic_square_uniform (div_pos hx hrp)
    rw [Nat.floor_div_natCast,Real.log_div hx.ne' hrp.ne',← reciprocalSum_eq_harmonic] at hk
    have hμ : |(ArithmeticFunction.moebius r:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    change ‖_ * _ - _ * _‖ ≤ _
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_div,abs_of_nonneg (sq_nonneg (r:ℝ))]
    calc
      _ ≤ (1/(r:ℝ)^2) * (25*(x/(r:ℝ))^(-(1/2):ℝ)) :=
        mul_le_mul (div_le_div_of_nonneg_right hμ (sq_nonneg _)) hk (abs_nonneg _) (by positivity)
      _ = B r := by
        dsimp [B]
        rw [Real.div_rpow hx.le hrp.le,Real.rpow_neg hrp.le,div_inv_eq_mul]
        rw [show -(3/2:ℝ) = 1/2-2 by norm_num,Real.rpow_sub hrp,Real.rpow_two]
        ring
  have hDabs : Summable fun r => ‖D r‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hDle hB
  have hD : Summable D := hDabs.of_norm
  have hP : Summable P := by
    convert hF.sub hD using 1
    funext r
    dsimp [D]
    ring
  have ht : (∑' r, F r) = ∑ r ∈ Icc 1 ⌊x⌋₊, F r := tsum_eq_sum hzero
  change |(∑ r ∈ Icc 1 ⌊x⌋₊, F r) - (∑' r, P r)| ≤ _
  rw [← ht,← hF.tsum_sub hP,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hDabs).trans ((hDabs.tsum_le_tsum hDle hB).trans_eq
    (tsum_mul_left : (∑' r, B r) = 25*x^(-(1/2):ℝ)*majorSum))

theorem localDensity_approx {f n : ℕ} (hf : 0 < f) (hn : 0 < n)
    :
    |localDensity f n.sqrt - ∑ g ∈ f.divisors, 1/(g:ℝ)*logDensity (Real.sqrt n/g)| ≤
      (∑ g ∈ f.divisors, 1/(g:ℝ) * (25* (g:ℝ)^(1/2:ℝ)*majorSum)) * (n:ℝ)^(-(1/4):ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [localDensity_moebius hf,← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g hg => ?_)
  have hg' : 0 < (g:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hg
  have hs := layer_approx (div_pos (Real.sqrt_pos.mpr hn') hg')
  rw [Nat.floor_div_natCast, floor_real_sqrt] at hs
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(g:ℝ))]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
  rw [Real.div_rpow (Real.sqrt_nonneg _) hg'.le,Real.rpow_neg hg'.le,div_inv_eq_mul,
    Real.sqrt_eq_rpow,← Real.rpow_mul hn'.le]
  ring_nf

end
end Estermann
