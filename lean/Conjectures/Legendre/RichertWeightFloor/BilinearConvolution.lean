import Conjectures.Legendre.RichertWeightFloor.BilinearScales
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearRemainder
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.VanDerCorput
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearPoisson
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearDyadic

section BilinearTruncPart

open Finset BigOperators MeasureTheory IwaniecLaborde
open scoped FourierTransform

namespace LegendreFloor.Bilinear
noncomputable section

/- The Poisson argument of IwaniecLaborde.BilinearCases and the small-product
case of IwaniecLaborde.BilinearRemainder, with the frequency range widened
from the one-seventh power to the one-quarter power. -/
lemma poisson_truncated {r M N H : ℕ} {ε x y : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 100) (hr : r = ⌈4 / ε⌉₊ + 4)
    (hx : 16 ≤ x) (hy1 : 1 ≤ y) (hy2 : y ≤ x / 2)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hH2 : 2 ≤ H)
    (hH_lb : 4 * ((M : ℝ) * (N : ℝ)) / y * x ^ (2 * (ε / 20)) ≤ (H : ℝ))
    (hH_ub : (H : ℝ) ≤ 8 * x ^ ((1 : ℝ) / 4) * x ^ (2 * (ε / 20)))
    (a b : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1) (hb : ∀ n, |b n| ≤ 1) :
    let Hset := (Finset.Icc (-((H - 1 : ℕ) : ℤ)) ((H - 1 : ℕ) : ℤ)).filter (· ≠ 0)
    let Sfun : ℝ → ℂ := fun ξ => ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), ∑ h ∈ Hset,
      ((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) * eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ)))
    ‖((∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        a m * b n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2) : ℝ) : ℂ) -
        ∫ ξ in (x - y)..x, (fWeight r x y ξ : ℂ) * Sfun ξ‖ ≤
      8 * (4 * (2 * (r : ℝ) / Real.pi) ^ r) * y * x ^ (-(ε / 40)) := by
  intro Hset Sfun
  have hr2 : 2 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  have hxpos : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hypos : 0 < y := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let η : ℝ := ε / 20
  let D : ℝ := (M : ℝ) * (N : ℝ)
  have hDpos : 0 < D := mul_pos hMpos hNpos
  let C_pois : ℝ := 4 * (2 * (r : ℝ) / Real.pi) ^ r
  have hHset_eq : (Finset.Ioo (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0) = Hset := by
    ext h; simp only [Hset, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc]; omega
  have hfp := fWeight_props hr1 (x := x) hypos
  have hint_term : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N), ∀ h ∈ Hset,
      IntervalIntegrable (fun ξ : ℝ =>
        (fWeight r x y ξ : ℂ) *
          (((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) *
            eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ))))) volume (x - y) x := fun m _ n _ h _ =>
    ((Complex.continuous_ofReal.comp hfp.2.2.2.1).mul
      (continuous_const.mul (continuous_eC.comp ((continuous_const.mul continuous_id).div_const _)))).intervalIntegrable _ _
  have hint_eq : (∫ ξ in (x - y)..x, (fWeight r x y ξ : ℂ) * Sfun ξ) =
      ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        ((a m * b n : ℝ) : ℂ) *
          ((((m * n : ℕ) : ℝ)⁻¹ : ℂ) *
            ∑ h ∈ Hset, ∫ ξ in (x - y)..x, (fWeight r x y ξ : ℂ) * eC ((h : ℝ) * ξ / ((m * n : ℕ) : ℝ))) := by
    have hrew : ∀ ξ : ℝ, (fWeight r x y ξ : ℂ) * Sfun ξ =
        ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), ∑ h ∈ Hset,
          (fWeight r x y ξ : ℂ) *
            (((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) *
              eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ)))) := fun ξ => by
      dsimp [Sfun]; simp_rw [Finset.mul_sum]
    simp_rw [hrew]
    have h_int_h : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N),
        IntervalIntegrable (fun ξ : ℝ => ∑ h ∈ Hset,
          (fWeight r x y ξ : ℂ) * (((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) *
            eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ))))) volume (x - y) x := fun m hm n hn => by
      have hfun : (fun ξ : ℝ => ∑ h ∈ Hset,
          (fWeight r x y ξ : ℂ) * (((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) *
            eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ))))) =
          ∑ h ∈ Hset, fun ξ : ℝ =>
            (fWeight r x y ξ : ℂ) * (((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) *
              eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ)))) := by ext ξ; simp
      rw [hfun]; exact IntervalIntegrable.sum Hset fun h hh => hint_term m hm n hn h hh
    have h_int_n : ∀ m ∈ Finset.Ioc M (2 * M),
        IntervalIntegrable (fun ξ : ℝ => ∑ n ∈ Finset.Ioc N (2 * N), ∑ h ∈ Hset,
          (fWeight r x y ξ : ℂ) * (((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) *
            eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ))))) volume (x - y) x := fun m hm => by
      have hfun : (fun ξ : ℝ => ∑ n ∈ Finset.Ioc N (2 * N), ∑ h ∈ Hset,
          (fWeight r x y ξ : ℂ) * (((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) *
            eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ))))) =
          ∑ n ∈ Finset.Ioc N (2 * N), fun ξ : ℝ => ∑ h ∈ Hset,
            (fWeight r x y ξ : ℂ) * (((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) *
              eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ)))) := by ext ξ; simp
      rw [hfun]; exact IntervalIntegrable.sum _ fun n hn => h_int_h m hm n hn
    rw [intervalIntegral.integral_finsetSum h_int_n]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [intervalIntegral.integral_finsetSum (h_int_h m hm)]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [intervalIntegral.integral_finsetSum (hint_term m hm n hn), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hfactor : ∀ ξ : ℝ, (fWeight r x y ξ : ℂ) *
        (((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) * eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ)))) =
        (((a m * b n : ℝ) : ℂ) * (((m * n : ℕ) : ℝ)⁻¹ : ℂ)) *
          ((fWeight r x y ξ : ℂ) * eC ((h : ℝ) * ξ / ((m * n : ℕ) : ℝ))) := fun ξ => by
      push_cast; ring
    simp_rw [hfactor]
    rw [intervalIntegral.integral_const_mul, mul_assoc]
  rw [hint_eq]
  have hdiff_sum :
      ((∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        a m * b n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2) : ℝ) : ℂ) -
      (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        ((a m * b n : ℝ) : ℂ) *
          ((((m * n : ℕ) : ℝ)⁻¹ : ℂ) *
            ∑ h ∈ Hset, ∫ ξ in (x - y)..x, (fWeight r x y ξ : ℂ) * eC ((h : ℝ) * ξ / ((m * n : ℕ) : ℝ)))) =
      ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        ((a m * b n : ℝ) : ℂ) *
          ((remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2) : ℂ) -
            (((m * n : ℕ) : ℝ)⁻¹ : ℂ) *
              ∑ h ∈ Hset, ∫ ξ in (x - y)..x, (fWeight r x y ξ : ℂ) * eC ((h : ℝ) * ξ / ((m * n : ℕ) : ℝ))) := by
    simp_rw [Complex.ofReal_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    push_cast; ring
  rw [hdiff_sum]
  have hpair_err : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N),
      ‖((a m * b n : ℝ) : ℂ) *
        ((remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2) : ℂ) -
          (((m * n : ℕ) : ℝ)⁻¹ : ℂ) *
            ∑ h ∈ Hset, ∫ ξ in (x - y)..x, (fWeight r x y ξ : ℂ) * eC ((h : ℝ) * ξ / ((m * n : ℕ) : ℝ)))‖ ≤
      C_pois * (y / D) * (H : ℝ) * x ^ (-2 * (r : ℝ) * η) := by
    intro m hm n hn
    have hm1 : M < m := (Finset.mem_Ioc.mp hm).1
    have hm2 : m ≤ 2 * M := (Finset.mem_Ioc.mp hm).2
    have hn1 : N < n := (Finset.mem_Ioc.mp hn).1
    have hn2 : n ≤ 2 * N := (Finset.mem_Ioc.mp hn).2
    have hmn1 : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    have hmn_lb : D ≤ ((m * n : ℕ) : ℝ) := by
      push_cast; dsimp [D]; gcongr
    have hmn_ub : ((m * n : ℕ) : ℝ) ≤ 4 * D := by
      push_cast; dsimp [D]
      have hmR : (m : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hm2
      have hnR : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn2
      nlinarith
    have hpt := remA_fWeight_poisson_trunc hr2 hmn1 (by omega : 1 ≤ H) hx hy1 hy2
    rw [hHset_eq] at hpt
    have hfrac : ((m * n : ℕ) : ℝ) / ((H : ℝ) * y) ≤ x ^ (-2 * η) := by
      have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
      rw [div_le_iff₀ (mul_pos hHpos hypos)]
      have h1 : 4 * D ≤ (H : ℝ) * y * x ^ (-2 * η) := by
        have hmul := mul_le_mul_of_nonneg_right hH_lb
          (mul_pos hypos (Real.rpow_pos_of_pos hxpos (-2 * η))).le
        have hxx : x ^ (2 * η) * x ^ (-2 * η) = 1 := by
          rw [← Real.rpow_add hxpos, show 2 * η + -2 * η = 0 by ring, Real.rpow_zero]
        have hsimp : 4 * D / y * x ^ (2 * η) * (y * x ^ (-2 * η)) = 4 * D := by
          calc 4 * D / y * x ^ (2 * η) * (y * x ^ (-2 * η))
              = 4 * D * (y / y) * (x ^ (2 * η) * x ^ (-2 * η)) := by ring
            _ = 4 * D := by rw [div_self hypos.ne', hxx, mul_one, mul_one]
        dsimp [D, η] at hsimp ⊢
        linarith only [hmul, hsimp]
      linarith only [hmn_ub, h1]
    have hpow : (((m * n : ℕ) : ℝ) / ((H : ℝ) * y)) ^ r ≤ x ^ (-2 * (r : ℝ) * η) := by
      calc _ ≤ (x ^ (-2 * η)) ^ r := pow_le_pow_left₀ (by positivity) hfrac r
        _ = x ^ (-2 * (r : ℝ) * η) := by
            rw [← Real.rpow_natCast (x ^ (-2 * η)) r, ← Real.rpow_mul hxpos.le]; congr 1; ring
    have hab : ‖((a m * b n : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have := mul_le_mul (ha m) (hb n) (abs_nonneg _) zero_le_one; linarith
    rw [norm_mul]
    calc _ ≤ 1 * (C_pois * (((m * n : ℕ) : ℝ)⁻¹ * y * (H : ℝ) *
            (((m * n : ℕ) : ℝ) / ((H : ℝ) * y)) ^ r)) :=
          mul_le_mul hab hpt (norm_nonneg _) zero_le_one
      _ ≤ C_pois * (D⁻¹ * y * (H : ℝ) * x ^ (-2 * (r : ℝ) * η)) := by
          rw [one_mul]; gcongr
      _ = C_pois * (y / D) * (H : ℝ) * x ^ (-2 * (r : ℝ) * η) := by ring
  have hexp_tail : (1 : ℝ) / 4 + 2 * η - 2 * (r : ℝ) * η ≤ -(ε / 40) := by
    have hr_lb : 4 / ε + 4 ≤ (r : ℝ) := by
      have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      rw [hr]; push_cast; linarith
    have h2r : (2 : ℝ) / 5 + 8 * η ≤ 2 * (r : ℝ) * η := by
      calc (2 : ℝ) / 5 + 8 * η = 2 * (4 / ε + 4) * (ε / 20) := by
            dsimp [η]; field_simp [hε0.ne']; ring
        _ ≤ 2 * (r : ℝ) * η := by dsimp [η]; gcongr
    dsimp [η] at h2r ⊢
    linarith only [h2r, hε0, hε1]
  calc _ ≤ ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        ‖((a m * b n : ℝ) : ℂ) *
          ((remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2) : ℂ) -
            (((m * n : ℕ) : ℝ)⁻¹ : ℂ) *
              ∑ h ∈ Hset, ∫ ξ in (x - y)..x, (fWeight r x y ξ : ℂ) * eC ((h : ℝ) * ξ / ((m * n : ℕ) : ℝ)))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _m ∈ Finset.Ioc M (2 * M), ∑ _n ∈ Finset.Ioc N (2 * N),
        (C_pois * (y / D) * (H : ℝ) * x ^ (-2 * (r : ℝ) * η)) :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hpair_err m hm n hn
    _ = C_pois * y * (H : ℝ) * x ^ (-2 * (r : ℝ) * η) := by
        simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        have h1 : 2 * M - M = M := by omega
        have h2 : 2 * N - N = N := by omega
        rw [h1, h2]; dsimp [D]; field_simp [hMpos.ne', hNpos.ne']
    _ ≤ C_pois * y * (8 * x ^ ((1 : ℝ) / 4) * x ^ (2 * η)) * x ^ (-2 * (r : ℝ) * η) := by gcongr
    _ = 8 * C_pois * y * x ^ ((1 : ℝ) / 4 + 2 * η - 2 * (r : ℝ) * η) := by
        have hpow : x ^ ((1 : ℝ) / 4) * x ^ (2 * η) * x ^ (-2 * (r : ℝ) * η) =
            x ^ ((1 : ℝ) / 4 + 2 * η - 2 * (r : ℝ) * η) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
        calc C_pois * y * (8 * x ^ ((1 : ℝ) / 4) * x ^ (2 * η)) * x ^ (-2 * (r : ℝ) * η)
            = 8 * C_pois * y * (x ^ ((1 : ℝ) / 4) * x ^ (2 * η) * x ^ (-2 * (r : ℝ) * η)) := by ring
          _ = 8 * C_pois * y * x ^ ((1 : ℝ) / 4 + 2 * η - 2 * (r : ℝ) * η) := by rw [hpow]
    _ ≤ 8 * C_pois * y * x ^ (-(ε / 40)) := by gcongr
lemma small_product_bound {r M N : ℕ} {ε x y : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 100) (hr : r = ⌈4 / ε⌉₊ + 4)
    (hx : 16 ≤ x) (hy1 : 1 ≤ y) (hy2 : y ≤ x / 2)
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hD_small : 4 * ((M : ℝ) * (N : ℝ)) ≤ y * x ^ (-(ε / 20)))
    (a b : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1) (hb : ∀ n, |b n| ≤ 1) :
    ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
      a m * b n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)‖ ≤
      (4 * (2 * (r : ℝ) / Real.pi) ^ r) * y * x ^ (-(ε / 40)) := by
  have hr2 : 2 ≤ r := by omega
  have hxpos : 0 < x := by linarith only [hx]
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx]
  have hypos : 0 < y := by linarith only [hy1]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let η : ℝ := ε / 20
  let D : ℝ := (M : ℝ) * (N : ℝ)
  have hDpos : 0 < D := mul_pos hMpos hNpos
  let C_pois : ℝ := 4 * (2 * (r : ℝ) / Real.pi) ^ r
  have hrη : ε / 40 ≤ ((r : ℕ) : ℝ) * η := by
    have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 4 / ε ≤ (r : ℝ) := by rw [hr]; push_cast; linarith only [h1]
    have h3 : (1 : ℝ) / 5 ≤ (r : ℝ) * η := by
      calc (1 : ℝ) / 5 = (4 / ε) * (ε / 20) := by field_simp [hε0.ne']; ring
        _ ≤ (r : ℝ) * η := by dsimp [η]; gcongr
    linarith only [h3, hε1]
  rw [Real.norm_eq_abs]
  calc |∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        a m * b n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)|
      ≤ ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        |a m * b n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _m ∈ Finset.Ioc M (2 * M), ∑ _n ∈ Finset.Ioc N (2 * N),
        (C_pois * (y / D) * x ^ (-((r : ℕ) : ℝ) * η)) := by
        refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
        rw [abs_mul, abs_mul]
        have hm1 : M < m := (Finset.mem_Ioc.mp hm).1
        have hm2 : m ≤ 2 * M := (Finset.mem_Ioc.mp hm).2
        have hn1 : N < n := (Finset.mem_Ioc.mp hn).1
        have hn2 : n ≤ 2 * N := (Finset.mem_Ioc.mp hn).2
        have hmn1 : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
        have hmn_lb : D ≤ ((m * n : ℕ) : ℝ) := by push_cast; dsimp [D]; gcongr
        have hmn_ub : ((m * n : ℕ) : ℝ) ≤ 4 * D := by
          push_cast; dsimp [D]
          have hmR : (m : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hm2
          have hnR : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn2
          nlinarith only [hmR, hnR, hMpos, hNpos]
        have hab : |a m| * |b n| ≤ 1 := by
          have := mul_le_mul (ha m) (hb n) (abs_nonneg _) zero_le_one; linarith only [this]
        have hrem := abs_remA_fWeight_le_of_H1 hr2 hmn1 hx hy1 hy2
        have hdiv_ub : ((m * n : ℕ) : ℝ) / y ≤ x ^ (-η) := by
          rw [div_le_iff₀ hypos]; dsimp [D, η] at hmn_ub ⊢; linarith only [hmn_ub, hD_small]
        have hpow_le : (((m * n : ℕ) : ℝ) / y) ^ (r - 1) ≤ (y / D) * x ^ (-((r : ℕ) : ℝ) * η) := by
          have h1 : (((m * n : ℕ) : ℝ) / y) ^ (r - 1) =
              (y / ((m * n : ℕ) : ℝ)) * (((m * n : ℕ) : ℝ) / y) ^ r := by
            have hr1' : r = (r - 1) + 1 := by omega
            conv_rhs => rw [hr1', pow_succ]
            have hmnpos : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by exact_mod_cast hmn1
            field_simp [hmnpos.ne', hypos.ne']
          rw [h1]
          have h2 : (((m * n : ℕ) : ℝ) / y) ^ r ≤ x ^ (-((r : ℕ) : ℝ) * η) := by
            calc (((m * n : ℕ) : ℝ) / y) ^ r ≤ (x ^ (-η)) ^ r :=
                  pow_le_pow_left₀ (by positivity) hdiv_ub r
              _ = x ^ (-((r : ℕ) : ℝ) * η) := by
                  rw [← Real.rpow_natCast (x ^ (-η)) r, ← Real.rpow_mul hxpos.le]; congr 1; ring
          exact mul_le_mul (div_le_div_of_nonneg_left hypos.le hDpos hmn_lb) h2 (by positivity) (by positivity)
        calc |a m| * |b n| * |remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)|
            ≤ 1 * (C_pois * (((m * n : ℕ) : ℝ) / y) ^ (r - 1)) :=
              mul_le_mul hab hrem (abs_nonneg _) zero_le_one
          _ ≤ C_pois * ((y / D) * x ^ (-((r : ℕ) : ℝ) * η)) := by rw [one_mul]; gcongr
          _ = C_pois * (y / D) * x ^ (-((r : ℕ) : ℝ) * η) := by ring
    _ = C_pois * y * x ^ (-((r : ℕ) : ℝ) * η) := by
        simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        have h1 : 2 * M - M = M := by omega
        have h2 : 2 * N - N = N := by omega
        rw [h1, h2]; dsimp [D]; field_simp [hMpos.ne', hNpos.ne']
    _ ≤ C_pois * y * x ^ (-(ε / 40)) := by gcongr; linarith only [hrη]


end
end LegendreFloor.Bilinear

end BilinearTruncPart

section BilinearConvBoxPart

namespace LegendreFloor.Bilinear

open Finset IwaniecLaborde

noncomputable section

lemma convolution_sum_eq_box {A edge : ℕ} (hAe : A * A ≤ edge)
    (f g : ArithmeticFunction ℝ) (R : ℕ → ℝ)
    (hf : ∀ m, A < m → f m = 0) (hg : ∀ n, A < n → g n = 0) :
    (∑ d ∈ Ioc 0 edge, (f * g) d * R d) =
      ∑ m ∈ Icc 1 A, ∑ n ∈ Icc 1 A, f m * g n * R (m * n) := by
  let S := Icc 1 A ×ˢ Icc 1 A
  let pprod (p : ℕ × ℕ) := p.1 * p.2
  have hmaps : ∀ p ∈ S, pprod p ∈ Ioc 0 edge := by
    intro p hp
    obtain ⟨hm, hn⟩ := mem_product.mp hp
    obtain ⟨hm1, hmA⟩ := mem_Icc.mp hm
    obtain ⟨hn1, hnA⟩ := mem_Icc.mp hn
    exact mem_Ioc.mpr ⟨Nat.mul_pos hm1 hn1, (Nat.mul_le_mul hmA hnA).trans hAe⟩
  rw [← Finset.sum_product (f := fun p : ℕ × ℕ => f p.1 * g p.2 * R (p.1 * p.2))]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun d hd => ?_
  rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
  have hsubset : S.filter (fun p => pprod p = d) ⊆ d.divisorsAntidiagonal := by
    intro p hp
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2, (mem_Ioc.mp hd).1.ne'⟩
  refine (sum_subset hsubset ?_).symm.trans (sum_congr rfl ?_)
  · intro p hp hnot
    obtain ⟨hpEq, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
    have hp2 : 1 ≤ p.2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
    have hlarge : A < p.1 ∨ A < p.2 := by
      by_contra h
      push Not at h
      exact hnot (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨hp1, h.1⟩, mem_Icc.mpr ⟨hp2, h.2⟩⟩, hpEq⟩)
    rcases hlarge with h | h
    · rw [hf _ h, zero_mul, zero_mul]
    · rw [hg _ h, mul_zero, zero_mul]
  · intro p hp
    have heq : p.1 * p.2 = d := (mem_filter.mp hp).2
    rw [heq]

lemma sum_square_box_split {A : ℕ} (hA : 1 ≤ A) (F : ℕ → ℕ → ℝ) :
    (∑ m ∈ Icc 1 A, ∑ n ∈ Icc 1 A, F m n) =
      (∑ n ∈ Icc 1 A, F 1 n) + (∑ m ∈ Icc 2 A, F m 1) +
        ∑ m ∈ Icc 2 A, ∑ n ∈ Icc 2 A, F m n := by
  have hsplit : Icc 1 A = insert 1 (Icc 2 A) := by
    ext m
    simp only [mem_Icc, mem_insert]
    omega
  nth_rw 1 [hsplit]
  rw [sum_insert (by simp)]
  rw [add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [hsplit, sum_insert (by simp)]

lemma abs_sum_square_box_bulk {A : ℕ} (F : ℕ → ℕ → ℝ) {D : ℝ}
    (h : ∀ j k : ℕ,
      |∑ m ∈ Ioc (2 ^ j) (min (2 * 2 ^ j) A),
        ∑ n ∈ Ioc (2 ^ k) (min (2 * 2 ^ k) A), F m n| ≤ D) :
    |∑ m ∈ Icc 2 A, ∑ n ∈ Icc 2 A, F m n| ≤ ((Nat.log 2 A : ℝ) + 1) ^ 2 * D := by
  rw [sum_Icc_two_eq_sum_dyadic A]
  have hinner (j : ℕ) :
      (∑ m ∈ Ioc (2 ^ j) (min (2 * 2 ^ j) A), ∑ n ∈ Icc 2 A, F m n) =
        ∑ k ∈ range (Nat.log 2 A + 1),
          ∑ m ∈ Ioc (2 ^ j) (min (2 * 2 ^ j) A),
            ∑ n ∈ Ioc (2 ^ k) (min (2 * 2 ^ k) A), F m n := by
    simp_rw [sum_Icc_two_eq_sum_dyadic A]
    rw [Finset.sum_comm]
  simp_rw [hinner]
  calc
    _ ≤ ∑ j ∈ range (Nat.log 2 A + 1), ∑ k ∈ range (Nat.log 2 A + 1),
        |∑ m ∈ Ioc (2 ^ j) (min (2 * 2 ^ j) A),
          ∑ n ∈ Ioc (2 ^ k) (min (2 * 2 ^ k) A), F m n| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _j ∈ range (Nat.log 2 A + 1), ∑ _k ∈ range (Nat.log 2 A + 1), D :=
      sum_le_sum fun j _ => sum_le_sum fun k _ => h j k
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

lemma abs_sum_box_edge {A : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 A)
    (a R : ℕ → ℝ) {D y : ℝ} (hD : 0 ≤ D) (hAy : (A : ℝ) ≤ y)
    (ha : ∀ n ∈ S, |a n| ≤ 1) (hR : ∀ n ∈ Icc 1 A, |R n| ≤ D) :
    |∑ n ∈ S, a n * R n| ≤ y * D := by
  have hcard : S.card ≤ A := (card_le_card hS).trans (by rw [Nat.card_Icc]; omega)
  calc
    _ ≤ ∑ n ∈ S, |a n * R n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ S, D := by
      refine sum_le_sum fun n hn => ?_
      rw [abs_mul]
      simpa using mul_le_mul (ha n hn) (hR n (hS hn)) (abs_nonneg _) zero_le_one
    _ = (S.card : ℝ) * D := by rw [sum_const, nsmul_eq_mul]
    _ ≤ y * D := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans hAy) hD

lemma abs_remA_le_on_edge {ε x y : ℝ} {A : ℕ} (hε : 0 < ε)
    (hx : 16 ≤ x) (hy : 1 ≤ y) (hyx : y ≤ x / 2) (hA : (A : ℝ) ≤ y * x ^ (-ε))
    (d : ℕ) (hd : d ∈ Icc 1 A) :
    let r := ⌈4 / ε⌉₊ + 4
    |remA (fWeight r x y) ⌊x⌋₊ d (y / 2)| ≤
      (4 * (2 * (r : ℝ) / Real.pi) ^ r) * x ^ (-(4 : ℝ)) := by
  let r := ⌈4 / ε⌉₊ + 4
  change |remA (fWeight r x y) ⌊x⌋₊ d (y / 2)| ≤ _
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hy0 : 0 < y := by linarith
  have hr : 2 ≤ r := by dsimp [r]; omega
  have hle : (d : ℝ) / y ≤ x ^ (-ε) := by
    rw [div_le_iff₀ hy0, mul_comm]
    exact (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans hA
  have hceil : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hrcast : (⌈4 / ε⌉₊ : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show ⌈4 / ε⌉₊ ≤ r - 1 by dsimp [r]; omega)
  have hr4 : 4 ≤ ((r - 1 : ℕ) : ℝ) * ε :=
    (div_le_iff₀ hε).mp (hceil.trans hrcast)
  calc
    _ ≤ (4 * (2 * (r : ℝ) / Real.pi) ^ r) * ((d : ℝ) / y) ^ (r - 1) :=
      abs_remA_fWeight_le_of_H1 hr (mem_Icc.mp hd).1 hx hy hyx
    _ ≤ (4 * (2 * (r : ℝ) / Real.pi) ^ r) * (x ^ (-ε)) ^ (r - 1) := by gcongr
    _ = (4 * (2 * (r : ℝ) / Real.pi) ^ r) * x ^ (-(((r - 1 : ℕ) : ℝ) * ε)) := by
      rw [← Real.rpow_natCast (x ^ (-ε)) (r - 1), ← Real.rpow_mul hx0.le]
      congr 2
      ring
    _ ≤ _ := by gcongr

end

end LegendreFloor.Bilinear

end BilinearConvBoxPart

section BilinearConvolutionPart

namespace LegendreFloor.Bilinear

open Finset Filter IwaniecLaborde

noncomputable section

private lemma common_support {τ X : ℝ} (hX : 1 ≤ X)
    {f g : ArithmeticFunction ℝ}
    (hf : ∃ m, f m ≠ 0) (hg : ∃ n, g n ≠ 0)
    (hgood : ∀ m n : ℕ, f m ≠ 0 → g n ≠ 0 → Good τ X m n) :
    let A := ⌊X ^ ((1 : ℝ) / 2 - τ)⌋₊
    (∀ m, A < m → f m = 0) ∧ (∀ n, A < n → g n = 0) := by
  obtain ⟨m₀, hm₀⟩ := hf
  obtain ⟨n₀, hn₀⟩ := hg
  constructor
  · intro m hm
    by_contra hfm
    obtain ⟨μ, ν, hme, hne, hμ0, hν0, hμ, hν, hshape⟩ := hgood m n₀ hfm hn₀
    have hmA : m ≤ ⌊X ^ ((1 : ℝ) / 2 - τ)⌋₊ :=
      Nat.le_floor (hme.trans_le (Real.rpow_le_rpow_of_exponent_le hX hμ))
    exact (not_le_of_gt hm) hmA
  · intro n hn
    by_contra hgn
    obtain ⟨μ, ν, hme, hne, hμ0, hν0, hμ, hν, hshape⟩ := hgood m₀ n hm₀ hgn
    have hnA : n ≤ ⌊X ^ ((1 : ℝ) / 2 - τ)⌋₊ :=
      Nat.le_floor (hne.trans_le (Real.rpow_le_rpow_of_exponent_le hX (by linarith only [hν])))
    exact (not_le_of_gt hn) hnA

private lemma supports_in_box {τ ε X x y : ℝ} {edge : ℕ} (hτ0 : 0 < τ) (hτ : τ < 1 / 1000)
    (hX : 1 ≤ X) (hx : 1 ≤ x) (hXx : X / 2 ≤ x) (hXe : X / 2 ≤ (edge : ℝ))
    (hy : x ^ ((1 : ℝ) / 2 - ε) ≤ y) (hpowX : 2 ≤ X ^ (2 * τ))
    (hpowx : 2 ≤ x ^ (τ - 2 * ε)) :
    let A := ⌊X ^ ((1 : ℝ) / 2 - τ)⌋₊
    1 ≤ A ∧ A * A ≤ edge ∧ (A : ℝ) ≤ y * x ^ (-ε) := by
  let p : ℝ := 1 / 2 - τ
  let A : ℕ := ⌊X ^ p⌋₊
  change 1 ≤ A ∧ A * A ≤ edge ∧ (A : ℝ) ≤ y * x ^ (-ε)
  have hX0 : 0 < X := by linarith
  have hx0 : 0 < x := by linarith
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hf : (A : ℝ) ≤ X ^ p := Nat.floor_le (Real.rpow_nonneg hX0.le _)
  refine ⟨Nat.le_floor (by simpa using Real.one_le_rpow hX hp), ?_, ?_⟩
  · have hreal : (A : ℝ) * (A : ℝ) ≤ edge := by
      calc
        _ ≤ X ^ p * X ^ p := by gcongr
        _ = X / X ^ (2 * τ) := by
          rw [← Real.rpow_add hX0, show p + p = 1 - 2 * τ by dsimp [p]; ring,
            Real.rpow_sub hX0, Real.rpow_one]
        _ ≤ X / 2 := div_le_div_of_nonneg_left hX0.le (by norm_num) hpowX
        _ ≤ _ := hXe
    exact_mod_cast hreal
  · have htwo : (2 : ℝ) ^ p ≤ 2 := by
      have hp1 : p ≤ 1 := by dsimp [p]; linarith
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp1
    calc
      _ ≤ X ^ p := hf
      _ ≤ (2 * x) ^ p := Real.rpow_le_rpow hX0.le (by linarith) hp
      _ = (2 : ℝ) ^ p * x ^ p := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ x ^ (τ - 2 * ε) * x ^ p := by gcongr; linarith only [htwo, hpowx]
      _ = x ^ ((1 : ℝ) / 2 - ε) * x ^ (-ε) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        congr 1
        dsimp [p]
        ring
      _ ≤ _ := by gcongr

private lemma trimmed_block_eq {M N A : ℕ} (F : ℕ → ℕ → ℝ)
    (hleft : ∀ m n, A < m → F m n = 0) (hright : ∀ m n, A < n → F m n = 0) :
    (∑ m ∈ Ioc M (min (2 * M) A), ∑ n ∈ Ioc N (min (2 * N) A), F m n) =
      ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), F m n := by
  have hsub {L : ℕ} : Ioc L (min (2 * L) A) ⊆ Ioc L (2 * L) :=
    Ioc_subset_Ioc_right (min_le_left _ _)
  have hlarge {L m : ℕ} (hm : m ∈ Ioc L (2 * L)) (hm' : m ∉ Ioc L (min (2 * L) A)) :
      A < m := by
    by_contra! h
    exact hm' (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1, le_min (mem_Ioc.mp hm).2 h⟩)
  calc
    _ = ∑ m ∈ Ioc M (min (2 * M) A), ∑ n ∈ Ioc N (2 * N), F m n := by
      refine sum_congr rfl fun m _ => sum_subset hsub fun n hn hn' => hright m n (hlarge hn hn')
    _ = _ := by
      refine sum_subset hsub fun m hm hm' => ?_
      simp only [hleft m _ (hlarge hm hm'), sum_const_zero]

set_option maxHeartbeats 1600000 in
/-- A dyadic estimate on interior boxes gives the smoothed remainder bound for one convolution. -/
theorem smoothBound_of_dyadic (τ ε : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1 / 1000)
    (hε0 : 0 < ε) (hε1 : ε < τ / 100) (J : ℕ) (hdy : DyadicBound (τ / 2) ε) :
    SmoothBound τ ε J := by
  obtain ⟨δ₀, hδ₀, Cd, hCd, Xd, hXd, hdy⟩ := hdy
  let δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδδ : δ ≤ δ₀ := min_le_left _ _
  let η := δ / (8 * ((J : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨Cτ, hCτ, hτpow⟩ := IwaniecLaborde.tau_le_rpow η hη
  obtain ⟨Cl, hCl, hlog⟩ := natLog_sq_le_rpow (δ / 4) (by positivity)
  have hηJ : η * (J : ℝ) ≤ δ / 8 := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [hδ]
  obtain ⟨V, hV⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (by linarith : 0 < 2 * τ)).eventually_ge_atTop 2)
  obtain ⟨U, hU⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop (by linarith : 0 < τ - 2 * ε)).eventually_ge_atTop 2).and
      ((tendsto_rpow_atTop (by positivity : 0 < τ / 16)).eventually_ge_atTop 4))
  let X₀ := max 32 (max V (2 * max U Xd))
  let r := ⌈4 / ε⌉₊ + 4
  let Cp : ℝ := 4 * (2 * (r : ℝ) / Real.pi) ^ r
  let Cf : ℝ := Cτ ^ J
  let Cb : ℝ := 2 * Cp + Cl * (2 : ℝ) ^ (δ / 4) * Cd
  refine ⟨δ / 2, by positivity, Cf ^ 2 * Cb, by positivity, X₀, ?_, ?_⟩
  · exact (by norm_num : (0 : ℝ) < 32).trans_le (le_max_left _ _)
  intro X x y edge f g hX hxlo hxhi helo _ hylo hyhi hf hg hgood
  have hX32 : 32 ≤ X := (le_max_left _ _).trans hX
  have hx16 : 16 ≤ x := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hxd : Xd ≤ x := by
    have h := ((le_max_right V _).trans (le_max_right (32 : ℝ) _)).trans hX
    linarith only [h, hxlo, le_max_right U Xd]
  have hxU : U ≤ x := by
    have h := ((le_max_right V _).trans (le_max_right (32 : ℝ) _)).trans hX
    linarith only [h, hxlo, le_max_left U Xd]
  have hXV : V ≤ X := ((le_max_left V _).trans (le_max_right (32 : ℝ) _)).trans hX
  have hy1 : 1 ≤ y := (Real.one_le_rpow hx1 (by linarith)).trans hylo
  have hy0 : 0 < y := by linarith
  have hyhalf : y ≤ x / 2 := by
    apply hyhi.trans
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ x - 4 by linarith) hx0.le]
  by_cases hf0 : f = 0
  · simp only [hf0, zero_mul, zero_apply, sum_const_zero, abs_zero]
    positivity
  by_cases hg0 : g = 0
  · simp only [hg0, mul_zero, zero_apply, zero_mul, sum_const_zero, abs_zero]
    positivity
  have hfne : ∃ m, f m ≠ 0 := by
    by_contra! h
    exact hf0 (by ext m; simpa using h m)
  have hgne : ∃ n, g n ≠ 0 := by
    by_contra! h
    exact hg0 (by ext n; simpa using h n)
  let A := ⌊X ^ ((1 : ℝ) / 2 - τ)⌋₊
  obtain ⟨hAf, hAg⟩ := common_support hX1 hfne hgne hgood
  have hsize : 1 ≤ A ∧ A * A ≤ edge ∧ (A : ℝ) ≤ y * x ^ (-ε) :=
    supports_in_box hτ0 hτ1 hX1 hx1 hxlo helo hylo (hV X hXV) (hU x hxU).1
  obtain ⟨hA1, hAedge, hAε⟩ := hsize
  have hAy : (A : ℝ) ≤ y := hAε.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith : -ε ≤ 0)) hy0.le)
  have hAx : (A : ℝ) ≤ x := hAy.trans (by linarith)
  let R (d : ℕ) := remA (fWeight r x y) ⌊x⌋₊ d (y / 2)
  rw [convolution_sum_eq_box hAedge f g R hAf hAg]
  let W := Cf * x ^ (δ / 8)
  have hW : 0 < W := by dsimp [W, Cf]; positivity
  have hdiv (m : ℕ) (hm : m ∈ Icc 1 A) : (m.divisors.card : ℝ) ^ J ≤ W := by
    have hm1 := (mem_Icc.mp hm).1
    have hmx : (m : ℝ) ≤ x := (Nat.cast_le.mpr (mem_Icc.mp hm).2).trans hAx
    calc
      _ ≤ (Cτ * (m : ℝ) ^ η) ^ J :=
        pow_le_pow_left₀ (by positivity) (hτpow m hm1) J
      _ ≤ (Cτ * x ^ η) ^ J := by gcongr
      _ = Cf * x ^ (η * (J : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ η) J, ← Real.rpow_mul hx0.le]
      _ ≤ _ := by dsimp [W]; gcongr
  let a (m : ℕ) := if m ∈ Icc 1 A then f m / W else 0
  let b (n : ℕ) := if n ∈ Icc 1 A then g n / W else 0
  let F (m n : ℕ) := a m * b n * R (m * n)
  have ha (m : ℕ) : |a m| ≤ 1 := by
    dsimp only [a]
    by_cases hm : m ∈ Icc 1 A
    · rw [ite_eq_left hm, abs_div, abs_of_pos hW, div_le_one hW]
      exact (hf m).trans (hdiv m hm)
    · simp only [ite_eq_right hm, abs_zero, zero_le_one]
  have hb (n : ℕ) : |b n| ≤ 1 := by
    dsimp only [b]
    by_cases hn : n ∈ Icc 1 A
    · rw [ite_eq_left hn, abs_div, abs_of_pos hW, div_le_one hW]
      exact (hg n).trans (hdiv n hn)
    · simp only [ite_eq_right hn, abs_zero, zero_le_one]
  have hnorm :
      (∑ m ∈ Icc 1 A, ∑ n ∈ Icc 1 A, f m * g n * R (m * n)) =
        W ^ 2 * ∑ m ∈ Icc 1 A, ∑ n ∈ Icc 1 A, F m n := by
    rw [mul_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    simp only [F, a, b, ite_eq_left hm, ite_eq_left hn]
    field_simp
  rw [hnorm, abs_mul, abs_of_nonneg (sq_nonneg W)]
  have hR (d : ℕ) (hd : d ∈ Icc 1 A) : |R d| ≤ Cp * x ^ (-(4 : ℝ)) :=
    abs_remA_le_on_edge hε0 hx16 hy1 hyhalf hAε d hd
  have hab (m n : ℕ) : |a m * b n| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (ha m) (hb n) (abs_nonneg _) zero_le_one
  have hedge₁ : |∑ n ∈ Icc 1 A, F 1 n| ≤ y * (Cp * x ^ (-(4 : ℝ))) := by
    simpa only [F, one_mul] using abs_sum_box_edge (A := A) Subset.rfl
      (fun n => a 1 * b n) R (by positivity) hAy (fun n _ => hab 1 n) hR
  have hedge₂ : |∑ m ∈ Icc 2 A, F m 1| ≤ y * (Cp * x ^ (-(4 : ℝ))) := by
    simpa only [F, mul_one] using abs_sum_box_edge (Icc_subset_Icc_left (by omega : 1 ≤ (2 : ℕ)))
      (fun m => a m * b 1) R (by positivity) hAy (fun m _ => hab m 1) hR
  have hlarge₁ (m n : ℕ) (hm : A < m) : F m n = 0 := by
    have hm' : m ∉ Icc 1 A := fun h => (not_le_of_gt hm) (mem_Icc.mp h).2
    simp only [F, a, ite_eq_right hm', zero_mul]
  have hlarge₂ (m n : ℕ) (hn : A < n) : F m n = 0 := by
    have hn' : n ∉ Icc 1 A := fun h => (not_le_of_gt hn) (mem_Icc.mp h).2
    simp only [F, b, ite_eq_right hn', mul_zero, zero_mul]
  have hblock (j k : ℕ) :
      |∑ m ∈ Ioc (2 ^ j) (min (2 * 2 ^ j) A), ∑ n ∈ Ioc (2 ^ k) (min (2 * 2 ^ k) A), F m n| ≤
        Cd * y * x ^ (-δ) := by
    rw [trimmed_block_eq F hlarge₁ hlarge₂]
    let M : ℕ := 2 ^ j
    let N : ℕ := 2 ^ k
    change |∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), F m n| ≤ _
    by_cases hm : ∃ m ∈ Ioc M (2 * M), a m ≠ 0
    swap
    · push Not at hm
      have hzero : (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), F m n) = 0 := by
        refine sum_eq_zero fun m hm' => ?_
        simp [F, hm m hm']
      rw [hzero, abs_zero]
      positivity
    by_cases hn : ∃ n ∈ Ioc N (2 * N), b n ≠ 0
    swap
    · push Not at hn
      have hzero : (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), F m n) = 0 := by
        refine sum_eq_zero fun m _ => sum_eq_zero fun n hn' => ?_
        simp [F, hn n hn']
      rw [hzero, abs_zero]
      positivity
    obtain ⟨m, hm, ham⟩ := hm
    obtain ⟨n, hn, hbn⟩ := hn
    have hfm : f m ≠ 0 := fun h => ham (by simp [a, h])
    have hgn : g n ≠ 0 := fun h => hbn (by simp [b, h])
    have hM : 1 ≤ M := Nat.one_le_pow j 2 (by norm_num)
    have hN : 1 ≤ N := Nat.one_le_pow k 2 (by norm_num)
    have hMd := mem_Ioc.mp hm
    have hNd := mem_Ioc.mp hn
    have hGood : Good (τ / 2) x (M : ℝ) (N : ℝ) :=
      good_at_dyadic hτ0 (by linarith) (hU x hxU).2 hxlo hxhi
        (by exact_mod_cast hM) (by exact_mod_cast hN)
        (by exact_mod_cast hMd.1.le) (by exact_mod_cast hMd.2)
        (by exact_mod_cast hNd.1.le) (by exact_mod_cast hNd.2)
        (hgood m n hfm hgn)
    exact (hdy x y M N a b hxd hylo hyhi hM hN hGood ha hb).trans (by gcongr)
  have hbulk :
      |∑ m ∈ Icc 2 A, ∑ n ∈ Icc 2 A, F m n| ≤
        (Cl * (2 : ℝ) ^ (δ / 4) * Cd) * y * x ^ (-3 * δ / 4) := by
    have hcount : ((Nat.log 2 A : ℝ) + 1) ^ 2 ≤ Cl * ((2 : ℝ) ^ (δ / 4) * x ^ (δ / 4)) := by
      rw [← Real.mul_rpow (by norm_num) hx0.le]
      exact (hlog A hA1).trans (by gcongr; linarith)
    calc
      _ ≤ ((Nat.log 2 A : ℝ) + 1) ^ 2 * (Cd * y * x ^ (-δ)) := abs_sum_square_box_bulk F hblock
      _ ≤ (Cl * ((2 : ℝ) ^ (δ / 4) * x ^ (δ / 4))) * (Cd * y * x ^ (-δ)) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = (Cl * (2 : ℝ) ^ (δ / 4) * Cd) * y * (x ^ (δ / 4) * x ^ (-δ)) := by ring
      _ = _ := by rw [← Real.rpow_add hx0, show δ / 4 + -δ = -3 * δ / 4 by ring]
  have hsmall : y * (Cp * x ^ (-(4 : ℝ))) ≤ Cp * y * x ^ (-3 * δ / 4) := by
    calc
      _ = Cp * y * x ^ (-(4 : ℝ)) := by ring
      _ ≤ _ := by gcongr; linarith
  have hbox : |∑ m ∈ Icc 1 A, ∑ n ∈ Icc 1 A, F m n| ≤ Cb * y * x ^ (-3 * δ / 4) := by
    rw [sum_square_box_split hA1 F]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (by dsimp [Cb]; linarith only [hedge₁.trans hsmall, hedge₂.trans hsmall, hbulk])
  calc
    _ ≤ W ^ 2 * (Cb * y * x ^ (-3 * δ / 4)) := mul_le_mul_of_nonneg_left hbox (sq_nonneg W)
    _ = Cf ^ 2 * Cb * y * (x ^ (δ / 4) * x ^ (-3 * δ / 4)) := by
      have hW2 : W ^ 2 = Cf ^ 2 * x ^ (δ / 4) := by
        dsimp only [W]
        rw [mul_pow, ← Real.rpow_natCast (x ^ (δ / 8)) 2, ← Real.rpow_mul hx0.le,
          show δ / 8 * ((2 : ℕ) : ℝ) = δ / 4 by push_cast; ring]
      rw [hW2]
      ring
    _ = _ := by rw [← Real.rpow_add hx0, show δ / 4 + (-3 * δ / 4) = -(δ / 2) by ring]

end

end LegendreFloor.Bilinear

end BilinearConvolutionPart
