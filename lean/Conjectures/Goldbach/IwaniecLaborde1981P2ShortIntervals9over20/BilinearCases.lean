import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearPoisson
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearDyadic

open Finset BigOperators MeasureTheory
open scoped FourierTransform

namespace IwaniecLaborde

noncomputable section

/-! ### 1. Smooth Poisson truncation sum for Lemma 4 -/

lemma lemma4_pois_trunc_sum {r M N H : ℕ} {ε x y : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 100) (hr : r = ⌈4 / ε⌉₊ + 4)
    (hx : 16 ≤ x) (hy1 : 1 ≤ y) (hy2 : y ≤ x / 2)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hH2 : 2 ≤ H)
    (hH_lb : 4 * ((M : ℝ) * (N : ℝ)) / y * x ^ (2 * (ε / 20)) ≤ (H : ℝ))
    (hH_ub : (H : ℝ) ≤ 8 * x ^ ((1 : ℝ) / 7) * x ^ (2 * (ε / 20)))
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
  have hexp_tail : (1 : ℝ) / 7 + 2 * η - 2 * (r : ℝ) * η ≤ -(ε / 40) := by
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
    _ ≤ C_pois * y * (8 * x ^ ((1 : ℝ) / 7) * x ^ (2 * η)) * x ^ (-2 * (r : ℝ) * η) := by gcongr
    _ = 8 * C_pois * y * x ^ ((1 : ℝ) / 7 + 2 * η - 2 * (r : ℝ) * η) := by
        have hpow : x ^ ((1 : ℝ) / 7) * x ^ (2 * η) * x ^ (-2 * (r : ℝ) * η) =
            x ^ ((1 : ℝ) / 7 + 2 * η - 2 * (r : ℝ) * η) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
        calc C_pois * y * (8 * x ^ ((1 : ℝ) / 7) * x ^ (2 * η)) * x ^ (-2 * (r : ℝ) * η)
            = 8 * C_pois * y * (x ^ ((1 : ℝ) / 7) * x ^ (2 * η) * x ^ (-2 * (r : ℝ) * η)) := by ring
          _ = 8 * C_pois * y * x ^ ((1 : ℝ) / 7 + 2 * η - 2 * (r : ℝ) * η) := by rw [hpow]
    _ ≤ 8 * C_pois * y * x ^ (-(ε / 40)) := by gcongr

/-! ### 2. Case A (`M * N^2 ≤ y^(5/2) * x^(-1/2 - 6η)`) -/

lemma lemma4_caseA_bound {Ct ε x y ξ : ℝ} {M N H' : ℕ}
    (hCt : 0 < Ct)
    (hLt : ∀ (M T t : ℝ), 2 ≤ M → M ^ ((5 : ℝ) / 4) ≤ T → T < t → t ≤ 2 * T →
      ‖phiSumBR (phiOrderBR (1 / 4)) M t‖ ≤ Ct * (Real.sqrt (T / M) + 1 / M))
    (hx : 16 ≤ x) (hypos : 0 < y) (hξ0 : 0 < ξ) (hξx : ξ ≤ x)
    (hM : 2 ≤ M) (hN : 1 ≤ N) (hH' : 1 ≤ H')
    (hH'_le : (H' : ℝ) ≤ 8 * ((M : ℝ) * (N : ℝ)) / y * x ^ (2 * (ε / 20)))
    (hTmin : (M : ℝ) ^ ((5 : ℝ) / 4) ≤ (2 / 3) * (ξ / (4 * (N : ℝ) ^ 2)))
    (hA4 : (M : ℝ) * (N : ℝ) ^ 2 ≤ y ^ ((5 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2 - 6 * (ε / 20)))
    (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) :
    let Hset := (Finset.Icc (-(H' : ℤ)) (H' : ℤ)).filter (· ≠ 0)
    2 * ‖∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
      ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
        if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
          ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
            phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
        else 0‖ ≤
      (2 * (8 * Ct * 64 * Real.sqrt 32)) * (M : ℝ) * x ^ (-(ε / 20)) := by
  intro Hset
  let η : ℝ := ε / 20
  have hxpos : 0 < x := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htr := T_pos_triv_bound hCt hLt hM hN hH' hξ0 hTmin b hb
  have hsqrt_ub : Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ))) ≤
      Real.sqrt 32 * (x / y) ^ ((1 : ℝ) / 2) * x ^ η := by
    have h1 : 4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ)) ≤ 32 * (x / y) * x ^ (2 * η) := by
      calc 4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ))
          ≤ 4 * (8 * ((M : ℝ) * (N : ℝ)) / y * x ^ (2 * η)) * x / ((M : ℝ) * (N : ℝ)) := by gcongr
        _ = 32 * (x / y) * x ^ (2 * η) := by field_simp [hMpos.ne', hNpos.ne', hypos.ne']; ring
    calc Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ)))
        ≤ Real.sqrt (32 * (x / y) * x ^ (2 * η)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 32 * Real.sqrt (x / y) * Real.sqrt (x ^ (2 * η)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      _ = Real.sqrt 32 * (x / y) ^ ((1 : ℝ) / 2) * x ^ η := by
          rw [Real.sqrt_eq_rpow (x / y), Real.sqrt_eq_rpow (x ^ (2 * η)), ← Real.rpow_mul hxpos.le]
          congr 2; ring
  have hH2_ub : (H' : ℝ) ^ 2 ≤ 64 * ((M : ℝ) * (N : ℝ) / y) ^ 2 * x ^ (4 * η) := by
    calc (H' : ℝ) ^ 2 ≤ (8 * ((M : ℝ) * (N : ℝ)) / y * x ^ (2 * η)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hH'_le 2
      _ = 64 * ((M : ℝ) * (N : ℝ) / y) ^ 2 * (x ^ (2 * η)) ^ 2 := by ring
      _ = 64 * ((M : ℝ) * (N : ℝ) / y) ^ 2 * x ^ (4 * η) := by
          rw [← Real.rpow_natCast (x ^ (2 * η)) 2, ← Real.rpow_mul hxpos.le]; congr 2; ring
  have hcomb : ((M : ℝ) * (N : ℝ) / y) ^ 2 * (x / y) ^ ((1 : ℝ) / 2) * (x ^ (4 * η) * x ^ η) ≤
      (M : ℝ) * x ^ (-η) := by
    have hy52 : y ^ 2 * y ^ ((1 : ℝ) / 2) = y ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_add hypos]; norm_num
    have hrew : ((M : ℝ) * (N : ℝ) / y) ^ 2 * (x / y) ^ ((1 : ℝ) / 2) =
        (M : ℝ) * (((M : ℝ) * (N : ℝ) ^ 2) / y ^ ((5 : ℝ) / 2)) * x ^ ((1 : ℝ) / 2) := by
      rw [Real.div_rpow hxpos.le hypos.le, ← hy52]
      have hy2pos : (0 : ℝ) < y ^ 2 := by positivity
      have hy12pos : (0 : ℝ) < y ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hypos _
      field_simp [hy2pos.ne', hy12pos.ne']
    rw [hrew]
    have hP_div : (M : ℝ) * (N : ℝ) ^ 2 / y ^ ((5 : ℝ) / 2) ≤ x ^ (-(1 : ℝ) / 2 - 6 * η) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hypos _)]
      dsimp [η]
      linarith only [hA4]
    calc (M : ℝ) * (((M : ℝ) * (N : ℝ) ^ 2) / y ^ ((5 : ℝ) / 2)) * x ^ ((1 : ℝ) / 2) *
          (x ^ (4 * η) * x ^ η)
        ≤ (M : ℝ) * x ^ (-(1 : ℝ) / 2 - 6 * η) * x ^ ((1 : ℝ) / 2) * (x ^ (4 * η) * x ^ η) := by
          gcongr
      _ = (M : ℝ) * x ^ (-η) := by
          rw [mul_assoc (M : ℝ), mul_assoc (M : ℝ), ← Real.rpow_add hxpos,
            ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          congr 2; ring
  calc 2 * ‖_‖ ≤ 2 * (8 * Ct * (H' : ℝ) ^ 2 * Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ)))) := by
        gcongr
    _ ≤ 2 * (8 * Ct * (64 * ((M : ℝ) * (N : ℝ) / y) ^ 2 * x ^ (4 * η)) *
          (Real.sqrt 32 * (x / y) ^ ((1 : ℝ) / 2) * x ^ η)) := by gcongr
    _ = (2 * (8 * Ct * 64 * Real.sqrt 32)) *
          (((M : ℝ) * (N : ℝ) / y) ^ 2 * (x / y) ^ ((1 : ℝ) / 2) * (x ^ (4 * η) * x ^ η)) := by ring
    _ ≤ (2 * (8 * Ct * 64 * Real.sqrt 32)) * ((M : ℝ) * x ^ (-η)) := by gcongr
    _ = (2 * (8 * Ct * 64 * Real.sqrt 32)) * (M : ℝ) * x ^ (-η) := by ring

/-! ### 3. Case B (`M * N^2 ≥ y^(5/2) * x^(-1/2 - 6η)`) split into `U` bound + 4-term rpow bound -/

private lemma lemma4_caseB_U_unif {Ct Cl Cb η x ξ K_ub : ℝ} {M N H' : ℕ}
    (hCt : 0 < Ct) (hCl : 0 < Cl) (hCb : 0 < Cb) (hη : 0 < η)
    (hLt : ∀ (M T t : ℝ), 2 ≤ M → M ^ ((5 : ℝ) / 4) ≤ T → T < t → t ≤ 2 * T →
      ‖phiSumBR (phiOrderBR (1 / 4)) M t‖ ≤ Ct * (Real.sqrt (T / M) + 1 / M))
    (hlog : ∀ K : ℕ, 1 ≤ K → ((Nat.log 2 K : ℝ) + 1) ^ 2 ≤ Cl * ((K : ℝ) + 1) ^ η)
    (hblk : ∀ (M q K K₁ : ℕ) (ξ α : ℝ),
      2 ≤ M → 1 ≤ q → 1 ≤ K → K < K₁ → K₁ ≤ 2 * K →
      0 < ξ → (M : ℝ) ^ ((5 : ℝ) / 4) ≤ (K : ℝ) * ξ / (q : ℝ) →
      ‖∑ k ∈ Finset.Ioc K K₁,
        eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ))‖ ≤
      Cb * ((ξ / ((q : ℝ) * (M : ℝ))) ^ ((4 : ℝ) / 7) * (K : ℝ) ^ ((9 : ℝ) / 7) +
           (K : ℝ) ^ ((3 : ℝ) / 2) + (K : ℝ) / (M : ℝ)))
    (hx : 16 ≤ x) (hξ0 : 0 < ξ) (hξx : ξ ≤ x)
    (hM : 2 ≤ M) (hN : 1 ≤ N) (hH' : 1 ≤ H')
    (hKmax_le : 4 * (H' : ℝ) * (N : ℝ) ≤ K_ub)
    (hKmax_x : 4 * (H' : ℝ) * (N : ℝ) + 1 ≤ x)
    (hTmin : (M : ℝ) ^ ((5 : ℝ) / 4) ≤ (2 / 3) * (ξ / (4 * (N : ℝ) ^ 2)))
    (α : ℝ) {n₁ n₂ : ℕ} (hn₁ : n₁ ∈ Finset.Ioc N (2 * N)) (hn₂ : n₂ ∈ Finset.Ioc N (2 * N)) :
    let P : ℝ := (M : ℝ) * (N : ℝ) ^ 2
    ‖∑ k ∈ Finset.Icc 1 (4 * H' * N),
      eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 4)) (M : ℝ)
        ((k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)))‖ ≤
      2 * Ct * Real.sqrt (x / P) +
      (Cl * x ^ η) * (Cb * ((x / P) ^ ((4 : ℝ) / 7) * K_ub ^ ((9 : ℝ) / 7) +
        K_ub ^ ((3 : ℝ) / 2) + K_ub / (M : ℝ))) := by
  intro P
  have hxpos : 0 < x := by linarith only [hx]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hKub_pos : 0 < K_ub := lt_of_lt_of_le (by positivity) hKmax_le
  let q : ℕ := n₁ * n₂
  have hn₁gt : (N : ℝ) < (n₁ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₁).1
  have hn₁le : (n₁ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₁).2
  have hn₂gt : (N : ℝ) < (n₂ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₂).1
  have hn₂le : (n₂ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₂).2
  have hq_lb : (N : ℝ) ^ 2 < (q : ℝ) := by dsimp [q]; push_cast; nlinarith only [hn₁gt, hn₂gt, hNpos]
  have hq_ub : (q : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by dsimp [q]; push_cast; nlinarith only [hn₁le, hn₂le, hNpos]
  have hq1 : 1 ≤ q := by
    have := (Finset.mem_Ioc.mp hn₁).1; have := (Finset.mem_Ioc.mp hn₂).1
    dsimp [q]; exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
  let Kmax : ℕ := 4 * H' * N
  have hKmax1 : 1 ≤ Kmax := by dsimp [Kmax]; nlinarith only [hH', hN]
  have hsplit1 : Finset.Icc 1 Kmax = insert 1 (Finset.Icc 2 Kmax) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit1, Finset.sum_insert (by simp)]
  have hk1_bound : ‖eC (-α * ((1 : ℕ) : ℝ)) *
      phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) (((1 : ℕ) : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)))‖ ≤
      2 * Ct * Real.sqrt (x / P) := by
    rw [norm_mul, norm_eC, one_mul, Nat.cast_one, one_mul]
    let t1 : ℝ := ξ / (q : ℝ)
    have ht1_eq : ξ / ((n₁ : ℝ) * (n₂ : ℝ)) = t1 := by dsimp [t1, q]; push_cast; rfl
    rw [ht1_eq]
    have ht1_pos : 0 < t1 := by dsimp [t1]; positivity
    let T1 : ℝ := (2 / 3) * t1
    have hT1_ge : (M : ℝ) ^ ((5 : ℝ) / 4) ≤ T1 := hTmin.trans (by dsimp [T1, t1]; gcongr)
    have hphi1 := hLt (M : ℝ) T1 t1 (by exact_mod_cast hM) hT1_ge
      (by dsimp [T1]; linarith only [ht1_pos]) (by dsimp [T1]; linarith only [ht1_pos])
    have hT1M : 1 ≤ T1 / (M : ℝ) := by
      rw [one_le_div hMpos]
      have hMle : (M : ℝ) ≤ (M : ℝ) ^ ((5 : ℝ) / 4) := by
        conv_lhs => rw [← Real.rpow_one (M : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ M by omega)) (by norm_num)
      exact hMle.trans hT1_ge
    have h1M : 1 / (M : ℝ) ≤ Real.sqrt (T1 / (M : ℝ)) := by
      have h1 : 1 / (M : ℝ) ≤ 1 := by rw [div_le_one hMpos]; exact_mod_cast (show 1 ≤ M by omega)
      have h2 : 1 ≤ Real.sqrt (T1 / (M : ℝ)) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT1M
      linarith only [h1, h2]
    have hT1_ub : T1 / (M : ℝ) ≤ x / P := by
      have h1 : t1 / (M : ℝ) ≤ x / P := by
        dsimp [t1, P]
        calc ξ / (q : ℝ) / (M : ℝ) = ξ / ((M : ℝ) * (q : ℝ)) := by ring
          _ ≤ x / ((M : ℝ) * (N : ℝ) ^ 2) := by gcongr
      calc T1 / (M : ℝ) = (2 / 3) * (t1 / (M : ℝ)) := by dsimp [T1]; ring
        _ ≤ t1 / (M : ℝ) := by linarith only [div_nonneg ht1_pos.le hMpos.le]
        _ ≤ x / P := h1
    calc ‖phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) t1‖
        ≤ Ct * (Real.sqrt (T1 / (M : ℝ)) + 1 / (M : ℝ)) := hphi1
      _ ≤ Ct * (2 * Real.sqrt (T1 / (M : ℝ))) := by gcongr; linarith only [h1M]
      _ ≤ Ct * (2 * Real.sqrt (x / P)) := by gcongr
      _ = 2 * Ct * Real.sqrt (x / P) := by ring
  have hdyad_bound : ‖∑ k ∈ Finset.Icc 2 Kmax,
      eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 4)) (M : ℝ)
        ((k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)))‖ ≤
      (Cl * x ^ η) * (Cb * ((x / P) ^ ((4 : ℝ) / 7) * K_ub ^ ((9 : ℝ) / 7) +
        K_ub ^ ((3 : ℝ) / 2) + K_ub / (M : ℝ))) := by
    rw [sum_Icc_two_eq_sum_dyadic]
    have hblock : ∀ j ∈ Finset.range (Nat.log 2 Kmax + 1),
        ‖∑ k ∈ Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) Kmax),
          eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 4)) (M : ℝ)
            ((k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)))‖ ≤
        Cb * ((x / P) ^ ((4 : ℝ) / 7) * K_ub ^ ((9 : ℝ) / 7) +
          K_ub ^ ((3 : ℝ) / 2) + K_ub / (M : ℝ)) := by
      intro j _
      by_cases hlt : 2 ^ j < Kmax
      · let K := 2 ^ j
        let K₁ := min (2 * K) Kmax
        have hK1 : 1 ≤ K := Nat.one_le_pow j 2 (by norm_num)
        have hKK₁ : K < K₁ := lt_min (by omega) hlt
        have hK₁2 : K₁ ≤ 2 * K := min_le_left _ _
        have hK_le_Kub : (K : ℝ) ≤ K_ub := by
          have h1 : (K : ℝ) ≤ (Kmax : ℝ) := by exact_mod_cast hlt.le
          have hKm : (Kmax : ℝ) = 4 * (H' : ℝ) * (N : ℝ) := by dsimp [Kmax]; push_cast; ring
          linarith only [h1, hKm, hKmax_le]
        have hTK : (M : ℝ) ^ ((5 : ℝ) / 4) ≤ (K : ℝ) * ξ / (q : ℝ) := by
          have h1 : (2 / 3) * (ξ / (4 * (N : ℝ) ^ 2)) ≤ ξ / (q : ℝ) := by
            calc (2 / 3) * (ξ / (4 * (N : ℝ) ^ 2)) ≤ 1 * (ξ / (4 * (N : ℝ) ^ 2)) := by gcongr; norm_num
              _ = ξ / (4 * (N : ℝ) ^ 2) := one_mul _
              _ ≤ ξ / (q : ℝ) := by gcongr
          have h2 : ξ / (q : ℝ) ≤ (K : ℝ) * ξ / (q : ℝ) := by
            calc ξ / (q : ℝ) = 1 * ξ / (q : ℝ) := by ring
              _ ≤ (K : ℝ) * ξ / (q : ℝ) := by gcongr; exact_mod_cast hK1
          exact hTmin.trans (h1.trans h2)
        have hrewq : ∀ k : ℕ, (k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)) = (k : ℝ) * ξ / (q : ℝ) := by
          intro k; dsimp [q]; push_cast; rfl
        simp_rw [hrewq]
        have hb_j := hblk M q K K₁ ξ α hM hq1 hK1 hKK₁ hK₁2 hξ0 hTK
        have hRq : ξ / ((q : ℝ) * (M : ℝ)) ≤ x / P := by
          dsimp [P]; rw [mul_comm (q : ℝ) (M : ℝ)]; gcongr
        exact hb_j.trans (by gcongr)
      · have hempty : Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) Kmax) = ∅ := by
          ext k; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
        rw [hempty, Finset.sum_empty, norm_zero]
        positivity
    have hlog_le : ((Nat.log 2 Kmax + 1 : ℕ) : ℝ) ≤ Cl * x ^ η := by
      have h1 : ((Nat.log 2 Kmax + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 Kmax : ℝ) + 1) ^ 2 := by
        push_cast
        have hge1 : (1 : ℝ) ≤ (Nat.log 2 Kmax : ℝ) + 1 := by
          linarith only [Nat.cast_nonneg (α := ℝ) (Nat.log 2 Kmax)]
        nlinarith only [hge1]
      have h2 := hlog Kmax hKmax1
      have h3 : (Kmax : ℝ) + 1 ≤ x := by
        have hKm : (Kmax : ℝ) = 4 * (H' : ℝ) * (N : ℝ) := by dsimp [Kmax]; push_cast; ring
        linarith only [hKm, hKmax_x]
      calc ((Nat.log 2 Kmax + 1 : ℕ) : ℝ) ≤ Cl * ((Kmax : ℝ) + 1) ^ η := h1.trans h2
        _ ≤ Cl * x ^ η := by gcongr
    calc _ ≤ ∑ j ∈ Finset.range (Nat.log 2 Kmax + 1),
          ‖∑ k ∈ Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) Kmax),
            eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 4)) (M : ℝ)
              ((k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 Kmax + 1),
          (Cb * ((x / P) ^ ((4 : ℝ) / 7) * K_ub ^ ((9 : ℝ) / 7) +
            K_ub ^ ((3 : ℝ) / 2) + K_ub / (M : ℝ))) := Finset.sum_le_sum hblock
      _ = ((Nat.log 2 Kmax + 1 : ℕ) : ℝ) *
          (Cb * ((x / P) ^ ((4 : ℝ) / 7) * K_ub ^ ((9 : ℝ) / 7) +
            K_ub ^ ((3 : ℝ) / 2) + K_ub / (M : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (Cl * x ^ η) *
          (Cb * ((x / P) ^ ((4 : ℝ) / 7) * K_ub ^ ((9 : ℝ) / 7) +
            K_ub ^ ((3 : ℝ) / 2) + K_ub / (M : ℝ))) := by gcongr
  exact (norm_add_le _ _).trans (add_le_add hk1_bound hdyad_bound)

private lemma caseB_term1 {ε x y : ℝ} {M N : ℕ}
    (hε0 : 0 < ε) (hx : 16 ≤ x) (hy1 : x ^ ((2 : ℝ) / 5) ≤ y)
    (hM : 2 ≤ M) (hN : 1 ≤ N)
    (hM_lb : (1 / 4) * x ^ ((5 : ℝ) / 14 + 19 * (ε / 20)) ≤ (M : ℝ))
    (hA4 : y ^ ((5 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2 - 6 * (ε / 20)) ≤ (M : ℝ) * (N : ℝ) ^ 2) :
    let η : ℝ := ε / 20
    let P : ℝ := (M : ℝ) * (N : ℝ) ^ 2
    x ^ (2 * η) * Real.sqrt (x / P) ≤ 4 * (M : ℝ) * x ^ (-η) := by
  intro η P
  have hηpos : 0 < η := by dsimp [η]; linarith only [hε0]
  have hxpos : 0 < x := by linarith only [hx]
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hy52_ge_x : x ≤ y ^ ((5 : ℝ) / 2) := by
    calc x = (x ^ ((2 : ℝ) / 5)) ^ ((5 : ℝ) / 2) := by rw [← Real.rpow_mul hxpos.le]; norm_num
      _ ≤ y ^ ((5 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hy1 (by norm_num)
  have hP_lb : x ^ ((1 : ℝ) / 2 - 6 * η) ≤ P := by
    calc x ^ ((1 : ℝ) / 2 - 6 * η) = x * x ^ (-(1 : ℝ) / 2 - 6 * η) := by
          conv_rhs => lhs; rw [← Real.rpow_one x]
          rw [← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ y ^ ((5 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2 - 6 * η) := by gcongr
      _ ≤ P := hA4
  have hM2_lb : (1 / 16) * x ^ ((5 : ℝ) / 7 + 38 * η) ≤ (M : ℝ) ^ 2 := by
    calc (1 / 16) * x ^ ((5 : ℝ) / 7 + 38 * η) =
          ((1 / 4) * x ^ ((5 : ℝ) / 14 + 19 * η)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ ((5 : ℝ) / 14 + 19 * η)) 2,
            ← Real.rpow_mul hxpos.le]
          congr 1; norm_num; congr 1; push_cast; ring
      _ ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hM_lb 2
  have hM2P_lb : (1 / 16) * x ^ ((17 : ℝ) / 14 + 32 * η) ≤ (M : ℝ) ^ 2 * P := by
    calc (1 / 16) * x ^ ((17 : ℝ) / 14 + 32 * η)
        = ((1 / 16) * x ^ ((5 : ℝ) / 7 + 38 * η)) * x ^ ((1 : ℝ) / 2 - 6 * η) := by
          rw [mul_assoc, ← Real.rpow_add hxpos]; congr 2; ring
      _ ≤ (M : ℝ) ^ 2 * P := mul_le_mul hM2_lb hP_lb (by positivity) (by positivity)
  have hsq : (x ^ (2 * η) * Real.sqrt (x / P)) ^ 2 ≤ (4 * (M : ℝ) * x ^ (-η)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
      ← Real.rpow_natCast (x ^ (2 * η)) 2, ← Real.rpow_mul hxpos.le,
      ← Real.rpow_natCast (x ^ (-η)) 2, ← Real.rpow_mul hxpos.le]
    have h1 : x ^ (2 * η * ((2 : ℕ) : ℝ)) * (x / P) = x ^ (1 + 4 * η) / P := by
      push_cast; rw [mul_div_assoc']; congr 1
      conv_lhs => rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hxpos]; congr 1; ring
    rw [h1, div_le_iff₀ hPpos]
    have h2 : (4 : ℝ) ^ 2 * (M : ℝ) ^ 2 * x ^ (-η * ((2 : ℕ) : ℝ)) * P =
        16 * ((M : ℝ) ^ 2 * P) * x ^ (-2 * η) := by push_cast; ring
    rw [h2]
    calc x ^ (1 + 4 * η) ≤ x ^ ((17 : ℝ) / 14 + 30 * η) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hηpos])
      _ = 16 * ((1 / 16) * x ^ ((17 : ℝ) / 14 + 32 * η)) * x ^ (-2 * η) := by
          rw [show 16 * (1 / 16 * x ^ ((17 : ℝ) / 14 + 32 * η)) * x ^ (-2 * η) =
            x ^ ((17 : ℝ) / 14 + 32 * η) * x ^ (-2 * η) by ring, ← Real.rpow_add hxpos]
          congr 1; ring
      _ ≤ 16 * ((M : ℝ) ^ 2 * P) * x ^ (-2 * η) := by gcongr
  have hL : 0 ≤ x ^ (2 * η) * Real.sqrt (x / P) := by positivity
  have hR : 0 ≤ 4 * (M : ℝ) * x ^ (-η) := by positivity
  nlinarith only [hsq, hL, hR]

private lemma caseB_term2 {ε x y : ℝ} {M N : ℕ}
    (hε0 : 0 < ε) (hx : 16 ≤ x) (hypos : 0 < y)
    (hM : 2 ≤ M) (hN : 1 ≤ N)
    (hNub : (N : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε))
    (hA4 : y ^ ((5 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2 - 6 * (ε / 20)) ≤ (M : ℝ) * (N : ℝ) ^ 2) :
    let η : ℝ := ε / 20
    let P : ℝ := (M : ℝ) * (N : ℝ) ^ 2
    let K_ub : ℝ := 32 * (P / y) * x ^ (2 * η)
    x ^ (3 * η) * ((x / P) ^ ((4 : ℝ) / 7) * K_ub ^ ((9 : ℝ) / 7)) ≤
      32 ^ ((9 : ℝ) / 7) * (M : ℝ) * x ^ (-η) := by
  intro η P K_ub
  have hxpos : 0 < x := by linarith only [hx]
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hKub_rpow : K_ub ^ ((9 : ℝ) / 7) =
      32 ^ ((9 : ℝ) / 7) * P ^ ((9 : ℝ) / 7) * y ^ (-(9 : ℝ) / 7) * x ^ (18 * η / 7) := by
    dsimp [K_ub]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow hPpos.le hypos.le, ← Real.rpow_mul hxpos.le,
      div_eq_mul_inv (P ^ _), ← Real.rpow_neg hypos.le]
    have h1 : 2 * η * ((9 : ℝ) / 7) = 18 * η / 7 := by ring
    have h2 : -((9 : ℝ) / 7) = -(9 : ℝ) / 7 := by ring
    rw [h1, h2]; ring
  have hPM : P ^ (-(4 : ℝ) / 7) * P ^ ((9 : ℝ) / 7) = (M : ℝ) * (N : ℝ) ^ 2 * P ^ (-(2 : ℝ) / 7) := by
    rw [← Real.rpow_add hPpos]
    have h1 : -(4 : ℝ) / 7 + 9 / 7 = 5 / 7 := by norm_num
    have h2 : (M : ℝ) * (N : ℝ) ^ 2 * P ^ (-(2 : ℝ) / 7) = P * P ^ (-(2 : ℝ) / 7) := rfl
    rw [h1, h2]
    conv_rhs => lhs; rw [← Real.rpow_one P]
    rw [← Real.rpow_add hPpos]; norm_num
  have hPneg : P ^ (-(2 : ℝ) / 7) ≤ y ^ (-(5 : ℝ) / 7) * x ^ ((1 : ℝ) / 7 + 12 * η / 7) := by
    calc P ^ (-(2 : ℝ) / 7)
        ≤ (y ^ ((5 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2 - 6 * η)) ^ (-(2 : ℝ) / 7) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hA4 (by norm_num)
      _ = y ^ (-(5 : ℝ) / 7) * x ^ ((1 : ℝ) / 7 + 12 * η / 7) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hypos.le, ← Real.rpow_mul hxpos.le]
          congr 1 <;> congr 1 <;> ring
  have hN2_ub : (N : ℝ) ^ 2 ≤ y ^ 2 * x ^ (-(5 : ℝ) / 7 - 2 * ε) := by
    calc (N : ℝ) ^ 2 ≤ (y * x ^ (-(5 : ℝ) / 14 - ε)) ^ 2 := pow_le_pow_left₀ hNpos.le hNub 2
      _ = y ^ 2 * x ^ (-(5 : ℝ) / 7 - 2 * ε) := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ (-(5 : ℝ) / 14 - ε)) 2,
            ← Real.rpow_mul hxpos.le]; congr 2; push_cast; ring
  have hsimp : x ^ (3 * η) * ((x / P) ^ ((4 : ℝ) / 7) * K_ub ^ ((9 : ℝ) / 7)) =
      32 ^ ((9 : ℝ) / 7) * (M : ℝ) * ((N : ℝ) ^ 2 * P ^ (-(2 : ℝ) / 7)) *
        y ^ (-(9 : ℝ) / 7) * x ^ ((4 : ℝ) / 7 + 39 * η / 7) := by
    rw [hKub_rpow, Real.div_rpow hxpos.le hPpos.le, div_eq_mul_inv (x ^ _), ← Real.rpow_neg hPpos.le]
    have hneg : -((4 : ℝ) / 7) = -(4 : ℝ) / 7 := by ring
    rw [hneg]
    have hxpow : x ^ (3 * η) * x ^ ((4 : ℝ) / 7) * x ^ (18 * η / 7) =
        x ^ ((4 : ℝ) / 7 + 39 * η / 7) := by
      rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
    calc x ^ (3 * η) * (x ^ ((4 : ℝ) / 7) * P ^ (-(4 : ℝ) / 7) *
          (32 ^ ((9 : ℝ) / 7) * P ^ ((9 : ℝ) / 7) * y ^ (-(9 : ℝ) / 7) * x ^ (18 * η / 7)))
        = 32 ^ ((9 : ℝ) / 7) * (P ^ (-(4 : ℝ) / 7) * P ^ ((9 : ℝ) / 7)) *
          y ^ (-(9 : ℝ) / 7) * (x ^ (3 * η) * x ^ ((4 : ℝ) / 7) * x ^ (18 * η / 7)) := by ring
      _ = 32 ^ ((9 : ℝ) / 7) * (M : ℝ) * ((N : ℝ) ^ 2 * P ^ (-(2 : ℝ) / 7)) *
          y ^ (-(9 : ℝ) / 7) * x ^ ((4 : ℝ) / 7 + 39 * η / 7) := by
          rw [hPM, hxpow]; ring
  rw [hsimp]
  calc _ ≤ 32 ^ ((9 : ℝ) / 7) * (M : ℝ) *
        ((y ^ 2 * x ^ (-(5 : ℝ) / 7 - 2 * ε)) *
          (y ^ (-(5 : ℝ) / 7) * x ^ ((1 : ℝ) / 7 + 12 * η / 7))) *
        y ^ (-(9 : ℝ) / 7) * x ^ ((4 : ℝ) / 7 + 39 * η / 7) := by gcongr
    _ = 32 ^ ((9 : ℝ) / 7) * (M : ℝ) * x ^ (-2 * ε + 51 * η / 7) := by
        have hy_cancel : y ^ 2 * y ^ (-(5 : ℝ) / 7) * y ^ (-(9 : ℝ) / 7) = 1 := by
          rw [← Real.rpow_natCast y 2, ← Real.rpow_add hypos, ← Real.rpow_add hypos]; norm_num
        have hx_comb : x ^ (-(5 : ℝ) / 7 - 2 * ε) * x ^ ((1 : ℝ) / 7 + 12 * η / 7) *
            x ^ ((4 : ℝ) / 7 + 39 * η / 7) = x ^ (-2 * ε + 51 * η / 7) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
        calc 32 ^ ((9 : ℝ) / 7) * (M : ℝ) *
              (y ^ 2 * x ^ (-(5 : ℝ) / 7 - 2 * ε) *
                (y ^ (-(5 : ℝ) / 7) * x ^ ((1 : ℝ) / 7 + 12 * η / 7))) *
              y ^ (-(9 : ℝ) / 7) * x ^ ((4 : ℝ) / 7 + 39 * η / 7)
            = 32 ^ ((9 : ℝ) / 7) * (M : ℝ) *
              (y ^ 2 * y ^ (-(5 : ℝ) / 7) * y ^ (-(9 : ℝ) / 7)) *
              (x ^ (-(5 : ℝ) / 7 - 2 * ε) * x ^ ((1 : ℝ) / 7 + 12 * η / 7) *
                x ^ ((4 : ℝ) / 7 + 39 * η / 7)) := by ring
          _ = 32 ^ ((9 : ℝ) / 7) * (M : ℝ) * x ^ (-2 * ε + 51 * η / 7) := by
              rw [hy_cancel, hx_comb, mul_one]
    _ ≤ 32 ^ ((9 : ℝ) / 7) * (M : ℝ) * x ^ (-η) := by
        gcongr; dsimp [η]; linarith only [hε0]

private lemma caseB_term3 {ε x y : ℝ} {M N : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 100)
    (hx : 16 ≤ x) (hypos : 0 < y) (hy2 : y ≤ x ^ ((1 : ℝ) / 2))
    (hM : 2 ≤ M) (hN : 1 ≤ N)
    (hMub : (M : ℝ) ≤ y * x ^ (-ε)) (hNub : (N : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε)) :
    let η : ℝ := ε / 20
    let P : ℝ := (M : ℝ) * (N : ℝ) ^ 2
    let K_ub : ℝ := 32 * (P / y) * x ^ (2 * η)
    x ^ (3 * η) * K_ub ^ ((3 : ℝ) / 2) ≤ 32 ^ ((3 : ℝ) / 2) * (M : ℝ) * x ^ (-η) := by
  intro η P K_ub
  have hηsmall : η < 1 / 2000 := by dsimp [η]; linarith only [hε1]
  have hxpos : 0 < x := by linarith only [hx]
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hKub32 : K_ub ^ ((3 : ℝ) / 2) =
      32 ^ ((3 : ℝ) / 2) * (M : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ 3 * y ^ (-(3 : ℝ) / 2)) *
        x ^ (3 * η) := by
    dsimp [K_ub, P]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) hypos.le,
      Real.mul_rpow hMpos.le (by positivity),
      ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hNpos.le,
      ← Real.rpow_mul hxpos.le,
      div_eq_mul_inv (_ * _), ← Real.rpow_neg hypos.le]
    have hM32 : (M : ℝ) ^ ((3 : ℝ) / 2) = (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) := by
      conv_rhs => lhs; rw [← Real.rpow_one (M : ℝ)]
      rw [← Real.rpow_add hMpos]; norm_num
    have hN3 : (N : ℝ) ^ (((2 : ℕ) : ℝ) * ((3 : ℝ) / 2)) = (N : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast (N : ℝ) 3]; congr 1; norm_num
    have h3e : 2 * η * ((3 : ℝ) / 2) = 3 * η := by ring
    have hneg : -((3 : ℝ) / 2) = -(3 : ℝ) / 2 := by ring
    rw [hM32, hN3, h3e, hneg]; ring
  have hM12 : (M : ℝ) ^ ((1 : ℝ) / 2) ≤ y ^ ((1 : ℝ) / 2) := by
    have hMy : (M : ℝ) ≤ y := hMub.trans (by
      calc y * x ^ (-ε) ≤ y * 1 := by
            gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hε0])
        _ = y := mul_one y)
    exact Real.rpow_le_rpow hMpos.le hMy (by norm_num)
  have hN3_ub : (N : ℝ) ^ 3 ≤ y ^ 3 * x ^ (-(15 : ℝ) / 14) := by
    have hN_short : (N : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14) :=
      hNub.trans (by gcongr; linarith only [hε0])
    calc (N : ℝ) ^ 3 ≤ (y * x ^ (-(5 : ℝ) / 14)) ^ 3 := pow_le_pow_left₀ hNpos.le hN_short 3
      _ = y ^ 3 * x ^ (-(15 : ℝ) / 14) := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ (-(5 : ℝ) / 14)) 3,
            ← Real.rpow_mul hxpos.le]; congr 2; norm_num
  have hy2x : y ^ 2 ≤ x := by
    calc y ^ 2 ≤ (x ^ ((1 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ hypos.le hy2 2
      _ = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
  rw [hKub32]
  calc x ^ (3 * η) * (32 ^ ((3 : ℝ) / 2) * (M : ℝ) *
        ((M : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ 3 * y ^ (-(3 : ℝ) / 2)) * x ^ (3 * η))
      ≤ x ^ (3 * η) * (32 ^ ((3 : ℝ) / 2) * (M : ℝ) *
        (y ^ ((1 : ℝ) / 2) * (y ^ 3 * x ^ (-(15 : ℝ) / 14)) * y ^ (-(3 : ℝ) / 2)) * x ^ (3 * η)) := by
        gcongr
    _ = 32 ^ ((3 : ℝ) / 2) * (M : ℝ) * y ^ 2 * x ^ (-(15 : ℝ) / 14 + 6 * η) := by
        have hy2_eq : y ^ ((1 : ℝ) / 2) * y ^ 3 * y ^ (-(3 : ℝ) / 2) = y ^ 2 := by
          rw [← Real.rpow_natCast y 3, ← Real.rpow_add hypos, ← Real.rpow_add hypos]; norm_num
        have hx_eq : x ^ (3 * η) * x ^ (-(15 : ℝ) / 14) * x ^ (3 * η) =
            x ^ (-(15 : ℝ) / 14 + 6 * η) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
        calc x ^ (3 * η) * (32 ^ ((3 : ℝ) / 2) * (M : ℝ) *
              (y ^ ((1 : ℝ) / 2) * (y ^ 3 * x ^ (-(15 : ℝ) / 14)) * y ^ (-(3 : ℝ) / 2)) * x ^ (3 * η))
            = 32 ^ ((3 : ℝ) / 2) * (M : ℝ) * (y ^ ((1 : ℝ) / 2) * y ^ 3 * y ^ (-(3 : ℝ) / 2)) *
              (x ^ (3 * η) * x ^ (-(15 : ℝ) / 14) * x ^ (3 * η)) := by ring
          _ = 32 ^ ((3 : ℝ) / 2) * (M : ℝ) * y ^ 2 * x ^ (-(15 : ℝ) / 14 + 6 * η) := by
              rw [hy2_eq, hx_eq]
    _ ≤ 32 ^ ((3 : ℝ) / 2) * (M : ℝ) * x * x ^ (-(15 : ℝ) / 14 + 6 * η) := by gcongr
    _ = 32 ^ ((3 : ℝ) / 2) * (M : ℝ) * x ^ (-(1 : ℝ) / 14 + 6 * η) := by
        rw [mul_assoc (32 ^ ((3 : ℝ) / 2) * (M : ℝ))]
        congr 1
        conv_lhs => lhs; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hxpos]; congr 1; ring
    _ ≤ 32 ^ ((3 : ℝ) / 2) * (M : ℝ) * x ^ (-η) := by
        gcongr; linarith only [hηsmall]

private lemma caseB_term4 {ε x y : ℝ} {M N : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 100)
    (hx : 16 ≤ x) (hypos : 0 < y) (hy2 : y ≤ x ^ ((1 : ℝ) / 2))
    (hM : 2 ≤ M) (hN : 1 ≤ N)
    (hNub : (N : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε)) :
    let η : ℝ := ε / 20
    let P : ℝ := (M : ℝ) * (N : ℝ) ^ 2
    let K_ub : ℝ := 32 * (P / y) * x ^ (2 * η)
    x ^ (3 * η) * (K_ub / (M : ℝ)) ≤ 32 * (M : ℝ) * x ^ (-η) := by
  intro η P K_ub
  have hηsmall : η < 1 / 2000 := by dsimp [η]; linarith only [hε1]
  have hxpos : 0 < x := by linarith only [hx]
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN2y : (N : ℝ) ^ 2 / y ≤ x ^ (-(3 : ℝ) / 14) := by
    have hN_short : (N : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14) :=
      hNub.trans (by gcongr; linarith only [hε0])
    have hN2_s : (N : ℝ) ^ 2 ≤ y ^ 2 * x ^ (-(5 : ℝ) / 7) := by
      calc (N : ℝ) ^ 2 ≤ (y * x ^ (-(5 : ℝ) / 14)) ^ 2 := pow_le_pow_left₀ hNpos.le hN_short 2
        _ = y ^ 2 * x ^ (-(5 : ℝ) / 7) := by
            rw [mul_pow, ← Real.rpow_natCast (x ^ (-(5 : ℝ) / 14)) 2,
              ← Real.rpow_mul hxpos.le]; congr 2; norm_num
    rw [div_le_iff₀ hypos]
    calc (N : ℝ) ^ 2 ≤ y * x ^ (-(5 : ℝ) / 7) * y := by linarith only [hN2_s]
      _ ≤ x ^ ((1 : ℝ) / 2) * x ^ (-(5 : ℝ) / 7) * y := by gcongr
      _ = x ^ (-(3 : ℝ) / 14) * y := by rw [← Real.rpow_add hxpos]; norm_num
  have hKM : K_ub / (M : ℝ) = 32 * ((N : ℝ) ^ 2 / y) * x ^ (2 * η) := by
    dsimp [K_ub, P]; field_simp [hMpos.ne', hypos.ne']
  rw [hKM]
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  calc x ^ (3 * η) * (32 * ((N : ℝ) ^ 2 / y) * x ^ (2 * η))
      ≤ x ^ (3 * η) * (32 * x ^ (-(3 : ℝ) / 14) * x ^ (2 * η)) := by gcongr
    _ = 32 * 1 * x ^ (-(3 : ℝ) / 14 + 5 * η) := by
        have hx_eq : x ^ (3 * η) * x ^ (-(3 : ℝ) / 14) * x ^ (2 * η) =
            x ^ (-(3 : ℝ) / 14 + 5 * η) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
        calc x ^ (3 * η) * (32 * x ^ (-(3 : ℝ) / 14) * x ^ (2 * η))
            = 32 * 1 * (x ^ (3 * η) * x ^ (-(3 : ℝ) / 14) * x ^ (2 * η)) := by ring
          _ = 32 * 1 * x ^ (-(3 : ℝ) / 14 + 5 * η) := by rw [hx_eq]
    _ ≤ 32 * (M : ℝ) * x ^ (-η) := by
        gcongr; linarith only [hηsmall]

private lemma lemma4_caseB_rpow_terms {Ct Cl Cb ε x y : ℝ} {M N : ℕ}
    (hCt : 0 < Ct) (hCl : 0 < Cl) (hCb : 0 < Cb)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 100)
    (hx : 16 ≤ x) (hy1 : x ^ ((2 : ℝ) / 5) ≤ y) (hy2 : y ≤ x ^ ((1 : ℝ) / 2))
    (hM : 2 ≤ M) (hN : 1 ≤ N)
    (hMub : (M : ℝ) ≤ y * x ^ (-ε)) (hNub : (N : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε))
    (hM_lb : (1 / 4) * x ^ ((5 : ℝ) / 14 + 19 * (ε / 20)) ≤ (M : ℝ))
    (hA4 : y ^ ((5 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2 - 6 * (ε / 20)) ≤ (M : ℝ) * (N : ℝ) ^ 2) :
    let η : ℝ := ε / 20
    let P : ℝ := (M : ℝ) * (N : ℝ) ^ 2
    let K_ub : ℝ := 32 * (P / y) * x ^ (2 * η)
    x ^ (2 * η) * (2 * Ct * Real.sqrt (x / P) +
      (Cl * x ^ η) * (Cb * ((x / P) ^ ((4 : ℝ) / 7) * K_ub ^ ((9 : ℝ) / 7) +
        K_ub ^ ((3 : ℝ) / 2) + K_ub / (M : ℝ)))) ≤
      (2 * Ct * 4 + Cl * Cb * (32 ^ ((9 : ℝ) / 7) + 32 ^ ((3 : ℝ) / 2) + 32)) *
        (M : ℝ) * x ^ (-η) := by
  intro η P K_ub
  have hxpos : 0 < x := by linarith only [hx]
  have hypos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hy1
  have hterm1 := caseB_term1 hε0 hx hy1 hM hN hM_lb hA4
  have hterm2 := caseB_term2 hε0 hx hypos hM hN hNub hA4
  have hterm3 := caseB_term3 hε0 hε1 hx hypos hy2 hM hN hMub hNub
  have hterm4 := caseB_term4 hε0 hε1 hx hypos hy2 hM hN hNub
  have hx23 : x ^ (2 * η) * x ^ η = x ^ (3 * η) := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hstep : x ^ (2 * η) * (2 * Ct * Real.sqrt (x / P) +
      (Cl * x ^ η) * (Cb * ((x / P) ^ ((4 : ℝ) / 7) * K_ub ^ ((9 : ℝ) / 7) +
        K_ub ^ ((3 : ℝ) / 2) + K_ub / (M : ℝ)))) =
      2 * Ct * (x ^ (2 * η) * Real.sqrt (x / P)) +
      Cl * Cb * (x ^ (3 * η) * ((x / P) ^ ((4 : ℝ) / 7) * K_ub ^ ((9 : ℝ) / 7)) +
        x ^ (3 * η) * K_ub ^ ((3 : ℝ) / 2) + x ^ (3 * η) * (K_ub / (M : ℝ))) := by
    rw [← hx23]; ring
  rw [hstep]
  have h1 : 2 * Ct * (x ^ (2 * η) * Real.sqrt (x / P)) ≤ 2 * Ct * (4 * (M : ℝ) * x ^ (-η)) := by gcongr
  have h2 : Cl * Cb * (x ^ (3 * η) * ((x / P) ^ ((4 : ℝ) / 7) * K_ub ^ ((9 : ℝ) / 7)) +
        x ^ (3 * η) * K_ub ^ ((3 : ℝ) / 2) + x ^ (3 * η) * (K_ub / (M : ℝ))) ≤
      Cl * Cb * (32 ^ ((9 : ℝ) / 7) * (M : ℝ) * x ^ (-η) +
        32 ^ ((3 : ℝ) / 2) * (M : ℝ) * x ^ (-η) + 32 * (M : ℝ) * x ^ (-η)) := by gcongr
  linarith only [h1, h2]

lemma lemma4_caseB_bound {Ct C5 Cl Cb ε x y ξ : ℝ} {M N H' : ℕ}
    (hCt : 0 < Ct) (hC5 : 0 < C5) (hCl : 0 < Cl) (hCb : 0 < Cb)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 100)
    (hLt : ∀ (M T t : ℝ), 2 ≤ M → M ^ ((5 : ℝ) / 4) ≤ T → T < t → t ≤ 2 * T →
      ‖phiSumBR (phiOrderBR (1 / 4)) M t‖ ≤ Ct * (Real.sqrt (T / M) + 1 / M))
    (hL5 : ∀ H N : ℕ, 1 ≤ H → 1 ≤ N → H ≤ N →
      ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
        ∫ α in (0 : ℝ)..1, ‖dirichletSum H (α * (n₂ : ℝ)) * dirichletSum H (-α * (n₁ : ℝ))‖ ≤
      C5 * ((N : ℝ) ^ (2 + ε / 20) * ((H : ℝ) + 1) ^ (ε / 20)))
    (hlog : ∀ K : ℕ, 1 ≤ K → ((Nat.log 2 K : ℝ) + 1) ^ 2 ≤ Cl * ((K : ℝ) + 1) ^ (ε / 20))
    (hblk : ∀ (M q K K₁ : ℕ) (ξ α : ℝ),
      2 ≤ M → 1 ≤ q → 1 ≤ K → K < K₁ → K₁ ≤ 2 * K →
      0 < ξ → (M : ℝ) ^ ((5 : ℝ) / 4) ≤ (K : ℝ) * ξ / (q : ℝ) →
      ‖∑ k ∈ Finset.Ioc K K₁,
        eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ))‖ ≤
      Cb * ((ξ / ((q : ℝ) * (M : ℝ))) ^ ((4 : ℝ) / 7) * (K : ℝ) ^ ((9 : ℝ) / 7) +
           (K : ℝ) ^ ((3 : ℝ) / 2) + (K : ℝ) / (M : ℝ)))
    (hx : 16 ≤ x) (hxη : (1000 : ℝ) ≤ x ^ (ε / 20))
    (hy1 : x ^ ((2 : ℝ) / 5) ≤ y) (hy2 : y ≤ x ^ ((1 : ℝ) / 2))
    (hξ0 : 0 < ξ) (hξx : ξ ≤ x)
    (hM : 2 ≤ M) (hN : 1 ≤ N) (hH' : 1 ≤ H') (hH'_le_N : H' ≤ N)
    (hMub : (M : ℝ) ≤ y * x ^ (-ε)) (hNub : (N : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε))
    (hM_lb : (1 / 4) * x ^ ((5 : ℝ) / 14 + 19 * (ε / 20)) ≤ (M : ℝ))
    (hH'_le : (H' : ℝ) ≤ 8 * ((M : ℝ) * (N : ℝ)) / y * x ^ (2 * (ε / 20)))
    (hH'1_x : (H' : ℝ) + 1 ≤ x)
    (hTmin : (M : ℝ) ^ ((5 : ℝ) / 4) ≤ (2 / 3) * (ξ / (4 * (N : ℝ) ^ 2)))
    (hA4 : y ^ ((5 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2 - 6 * (ε / 20)) ≤ (M : ℝ) * (N : ℝ) ^ 2)
    (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) :
    let Hset := (Finset.Icc (-(H' : ℤ)) (H' : ℤ)).filter (· ≠ 0)
    2 * ‖∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
      ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
        if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
          ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
            phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
        else 0‖ ≤
      (2 * C5 * (2 * Ct * 4 + Cl * Cb * (32 ^ ((9 : ℝ) / 7) + 32 ^ ((3 : ℝ) / 2) + 32))) *
        (M : ℝ) * x ^ (-(ε / 20)) := by
  intro Hset
  let η : ℝ := ε / 20
  have hηpos : 0 < η := by dsimp [η]; linarith only [hε0]
  have hηsmall : η < 1 / 2000 := by dsimp [η]; linarith only [hε1]
  have hxpos : 0 < x := by linarith only [hx]
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx]
  have hypos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hy1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let P : ℝ := (M : ℝ) * (N : ℝ) ^ 2
  let K_ub : ℝ := 32 * (P / y) * x ^ (2 * η)
  have hN_17 : (N : ℝ) ≤ x ^ ((1 : ℝ) / 7) := by
    calc (N : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε) := hNub
      _ ≤ x ^ ((1 : ℝ) / 2) * x ^ (-(5 : ℝ) / 14 - ε) := by gcongr
      _ = x ^ ((1 : ℝ) / 7 - ε) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ x ^ ((1 : ℝ) / 7) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε0])
  have hKmax_le : 4 * (H' : ℝ) * (N : ℝ) ≤ K_ub := by
    calc 4 * (H' : ℝ) * (N : ℝ) ≤ 4 * (8 * ((M : ℝ) * (N : ℝ)) / y * x ^ (2 * η)) * (N : ℝ) := by gcongr
      _ = K_ub := by dsimp [K_ub, P]; ring
  have hKmax_x : 4 * (H' : ℝ) * (N : ℝ) + 1 ≤ x := by
    have hP_y : P / y ≤ x ^ ((2 : ℝ) / 7) := by
      dsimp [P]; rw [div_le_iff₀ hypos]
      calc (M : ℝ) * (N : ℝ) ^ 2 ≤ (y * x ^ (-ε)) * (x ^ ((1 : ℝ) / 7)) ^ 2 := by gcongr
        _ ≤ (y * 1) * x ^ ((2 : ℝ) / 7) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
            have h1 : x ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hε0])
            have h2 : (1 : ℝ) / 7 * ((2 : ℕ) : ℝ) = 2 / 7 := by push_cast; ring
            rw [h2]; gcongr
        _ = x ^ ((2 : ℝ) / 7) * y := by ring
    have h57 : (33 : ℝ) ≤ x ^ ((5 : ℝ) / 7 - 2 * η) := by
      have : x ^ η ≤ x ^ ((5 : ℝ) / 7 - 2 * η) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hηsmall])
      linarith only [hxη, this]
    have h32 : 32 * (P / y) * x ^ (2 * η) ≤ 32 * x ^ ((2 : ℝ) / 7 + 2 * η) := by
      calc 32 * (P / y) * x ^ (2 * η) ≤ 32 * x ^ ((2 : ℝ) / 7) * x ^ (2 * η) := by gcongr
        _ = 32 * x ^ ((2 : ℝ) / 7 + 2 * η) := by rw [mul_assoc, ← Real.rpow_add hxpos]
    have hge1 : (1 : ℝ) ≤ x ^ ((2 : ℝ) / 7 + 2 * η) := Real.one_le_rpow hx1 (by positivity)
    calc 4 * (H' : ℝ) * (N : ℝ) + 1 ≤ 32 * (P / y) * x ^ (2 * η) + 1 := by
          dsimp [K_ub] at hKmax_le; linarith only [hKmax_le]
      _ ≤ 33 * x ^ ((2 : ℝ) / 7 + 2 * η) := by linarith only [h32, hge1]
      _ ≤ x ^ ((5 : ℝ) / 7 - 2 * η) * x ^ ((2 : ℝ) / 7 + 2 * η) := by gcongr
      _ = x := by rw [← Real.rpow_add hxpos]; norm_num
  let B_U : ℝ := 2 * Ct * Real.sqrt (x / P) +
    (Cl * x ^ η) * (Cb * ((x / P) ^ ((4 : ℝ) / 7) * K_ub ^ ((9 : ℝ) / 7) +
      K_ub ^ ((3 : ℝ) / 2) + K_ub / (M : ℝ)))
  have hU_unif : ∀ (α : ℝ), ∀ n₁ ∈ Finset.Ioc N (2 * N), ∀ n₂ ∈ Finset.Ioc N (2 * N),
      ‖∑ k ∈ Finset.Icc 1 (4 * H' * N),
        eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 4)) (M : ℝ)
          ((k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)))‖ ≤ B_U := fun α _ hn₁ _ hn₂ =>
    lemma4_caseB_U_unif hCt hCl hCb hηpos hLt hlog hblk hx hξ0 hξx hM hN hH'
      hKmax_le hKmax_x hTmin α hn₁ hn₂
  have hcirc := T_pos_circle_method_le hN hH' b hb ξ (by dsimp [B_U, K_ub, P]; positivity) hU_unif
  have hL5_simp : (∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
      ∫ α in (0 : ℝ)..1,
        ‖dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ))‖) / (N : ℝ) ^ 2 ≤
      C5 * x ^ (2 * η) := by
    rw [div_le_iff₀ (by positivity)]
    have hN_le_x : (N : ℝ) ≤ x := hN_17.trans (by
      conv_rhs => rw [← Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
    have hNpow : (N : ℝ) ^ (2 + η) = (N : ℝ) ^ 2 * (N : ℝ) ^ η := by
      rw [Real.rpow_add hNpos, Real.rpow_two]
    calc _ ≤ C5 * ((N : ℝ) ^ (2 + η) * ((H' : ℝ) + 1) ^ η) := hL5 H' N hH' hN hH'_le_N
      _ = C5 * ((N : ℝ) ^ η * ((H' : ℝ) + 1) ^ η) * (N : ℝ) ^ 2 := by rw [hNpow]; ring
      _ ≤ C5 * (x ^ η * x ^ η) * (N : ℝ) ^ 2 := by gcongr
      _ = C5 * x ^ (2 * η) * (N : ℝ) ^ 2 := by rw [← Real.rpow_add hxpos]; congr 2; ring
  have hBU_comb := lemma4_caseB_rpow_terms hCt hCl hCb hε0 hε1 hx hy1 hy2 hM hN hMub hNub hM_lb hA4
  calc 2 * ‖_‖ ≤ 2 * ((B_U / (N : ℝ) ^ 2) *
        ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
          ∫ α in (0 : ℝ)..1,
            ‖dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ))‖) := by gcongr
    _ = 2 * B_U * ((∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
          ∫ α in (0 : ℝ)..1,
            ‖dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ))‖) / (N : ℝ) ^ 2) := by ring
    _ ≤ 2 * B_U * (C5 * x ^ (2 * η)) := by gcongr
    _ = 2 * C5 * (x ^ (2 * η) * B_U) := by ring
    _ ≤ 2 * C5 * ((2 * Ct * 4 + Cl * Cb * (32 ^ ((9 : ℝ) / 7) + 32 ^ ((3 : ℝ) / 2) + 32)) *
          (M : ℝ) * x ^ (-η)) := by gcongr
    _ = (2 * C5 * (2 * Ct * 4 + Cl * Cb * (32 ^ ((9 : ℝ) / 7) + 32 ^ ((3 : ℝ) / 2) + 32))) *
          (M : ℝ) * x ^ (-η) := by ring

end

end IwaniecLaborde
