import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearPoisson
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearDyadic
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearCases
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RealBoxDecomposition

open Finset BigOperators MeasureTheory
open scoped FourierTransform

namespace IwaniecLaborde

noncomputable section

/-! ### 1. Edge cases and uniform exponential sum bound for Lemma 4 -/

private lemma lemma4_small_x_bound {r M N : ℕ} {ε δ X0 x y : ℝ}
    (hr1 : 1 ≤ r) (hε0 : 0 < ε) (hδ0 : 0 < δ)
    (hx : 16 ≤ x) (hx_small : x < X0)
    (hy1 : x ^ ((2 : ℝ) / 5) ≤ y) (hy2 : y ≤ x ^ ((1 : ℝ) / 2))
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hMub : (M : ℝ) ≤ y * x ^ (-ε)) (hNub : (N : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε))
    (a b : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1) (hb : ∀ n, |b n| ≤ 1) :
    ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
      a m * b n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)‖ ≤
      (2 * X0 ^ (2 + δ)) * y * x ^ (-δ) := by
  have hxpos : 0 < x := by linarith only [hx]
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx]
  have hypos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hy1
  have hy_ge1 : 1 ≤ y := (Real.one_le_rpow hx1 (by norm_num)).trans hy1
  have hy_half : y ≤ x / 2 := by
    have hsq : x ^ ((1 : ℝ) / 2) ≤ x / 2 := by
      rw [← Real.sqrt_eq_rpow]
      have h16 : (4 : ℝ) ≤ Real.sqrt x := by
        rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hx
      have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
      nlinarith only [h16, hsqx]
    exact hy2.trans hsq
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hrem_triv : ∀ d : ℕ, 1 ≤ d → |remA (fWeight r x y) ⌊x⌋₊ d (y / 2)| ≤ 2 * x := by
    intro d hd
    have hfp := fWeight_props hr1 (x := x) hypos
    have hms : |multSum (fWeight r x y) ⌊x⌋₊ d| ≤ x := by
      unfold multSum
      have hnn : 0 ≤ ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => d ∣ m), fWeight r x y (m : ℝ) :=
        Finset.sum_nonneg fun m _ => hfp.1 _
      rw [abs_of_nonneg hnn]
      calc _ ≤ ∑ _m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => d ∣ m), (1 : ℝ) :=
            Finset.sum_le_sum fun m _ => hfp.2.1 _
        _ ≤ ∑ _m ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => zero_le_one)
        _ = (⌊x⌋₊ : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        _ ≤ x := Nat.floor_le hxpos.le
    have hmass : |y / 2 / (d : ℝ)| ≤ x := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : y / 2 / (d : ℝ) ≤ y / 2 := div_le_self (by positivity) (by exact_mod_cast hd)
      linarith only [h1, hy_half, hx]
    unfold remA
    linarith only [abs_sub (multSum (fWeight r x y) ⌊x⌋₊ d) (y / 2 / (d : ℝ)), hms, hmass]
  have hMN_le_x : (M : ℝ) * (N : ℝ) ≤ x := by
    have hMle : (M : ℝ) ≤ y := hMub.trans (by
      calc y * x ^ (-ε) ≤ y * 1 := by
            gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hε0])
        _ = y := mul_one y)
    have hNle : (N : ℝ) ≤ y := hNub.trans (by
      calc y * x ^ (-(5 : ℝ) / 14 - ε) ≤ y * 1 := by
            gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hε0])
        _ = y := mul_one y)
    have hy2x : y ^ 2 ≤ x := by
      calc y ^ 2 ≤ (x ^ ((1 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ hypos.le hy2 2
        _ = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
    nlinarith only [hMle, hNle, hy2x, hMpos, hNpos, hypos]
  rw [Real.norm_eq_abs]
  calc |∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        a m * b n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)|
      ≤ ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        |a m * b n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _m ∈ Finset.Ioc M (2 * M), ∑ _n ∈ Finset.Ioc N (2 * N), (2 * x) := by
        refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
        rw [abs_mul, abs_mul]
        have hmn1 : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero
          (by have := (Finset.mem_Ioc.mp hm).1; omega) (by have := (Finset.mem_Ioc.mp hn).1; omega))
        have hab : |a m| * |b n| ≤ 1 := by
          have := mul_le_mul (ha m) (hb n) (abs_nonneg _) zero_le_one; linarith only [this]
        calc |a m| * |b n| * |remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)|
            ≤ 1 * (2 * x) := mul_le_mul hab (hrem_triv (m * n) hmn1) (abs_nonneg _) zero_le_one
          _ = 2 * x := one_mul _
    _ = (M : ℝ) * (N : ℝ) * (2 * x) := by
        simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        have h1 : 2 * M - M = M := by omega
        have h2 : 2 * N - N = N := by omega
        rw [h1, h2]; ring
    _ ≤ 2 * x ^ 2 := by nlinarith only [hMN_le_x, hxpos]
    _ ≤ (2 * X0 ^ (2 + δ)) * y * x ^ (-δ) := by
        have hX0pos : 0 < X0 := by linarith only [hx, hx_small]
        have hxpow : x ^ (2 + δ) ≤ X0 ^ (2 + δ) :=
          Real.rpow_le_rpow hxpos.le hx_small.le (by positivity)
        have hrew : x ^ 2 = x ^ (2 + δ) * x ^ (-δ) := by
          rw [← Real.rpow_add hxpos, add_neg_cancel_right, Real.rpow_two]
        calc 2 * x ^ 2 = 2 * x ^ (2 + δ) * 1 * x ^ (-δ) := by rw [hrew]; ring
          _ ≤ 2 * X0 ^ (2 + δ) * y * x ^ (-δ) := by gcongr
          _ = (2 * X0 ^ (2 + δ)) * y * x ^ (-δ) := by ring

private lemma lemma4_small_D_bound {r M N : ℕ} {ε x y : ℝ}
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

private lemma lemma4_S_unif_bound {Ct Cd C5 Cl Cb ε x y ξ : ℝ} {M N H' : ℕ}
    (hCt : 0 < Ct) (hCd : 0 < Cd) (hC5 : 0 < C5) (hCl : 0 < Cl) (hCb : 0 < Cb)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 100)
    (hLt : ∀ (M T t : ℝ), 2 ≤ M → M ^ ((5 : ℝ) / 4) ≤ T → T < t → t ≤ 2 * T →
      ‖phiSumBR (phiOrderBR (1 / 4)) M t‖ ≤ Ct * (Real.sqrt (T / M) + 1 / M))
    (hdiag : ∀ (M N H' r_φ : ℕ) (b : ℕ → ℝ),
      1 ≤ M → 1 ≤ N → 1 ≤ H' → 1 ≤ r_φ → (∀ n, |b n| ≤ 1) →
      let Hset := (Finset.Icc (-(H' : ℤ)) (H' : ℤ)).filter (· ≠ 0)
      ‖∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
        ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
          if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then
            ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) * phiSumBR r_φ (M : ℝ) 0
          else 0‖ ≤
        Cd * ((M : ℝ) / (N : ℝ)) * (H' : ℝ) * (2 * (H' : ℝ) * (N : ℝ)) ^ (ε / 20))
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
    (hξ_lb : x / 2 ≤ ξ) (hξ_ub : ξ ≤ x)
    (hM : 2 ≤ M) (hN : 1 ≤ N) (hH' : 1 ≤ H') (hH'_le_N : H' ≤ N)
    (hMub : (M : ℝ) ≤ y * x ^ (-ε)) (hNub : (N : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε))
    (hM_lb : (1 / 4) * x ^ ((5 : ℝ) / 14 + 19 * (ε / 20)) ≤ (M : ℝ))
    (hH'_le : (H' : ℝ) ≤ 8 * ((M : ℝ) * (N : ℝ)) / y * x ^ (2 * (ε / 20)))
    (hH'1_x : (H' : ℝ) + 1 ≤ x)
    (a b : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1) (hb : ∀ n, |b n| ≤ 1) :
    let Hset := (Finset.Icc (-(H' : ℤ)) (H' : ℤ)).filter (· ≠ 0)
    let C_triv : ℝ := 2 * (8 * Ct * 64 * Real.sqrt 32)
    let C_circ : ℝ := 2 * C5 * (2 * Ct * 4 + Cl * Cb * (32 ^ ((9 : ℝ) / 7) + 32 ^ ((3 : ℝ) / 2) + 32))
    ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), ∑ h ∈ Hset,
      ((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) * eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ)))‖ ≤
      Real.sqrt (8 * Cd + max C_triv C_circ) * x ^ (-(ε / 40)) := by
  intro Hset C_triv C_circ
  let η : ℝ := ε / 20
  have hηpos : 0 < η := by dsimp [η]; linarith only [hε0]
  have hηsmall : η < 1 / 2000 := by dsimp [η]; linarith only [hε1]
  have hxpos : 0 < x := by linarith only [hx]
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx]
  have hypos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hy1
  have hξ_pos : 0 < ξ := by linarith only [hξ_lb, hxpos]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hM_half : (M : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
    calc (M : ℝ) ≤ y * x ^ (-ε) := hMub
      _ ≤ y * 1 := by gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hε0])
      _ = y := mul_one y
      _ ≤ x ^ ((1 : ℝ) / 2) := hy2
  have hN_17 : (N : ℝ) ≤ x ^ ((1 : ℝ) / 7 - ε) := by
    calc (N : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε) := hNub
      _ ≤ x ^ ((1 : ℝ) / 2) * x ^ (-(5 : ℝ) / 14 - ε) := by gcongr
      _ = x ^ ((1 : ℝ) / 7 - ε) := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hN_17' : (N : ℝ) ≤ x ^ ((1 : ℝ) / 7) :=
    hN_17.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε0]))
  have hTmin : (M : ℝ) ^ ((5 : ℝ) / 4) ≤ (2 / 3) * (ξ / (4 * (N : ℝ) ^ 2)) := by
    have hM54 : (M : ℝ) ^ ((5 : ℝ) / 4) ≤ x ^ ((5 : ℝ) / 8) := by
      calc (M : ℝ) ^ ((5 : ℝ) / 4) ≤ (x ^ ((1 : ℝ) / 2)) ^ ((5 : ℝ) / 4) :=
            Real.rpow_le_rpow hMpos.le hM_half (by norm_num)
        _ = x ^ ((5 : ℝ) / 8) := by rw [← Real.rpow_mul hxpos.le]; norm_num
    have hN2 : (N : ℝ) ^ 2 ≤ x ^ ((2 : ℝ) / 7) := by
      calc (N : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 7)) ^ 2 := pow_le_pow_left₀ hNpos.le hN_17' 2
        _ = x ^ ((2 : ℝ) / 7) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
    have h556 : (24 : ℝ) ≤ x ^ ((5 : ℝ) / 56) := by
      have : x ^ η ≤ x ^ ((5 : ℝ) / 56) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hηsmall])
      linarith only [hxη, this]
    have hfrac : x ^ ((5 : ℝ) / 8) ≤ x / (12 * x ^ ((2 : ℝ) / 7)) := by
      rw [le_div_iff₀ (by positivity)]
      calc x ^ ((5 : ℝ) / 8) * (12 * x ^ ((2 : ℝ) / 7))
          = 12 * (x ^ ((5 : ℝ) / 8) * x ^ ((2 : ℝ) / 7)) := by ring
        _ = 12 * x ^ ((51 : ℝ) / 56) := by rw [← Real.rpow_add hxpos]; norm_num
        _ ≤ x ^ ((5 : ℝ) / 56) * x ^ ((51 : ℝ) / 56) := by gcongr; linarith only [h556]
        _ = x := by rw [← Real.rpow_add hxpos]; norm_num
    calc (M : ℝ) ^ ((5 : ℝ) / 4) ≤ x / (12 * x ^ ((2 : ℝ) / 7)) := hM54.trans hfrac
      _ ≤ x / (12 * (N : ℝ) ^ 2) := by gcongr
      _ = (2 / 3) * ((x / 2) / (4 * (N : ℝ) ^ 2)) := by ring
      _ ≤ (2 / 3) * (ξ / (4 * (N : ℝ) ^ 2)) := by gcongr
  have hcs := cauchy_schwarz_smooth_S (H' := H') (by omega : 1 ≤ M) hN
    (by unfold phiOrderBR; omega : 1 ≤ phiOrderBR (1 / 4)) a b ha ξ
  have hdiag_est : ‖∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
      ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
        if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then
          ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) * phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) 0
        else 0‖ ≤ 8 * Cd * (M : ℝ) * x ^ (-η) := by
    have hd1 := hdiag M N H' (phiOrderBR (1 / 4)) b (by omega) hN hH' (by unfold phiOrderBR; omega) hb
    have h2HN : 2 * (H' : ℝ) * (N : ℝ) ≤ x := by
      have hP_y : (M : ℝ) * (N : ℝ) ^ 2 / y ≤ x ^ ((2 : ℝ) / 7 - 2 * ε) := by
        rw [div_le_iff₀ hypos]
        calc (M : ℝ) * (N : ℝ) ^ 2 ≤ (y * x ^ (-ε)) * (x ^ ((1 : ℝ) / 7 - ε)) ^ 2 := by gcongr
          _ = y * x ^ (-ε) * x ^ ((2 : ℝ) / 7 - 2 * ε) := by
              rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 7 - ε)) 2, ← Real.rpow_mul hxpos.le]
              congr 2; push_cast; ring
          _ ≤ y * 1 * x ^ ((2 : ℝ) / 7 - 2 * ε) := by
              gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hε0])
          _ = x ^ ((2 : ℝ) / 7 - 2 * ε) * y := by ring
      have h57 : (16 : ℝ) ≤ x ^ ((5 : ℝ) / 7) := by
        have : x ^ η ≤ x ^ ((5 : ℝ) / 7) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hηsmall])
        linarith only [hxη, this]
      calc 2 * (H' : ℝ) * (N : ℝ) ≤ 2 * (8 * ((M : ℝ) * (N : ℝ)) / y * x ^ (2 * η)) * (N : ℝ) := by gcongr
        _ = 16 * ((M : ℝ) * (N : ℝ) ^ 2 / y) * x ^ (2 * η) := by ring
        _ ≤ 16 * x ^ ((2 : ℝ) / 7 - 2 * ε) * x ^ (2 * η) := by gcongr
        _ = 16 * x ^ ((2 : ℝ) / 7 - 2 * ε + 2 * η) := by rw [mul_assoc, ← Real.rpow_add hxpos]
        _ ≤ x ^ ((5 : ℝ) / 7) * x ^ ((2 : ℝ) / 7) := by
            gcongr; dsimp [η]; linarith only [hε0]
        _ = x := by rw [← Real.rpow_add hxpos]; norm_num
    calc _ ≤ Cd * ((M : ℝ) / (N : ℝ)) * (H' : ℝ) * (2 * (H' : ℝ) * (N : ℝ)) ^ η := hd1
      _ ≤ Cd * ((M : ℝ) / (N : ℝ)) * (8 * ((M : ℝ) * (N : ℝ)) / y * x ^ (2 * η)) * x ^ η := by gcongr
      _ = 8 * Cd * (M : ℝ) * ((M : ℝ) / y) * (x ^ (2 * η) * x ^ η) := by field_simp [hNpos.ne']
      _ ≤ 8 * Cd * (M : ℝ) * x ^ (-ε) * (x ^ (2 * η) * x ^ η) := by
          gcongr; rwa [div_le_iff₀ hypos, mul_comm]
      _ = 8 * Cd * (M : ℝ) * x ^ (-ε + 3 * η) := by
          rw [mul_assoc (8 * Cd * (M : ℝ)), ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          congr 2; ring
      _ ≤ 8 * Cd * (M : ℝ) * x ^ (-η) := by gcongr; dsimp [η]; linarith only [hε0]
  have hpos_est : 2 * ‖∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
      ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
        if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
          ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
            phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
        else 0‖ ≤ max C_triv C_circ * (M : ℝ) * x ^ (-η) := by
    by_cases hA4 : (M : ℝ) * (N : ℝ) ^ 2 ≤ y ^ ((5 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2 - 6 * η)
    · have hA := lemma4_caseA_bound hCt hLt hx hypos hξ_pos hξ_ub hM hN hH' hH'_le hTmin hA4 b hb
      exact hA.trans (by gcongr; exact le_max_left _ _)
    · push Not at hA4
      have hB := lemma4_caseB_bound hCt hC5 hCl hCb hε0 hε1 hLt hL5 hlog hblk hx hxη hy1 hy2
        hξ_pos hξ_ub hM hN hH' hH'_le_N hMub hNub hM_lb hH'_le hH'1_x hTmin hA4.le b hb
      exact hB.trans (by gcongr; exact le_max_right _ _)
  let Ssum : ℂ := ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), ∑ h ∈ Hset,
    ((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) * eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ)))
  have hS_sq : ‖Ssum‖ ^ 2 ≤ (8 * Cd + max C_triv C_circ) * x ^ (-η) := by
    have h1 : (M : ℝ) * ‖Ssum‖ ^ 2 ≤ (M : ℝ) * ((8 * Cd + max C_triv C_circ) * x ^ (-η)) := by
      dsimp [Ssum]
      linarith only [hcs, hdiag_est, hpos_est]
    exact le_of_mul_le_mul_left h1 hMpos
  have hCS_sq : (Real.sqrt (8 * Cd + max C_triv C_circ) * x ^ (-(ε / 40))) ^ 2 =
      (8 * Cd + max C_triv C_circ) * x ^ (-η) := by
    have hnn : 0 ≤ 8 * Cd + max C_triv C_circ := by dsimp [C_triv]; positivity
    rw [mul_pow, Real.sq_sqrt hnn, ← Real.rpow_natCast (x ^ (-(ε / 40))) 2, ← Real.rpow_mul hxpos.le]
    congr 2; dsimp [η]; ring
  have hRnn : 0 ≤ Real.sqrt (8 * Cd + max C_triv C_circ) * x ^ (-(ε / 40)) := by positivity
  change ‖Ssum‖ ≤ _
  nlinarith only [hS_sq, hCS_sq, norm_nonneg Ssum, hRnn]

/-! ### 2. Lemma 4 (Iwaniec-Laborde 1981, pp. 44-48) -/

/-- Iwaniec-Laborde Lemma 4: dyadic bilinear remainder bound for `fWeight r x y`. -/
theorem lemma4_dyadic
    (hL3t : Lemma3TrivProp) (hL3p : Lemma3PoissonProp) (hV4 : Vdc4SqrtProp)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 100) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (x y : ℝ) (M N : ℕ) (a b : ℕ → ℝ),
        16 ≤ x → x ^ ((2 : ℝ) / 5) ≤ y → y ≤ x ^ ((1 : ℝ) / 2) →
        1 ≤ M → 1 ≤ N →
        (M : ℝ) ≤ y * x ^ (-ε) → (N : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε) →
        (∀ m, |a m| ≤ 1) → (∀ n, |b n| ≤ 1) →
        ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
          a m * b n * remA (fWeight (⌈4 / ε⌉₊ + 4) x y) ⌊x⌋₊ (m * n) (y / 2)‖ ≤
        C * y * x ^ (-δ) := by
  let r : ℕ := ⌈4 / ε⌉₊ + 4
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  let η : ℝ := ε / 20
  have hηpos : 0 < η := by dsimp [η]; linarith only [hε0]
  have hηsmall : η < 1 / 2000 := by dsimp [η]; linarith only [hε1]
  let δ : ℝ := ε / 40
  have hδpos : 0 < δ := by dsimp [δ]; linarith only [hε0]
  let C_pois : ℝ := 4 * (2 * (r : ℝ) / Real.pi) ^ r
  obtain ⟨Ct, hCtpos, hLt⟩ := hL3t (1 / 4) (by norm_num)
  have hLt' : ∀ (M T t : ℝ), 2 ≤ M → M ^ ((5 : ℝ) / 4) ≤ T → T < t → t ≤ 2 * T →
      ‖phiSumBR (phiOrderBR (1 / 4)) M t‖ ≤ Ct * (Real.sqrt (T / M) + 1 / M) := by
    intro M T t hM hT h1 h2
    have : (1 : ℝ) + 1 / 4 = 5 / 4 := by norm_num
    rw [← this] at hT; exact hLt M T t hM hT h1 h2
  obtain ⟨Cd, hCdpos, hdiag⟩ := diag_term_bound η hηpos
  obtain ⟨C5, hC5pos, hL5⟩ := lemma5_circle_integral η hηpos
  obtain ⟨Cl, hClpos, hlog⟩ := natLog_sq_le_rpow η hηpos
  obtain ⟨Cb, hCbpos, hblk⟩ := dyadic_U_block_bound hL3p hV4
  let X0 : ℝ := max 16 ((1000 : ℝ) ^ (1 / η))
  have hX0pos : 0 < X0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let C_small : ℝ := 2 * X0 ^ (2 + δ)
  let C_triv : ℝ := 2 * (8 * Ct * 64 * Real.sqrt 32)
  let C_circ : ℝ := 2 * C5 * (2 * Ct * 4 + Cl * Cb * (32 ^ ((9 : ℝ) / 7) + 32 ^ ((3 : ℝ) / 2) + 32))
  let C_S : ℝ := Real.sqrt (8 * Cd + max C_triv C_circ)
  let C : ℝ := max (max C_small (8 * C_pois)) (8 * C_pois + C_S)
  refine ⟨δ, hδpos, C, by positivity, fun x y M N a b hx hy1 hy2 hM hN hMub hNub ha hb => ?_⟩
  have hxpos : 0 < x := by linarith only [hx]
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx]
  have hypos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hy1
  have hy_ge1 : 1 ≤ y := (Real.one_le_rpow hx1 (by norm_num)).trans hy1
  have hy_half : y ≤ x / 2 := by
    have hsq : x ^ ((1 : ℝ) / 2) ≤ x / 2 := by
      rw [← Real.sqrt_eq_rpow]
      have h16 : (4 : ℝ) ≤ Real.sqrt x := by
        rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hx
      have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
      nlinarith only [h16, hsqx]
    exact hy2.trans hsq
  by_cases hx_small : x < X0
  · exact (lemma4_small_x_bound hr1 hε0 hδpos hx hx_small hy1 hy2 hM hN hMub hNub a b ha hb).trans
      (by gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  push Not at hx_small
  have hxη_ge : (1000 : ℝ) ≤ x ^ η := by
    have h1 : (1000 : ℝ) ^ (1 / η) ≤ x := (le_max_right _ _).trans hx_small
    have h2 := Real.rpow_le_rpow (by positivity) h1 hηpos.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hηpos.ne', Real.rpow_one] at h2
  let D : ℝ := (M : ℝ) * (N : ℝ)
  by_cases hD_small : 4 * D ≤ y * x ^ (-η)
  · refine (lemma4_small_D_bound hε0 hε1 rfl hx hy_ge1 hy_half hM hN hD_small a b ha hb).trans ?_
    gcongr
    have h1 : C_pois ≤ 8 * C_pois := by
      have hCp : 0 ≤ C_pois := by dsimp [C_pois]; positivity
      linarith only [hCp]
    exact h1.trans ((le_max_right _ _).trans (le_max_left _ _))
  push Not at hD_small
  let H : ℕ := ⌈4 * D / y * x ^ (2 * η)⌉₊
  have h4D_lb : (1000 : ℝ) ≤ 4 * D / y * x ^ (2 * η) := by
    have h1 : x ^ (-η) < 4 * D / y := (lt_div_iff₀ hypos).mpr (by linarith only [hD_small])
    have h2 : x ^ η = x ^ (-η) * x ^ (2 * η) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    have h3 : x ^ η < 4 * D / y * x ^ (2 * η) := by rw [h2]; gcongr
    linarith only [hxη_ge, h3]
  have hH_ge : 1000 ≤ H := by exact_mod_cast (h4D_lb.trans (Nat.le_ceil _))
  have hH2 : 2 ≤ H := by omega
  let H' : ℕ := H - 1
  have hH'1 : 1 ≤ H' := by dsimp [H']; omega
  have hH_lb : 4 * D / y * x ^ (2 * η) ≤ (H : ℝ) := Nat.le_ceil _
  have hH_le : (H : ℝ) ≤ 8 * D / y * x ^ (2 * η) := by
    have h1 : (H : ℝ) < 4 * D / y * x ^ (2 * η) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 8 * D / y * x ^ (2 * η) = 2 * (4 * D / y * x ^ (2 * η)) := by ring
    linarith only [h1, h4D_lb, h2]
  have hH'_le : (H' : ℝ) ≤ 8 * D / y * x ^ (2 * η) :=
    le_trans (by exact_mod_cast Nat.sub_le H 1) hH_le
  have hH'_le_N : H' ≤ N := by
    have h18 : (8 : ℝ) ≤ x ^ (18 * η) := by
      have : x ^ η ≤ x ^ (18 * η) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hηpos])
      linarith only [hxη_ge, this]
    have h4D_ub : 4 * D / y * x ^ (2 * η) ≤ (N : ℝ) / 2 := by
      have h1 : D / y ≤ (N : ℝ) * x ^ (-ε) := by
        dsimp [D]; rw [div_le_iff₀ hypos]
        calc (M : ℝ) * (N : ℝ) ≤ (y * x ^ (-ε)) * (N : ℝ) := by gcongr
          _ = (N : ℝ) * x ^ (-ε) * y := by ring
      have h2 : x ^ (-ε) * x ^ (2 * η) = (x ^ (18 * η))⁻¹ := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_neg hxpos.le]; congr 1; dsimp [η]; ring
      calc 4 * D / y * x ^ (2 * η) = 4 * (D / y) * x ^ (2 * η) := by ring
        _ ≤ 4 * ((N : ℝ) * x ^ (-ε)) * x ^ (2 * η) := by gcongr
        _ = 4 * (N : ℝ) * (x ^ (-ε) * x ^ (2 * η)) := by ring
        _ = 4 * (N : ℝ) * (x ^ (18 * η))⁻¹ := by rw [h2]
        _ ≤ 4 * (N : ℝ) * (8 : ℝ)⁻¹ := by gcongr
        _ = (N : ℝ) / 2 := by ring
    have hH_lt : (H : ℝ) < (N : ℝ) / 2 + 1 :=
      lt_of_lt_of_le (Nat.ceil_lt_add_one (by positivity)) (by linarith only [h4D_ub])
    have hH_le_N : H ≤ N := by exact_mod_cast (show (H : ℝ) ≤ (N : ℝ) by linarith only [hH_lt, h4D_lb, h4D_ub])
    dsimp [H']; omega
  have hM_lb : (1 / 4) * x ^ ((5 : ℝ) / 14 + 19 * η) ≤ (M : ℝ) := by
    have h1 : y * x ^ (-η) < 4 * (M : ℝ) * (y * x ^ (-(5 : ℝ) / 14 - ε)) :=
      lt_of_lt_of_le hD_small (by dsimp [D]; rw [mul_assoc]; gcongr)
    have h2 : x ^ (-η) < 4 * (M : ℝ) * x ^ (-(5 : ℝ) / 14 - ε) := by
      have : y * x ^ (-η) < y * (4 * (M : ℝ) * x ^ (-(5 : ℝ) / 14 - ε)) := by linarith only [h1]
      exact lt_of_mul_lt_mul_left this hypos.le
    have h3 : x ^ ((5 : ℝ) / 14 + 19 * η) = x ^ (-η) / x ^ (-(5 : ℝ) / 14 - ε) := by
      rw [← Real.rpow_sub hxpos]; congr 1; dsimp [η]; ring
    have h4 : x ^ ((5 : ℝ) / 14 + 19 * η) < 4 * (M : ℝ) := by
      rw [h3, div_lt_iff₀ (Real.rpow_pos_of_pos hxpos _)]; exact h2
    linarith only [h4]
  have hM2 : 2 ≤ M := by
    have h514 : (1000 : ℝ) ≤ x ^ ((5 : ℝ) / 14 + 19 * η) := by
      have : x ^ η ≤ x ^ ((5 : ℝ) / 14 + 19 * η) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hηpos])
      linarith only [hxη_ge, this]
    exact_mod_cast (show (2 : ℝ) ≤ (M : ℝ) by linarith only [hM_lb, h514])
  have hDy_ub : D / y ≤ x ^ ((1 : ℝ) / 7) := by
    have hN_17 : (N : ℝ) ≤ x ^ ((1 : ℝ) / 7) := by
      calc (N : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε) := hNub
        _ ≤ x ^ ((1 : ℝ) / 2) * x ^ (-(5 : ℝ) / 14 - ε) := by gcongr
        _ = x ^ ((1 : ℝ) / 7 - ε) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ x ^ ((1 : ℝ) / 7) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε0])
    dsimp [D]; rw [div_le_iff₀ hypos]
    calc (M : ℝ) * (N : ℝ) ≤ (y * x ^ (-ε)) * x ^ ((1 : ℝ) / 7) :=
          mul_le_mul hMub hN_17 (Nat.cast_nonneg _) (by positivity)
      _ ≤ (y * 1) * x ^ ((1 : ℝ) / 7) := by
          gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hε0])
      _ = x ^ ((1 : ℝ) / 7) * y := by ring
  have hH_x17 : (H : ℝ) ≤ 8 * x ^ ((1 : ℝ) / 7) * x ^ (2 * η) := by
    calc (H : ℝ) ≤ 8 * (D / y) * x ^ (2 * η) := by
          have : 8 * (D / y) * x ^ (2 * η) = 8 * D / y * x ^ (2 * η) := by ring
          linarith only [hH_le, this]
      _ ≤ 8 * x ^ ((1 : ℝ) / 7) * x ^ (2 * η) := by gcongr
  have hH'1_x : (H' : ℝ) + 1 ≤ x := by
    have hcast : (H' : ℝ) + 1 = (H : ℝ) := by dsimp [H']; rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    have h67 : (8 : ℝ) ≤ x ^ ((6 : ℝ) / 7 - 2 * η) := by
      have : x ^ η ≤ x ^ ((6 : ℝ) / 7 - 2 * η) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hηsmall])
      linarith only [hxη_ge, this]
    calc (H : ℝ) ≤ 8 * x ^ ((1 : ℝ) / 7) * x ^ (2 * η) := hH_x17
      _ ≤ x ^ ((6 : ℝ) / 7 - 2 * η) * x ^ ((1 : ℝ) / 7) * x ^ (2 * η) := by gcongr
      _ = x := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          have : (6 : ℝ) / 7 - 2 * η + (1 : ℝ) / 7 + 2 * η = 1 := by ring
          rw [this, Real.rpow_one]
  have hpois := lemma4_pois_trunc_sum hε0 hε1 rfl hx hy_ge1 hy_half hM hN hH2 hH_lb hH_x17 a b ha hb
  let Hset : Finset ℤ := (Finset.Icc (-(H' : ℤ)) (H' : ℤ)).filter (· ≠ 0)
  let Sfun : ℝ → ℂ := fun ξ => ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), ∑ h ∈ Hset,
    ((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) * eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ)))
  have hint_main : ‖∫ ξ in (x - y)..x, (fWeight r x y ξ : ℂ) * Sfun ξ‖ ≤ C_S * y * x ^ (-δ) := by
    have hfp := fWeight_props hr1 (x := x) hypos
    have hle : ‖∫ ξ in (x - y)..x, (fWeight r x y ξ : ℂ) * Sfun ξ‖ ≤
        ∫ _ in (x - y)..x, C_S * x ^ (-δ) :=
      intervalIntegral.norm_integral_le_of_norm_le (by linarith only [hypos] : x - y ≤ x)
        (Filter.Eventually.of_forall fun ξ hξ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hfp.1 ξ)]
          have hS_ub := lemma4_S_unif_bound hCtpos hCdpos hC5pos hClpos hCbpos hε0 hε1
            hLt' hdiag hL5 hlog hblk hx hxη_ge hy1 hy2
            (by linarith only [hξ.1, hy_half]) hξ.2 hM2 hN hH'1 hH'_le_N hMub hNub hM_lb hH'_le hH'1_x a b ha hb
          calc fWeight r x y ξ * ‖Sfun ξ‖ ≤ 1 * (C_S * x ^ (-δ)) :=
                mul_le_mul (hfp.2.1 ξ) hS_ub (norm_nonneg _) zero_le_one
            _ = C_S * x ^ (-δ) := one_mul _)
        intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlen : x - (x - y) = y := by ring
    rw [hlen] at hle; linarith only [hle]
  have hfinal := norm_le_norm_add_norm_sub'
    ((∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
      a m * b n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2) : ℝ) : ℂ)
    (∫ ξ in (x - y)..x, (fWeight r x y ξ : ℂ) * Sfun ξ)
  rw [Complex.norm_real] at hfinal
  have hcomb : ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
      a m * b n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)‖ ≤ (8 * C_pois + C_S) * y * x ^ (-δ) := by
    linarith only [hfinal, hint_main, hpois]
  exact hcomb.trans (by gcongr; exact le_max_right _ _)

/-! ### 3. Modular helpers and lift to `Dyadic2k.RI.RealBilinearExpansion` -/

private lemma realBilinearExpansion_rewrite {A B J : ℕ} {c : ℕ → ℝ} {cost : ℝ}
    (hexp : Dyadic2k.RI.RealBilinearExpansion (Finset.Ioc 0 (A * B)) c A B J cost)
    (f : ℕ → ℝ) :
    ∃ (Nbox : ℕ) (w : Fin Nbox → ℝ) (α β : Fin Nbox → ℕ → ℝ),
      (∑ i, |w i|) ≤ cost ∧
      (∀ i n, |α i n| ≤ (n.divisors.card : ℝ) ^ J ∧ |β i n| ≤ (n.divisors.card : ℝ) ^ J) ∧
      ∑ d ∈ Finset.Ioc 0 (A * B), c d * f d =
        ∑ i : Fin Nbox, w i * ∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B, α i m * β i n * f (m * n) := by
  obtain ⟨Nbox, w, α, β, hw, hdiv, hsupp, heq⟩ := hexp
  refine ⟨Nbox, w, α, β, hw, hdiv, ?_⟩
  have h1 : ∑ d ∈ Finset.Ioc 0 (A * B), c d * f d =
      ∑ i : Fin Nbox, w i * ∑ d ∈ Finset.Ioc 0 (A * B), (∑ m ∈ d.divisors, α i m * β i (d / m)) * f d := by
    have hcongr : ∑ d ∈ Finset.Ioc 0 (A * B), c d * f d =
        ∑ d ∈ Finset.Ioc 0 (A * B), ∑ i : Fin Nbox, w i * ((∑ m ∈ d.divisors, α i m * β i (d / m)) * f d) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [heq d hd, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hcongr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  let S1 : Finset (Σ _ : ℕ, ℕ) := (Finset.Ioc 0 (A * B)).sigma (fun d => d.divisors)
  let S1f : Finset (Σ _ : ℕ, ℕ) := S1.filter (fun p => p.2 ≤ A ∧ p.1 / p.2 ≤ B)
  let S2 : Finset (ℕ × ℕ) := Finset.Icc 1 A ×ˢ Finset.Icc 1 B
  have hlhs_sig : ∑ d ∈ Finset.Ioc 0 (A * B), (∑ m ∈ d.divisors, α i m * β i (d / m)) * f d =
      ∑ p ∈ S1f, α i p.2 * β i (p.1 / p.2) * f p.1 := by
    have h2 : ∑ d ∈ Finset.Ioc 0 (A * B), (∑ m ∈ d.divisors, α i m * β i (d / m)) * f d =
        ∑ p ∈ S1, α i p.2 * β i (p.1 / p.2) * f p.1 := by
      simp_rw [Finset.sum_mul]
      exact (Finset.sum_sigma (Finset.Ioc 0 (A * B)) (fun d => d.divisors)
        (fun p => α i p.2 * β i (p.1 / p.2) * f p.1)).symm
    rw [h2]; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpnot => ?_
    simp only [S1f, Finset.mem_filter, not_and_or, not_le] at hpnot
    rcases hpnot with hnot | hlt | hlt
    · exact absurd hp hnot
    · rw [(hsupp i p.2).1 hlt, zero_mul, zero_mul]
    · rw [(hsupp i (p.1 / p.2)).2 hlt, mul_zero, zero_mul]
  have hrhs_prod : ∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B, α i m * β i n * f (m * n) =
      ∑ q ∈ S2, α i q.1 * β i q.2 * f (q.1 * q.2) :=
    (Finset.sum_product (s := Finset.Icc 1 A) (t := Finset.Icc 1 B)
      (f := fun q : ℕ × ℕ => α i q.1 * β i q.2 * f (q.1 * q.2))).symm
  rw [hlhs_sig, hrhs_prod]; symm
  refine Finset.sum_nbij' (fun q => ⟨q.1 * q.2, q.1⟩) (fun p => (p.2, p.1 / p.2)) ?_ ?_ ?_ ?_ ?_
  · intro ⟨m, n⟩ hq
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp hq
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_Ioc.mpr ⟨by nlinarith, Nat.mul_le_mul hm2 hn2⟩,
       Nat.mem_divisors.mpr ⟨dvd_mul_right m n, by positivity⟩⟩,
      ⟨hm2, by rw [Nat.mul_div_cancel_left n (by omega)]; exact hn2⟩⟩
  · intro ⟨d, m⟩ hp
    obtain ⟨hpS1, hmA, hdmB⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hmd⟩ := Finset.mem_sigma.mp hpS1
    obtain ⟨hdv, hd0⟩ := Nat.mem_divisors.mp hmd
    dsimp only at hdv hd0
    have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hdv (Nat.pos_of_ne_zero hd0)
    have hdm1 : 1 ≤ d / m := by
      obtain ⟨k, rfl⟩ := hdv
      rw [Nat.mul_div_cancel_left k (by omega)]
      by_contra hk0; push Not at hk0; interval_cases k; simp at hd0
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmA⟩, Finset.mem_Icc.mpr ⟨hdm1, hdmB⟩⟩
  · intro ⟨m, n⟩ hq
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_product.mp hq).1).1
    have hdiv_mn : m * n / m = n := Nat.mul_div_cancel_left n (by omega)
    simp [hdiv_mn]
  · intro ⟨d, m⟩ hp
    obtain ⟨hpS1, _, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hmd⟩ := Finset.mem_sigma.mp hpS1
    obtain ⟨hdv, _⟩ := Nat.mem_divisors.mp hmd
    exact Sigma.ext (Nat.mul_div_cancel' hdv) (heq_of_eq rfl)
  · intro ⟨m, n⟩ hq
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_product.mp hq).1).1
    have hdiv_mn : m * n / m = n := Nat.mul_div_cancel_left n (by omega)
    simp [hdiv_mn]

private lemma bilinear_remA_edge_slice {r K : ℕ} {ε δ4 x y S_J S_const : ℝ}
    (hε0 : 0 < ε) (hr : r = ⌈4 / ε⌉₊ + 4) (hδ4le1 : δ4 ≤ 1)
    (hx : 16 ≤ x) (hy1 : 1 ≤ y) (hy2 : y ≤ x / 2)
    (hKub : (K : ℝ) ≤ y * x ^ (-ε))
    (hSJ_pos : 0 < S_J) (hSJ_sq : S_J ^ 2 ≤ S_const ^ 2 * x ^ (δ4 / 4))
    (g : ℕ → ℝ) (hg : ∀ d ∈ Finset.Icc 1 K, |g d| ≤ S_J ^ 2)
    (S : Finset ℕ) (hSsub : S ⊆ Finset.Icc 1 K) :
    |∑ d ∈ S, g d * remA (fWeight r x y) ⌊x⌋₊ d (y / 2)| ≤
      (4 * (2 * (r : ℝ) / Real.pi) ^ r) * S_const ^ 2 * y * x ^ (-(δ4 / 2)) := by
  have hr2 : 2 ≤ r := by omega
  have hxpos : 0 < x := by linarith only [hx]
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx]
  have hypos : 0 < y := by linarith only [hy1]
  let C_pois : ℝ := 4 * (2 * (r : ℝ) / Real.pi) ^ r
  have hK_le_y : (K : ℝ) ≤ y := hKub.trans (by
    calc y * x ^ (-ε) ≤ y * 1 := by
          gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hε0])
      _ = y := mul_one y)
  have hrem_small : ∀ d ∈ Finset.Icc 1 K, |remA (fWeight r x y) ⌊x⌋₊ d (y / 2)| ≤ C_pois * x ^ (-(4 : ℝ)) := by
    intro d hd
    obtain ⟨hd1, hdK⟩ := Finset.mem_Icc.mp hd
    have h1 := abs_remA_fWeight_le_of_H1 hr2 hd1 hx hy1 hy2
    have hdiv : (d : ℝ) / y ≤ x ^ (-ε) := by
      rw [div_le_iff₀ hypos, mul_comm]
      exact (Nat.cast_le.mpr hdK).trans hKub
    have hr4 : (4 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * ε := by
      have hceil : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have hrm : (⌈4 / ε⌉₊ : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show ⌈4 / ε⌉₊ ≤ r - 1 by omega)
      calc (4 : ℝ) = (4 / ε) * ε := by field_simp [hε0.ne']
        _ ≤ ((r - 1 : ℕ) : ℝ) * ε := by gcongr; linarith only [hceil, hrm]
    calc |remA (fWeight r x y) ⌊x⌋₊ d (y / 2)|
        ≤ C_pois * ((d : ℝ) / y) ^ (r - 1) := h1
      _ ≤ C_pois * (x ^ (-ε)) ^ (r - 1) := by gcongr
      _ = C_pois * x ^ (-(((r - 1 : ℕ) : ℝ) * ε)) := by
          rw [← Real.rpow_natCast (x ^ (-ε)) (r - 1), ← Real.rpow_mul hxpos.le]; congr 2; ring
      _ ≤ C_pois * x ^ (-(4 : ℝ)) := by gcongr
  calc |∑ d ∈ S, g d * remA (fWeight r x y) ⌊x⌋₊ d (y / 2)|
      ≤ ∑ d ∈ S, |g d * remA (fWeight r x y) ⌊x⌋₊ d (y / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ S, (S_J ^ 2 * (C_pois * x ^ (-(4 : ℝ)))) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [abs_mul]
        exact mul_le_mul (hg d (hSsub hd)) (hrem_small d (hSsub hd)) (abs_nonneg _) (sq_nonneg S_J)
    _ = (S.card : ℝ) * (S_J ^ 2 * (C_pois * x ^ (-(4 : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K : ℝ) * (S_J ^ 2 * (C_pois * x ^ (-(4 : ℝ)))) := by
        have hcard : S.card ≤ K := (Finset.card_le_card hSsub).trans (by rw [Nat.card_Icc]; omega)
        gcongr
    _ ≤ y * ((S_const ^ 2 * x ^ (δ4 / 4)) * (C_pois * x ^ (-(4 : ℝ)))) := by gcongr
    _ = C_pois * S_const ^ 2 * y * x ^ (δ4 / 4 - 4) := by
        have hx_eq : x ^ (δ4 / 4) * x ^ (-(4 : ℝ)) = x ^ (δ4 / 4 - 4) := by
          rw [← Real.rpow_add hxpos, sub_eq_add_neg]
        calc y * (S_const ^ 2 * x ^ (δ4 / 4) * (C_pois * x ^ (-(4 : ℝ))))
            = C_pois * S_const ^ 2 * y * (x ^ (δ4 / 4) * x ^ (-(4 : ℝ))) := by ring
          _ = C_pois * S_const ^ 2 * y * x ^ (δ4 / 4 - 4) := by rw [hx_eq]
    _ ≤ C_pois * S_const ^ 2 * y * x ^ (-(δ4 / 2)) := by gcongr; linarith only [hδ4le1]

private lemma bilinear_remA_bulk_box {A B : ℕ} {ε δ4 C4 Cl x y S_J S_const : ℝ}
    (hC4 : 0 < C4) (hCl : 0 < Cl) (hδ4pos : 0 < δ4)
    (hL4 : ∀ (x y : ℝ) (M N : ℕ) (a b : ℕ → ℝ),
      16 ≤ x → x ^ ((2 : ℝ) / 5) ≤ y → y ≤ x ^ ((1 : ℝ) / 2) →
      1 ≤ M → 1 ≤ N →
      (M : ℝ) ≤ y * x ^ (-ε) → (N : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε) →
      (∀ m, |a m| ≤ 1) → (∀ n, |b n| ≤ 1) →
      |∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        a m * b n * remA (fWeight (⌈4 / ε⌉₊ + 4) x y) ⌊x⌋₊ (m * n) (y / 2)| ≤ C4 * y * x ^ (-δ4))
    (hCl_bound : ∀ K : ℕ, 1 ≤ K → ((Nat.log 2 K : ℝ) + 1) ^ 2 ≤ Cl * ((K : ℝ) + 1) ^ (δ4 / 4))
    (hx : 16 ≤ x) (hy1 : x ^ ((2 : ℝ) / 5) ≤ y) (hy2 : y ≤ x ^ ((1 : ℝ) / 2))
    (hA1 : 1 ≤ A) (hB1 : 1 ≤ B)
    (hAub : (A : ℝ) ≤ y * x ^ (-ε)) (hBub : (B : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε))
    (hAx : (A : ℝ) ≤ x) (hBx : (B : ℝ) ≤ x)
    (hSJ_pos : 0 < S_J) (hSJ_sq : S_J ^ 2 ≤ S_const ^ 2 * x ^ (δ4 / 4))
    (α β : ℕ → ℝ) (hα : ∀ m ∈ Finset.Icc 1 A, |α m| ≤ S_J) (hβ : ∀ n ∈ Finset.Icc 1 B, |β n| ≤ S_J) :
    |∑ m ∈ Finset.Icc 2 A, ∑ n ∈ Finset.Icc 2 B,
      α m * β n * remA (fWeight (⌈4 / ε⌉₊ + 4) x y) ⌊x⌋₊ (m * n) (y / 2)| ≤
      (Cl * C4 * S_const ^ 2 * (2 : ℝ) ^ (δ4 / 4)) * y * x ^ (-(δ4 / 2)) := by
  let r : ℕ := ⌈4 / ε⌉₊ + 4
  change |∑ m ∈ Finset.Icc 2 A, ∑ n ∈ Finset.Icc 2 B,
    α m * β n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)| ≤ _
  have hxpos : 0 < x := by linarith only [hx]
  have hypos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hy1
  rw [sum_Icc_two_eq_sum_dyadic A]
  have hinner_dyad : ∀ j : ℕ,
      ∑ m ∈ Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) A), ∑ n ∈ Finset.Icc 2 B,
        α m * β n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2) =
      ∑ k ∈ Finset.range (Nat.log 2 B + 1),
        ∑ m ∈ Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) A),
          ∑ n ∈ Finset.Ioc (2 ^ k) (min (2 * 2 ^ k) B),
            α m * β n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2) := by
    intro j; simp_rw [sum_Icc_two_eq_sum_dyadic B]; rw [Finset.sum_comm]
  simp_rw [hinner_dyad]
  have hdyad_block : ∀ j ∈ Finset.range (Nat.log 2 A + 1), ∀ k ∈ Finset.range (Nat.log 2 B + 1),
      |∑ m ∈ Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) A),
        ∑ n ∈ Finset.Ioc (2 ^ k) (min (2 * 2 ^ k) B),
          α m * β n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)| ≤
      C4 * S_const ^ 2 * y * x ^ (-3 * δ4 / 4) := by
    intro j _ k _
    by_cases hlt : 2 ^ j < A ∧ 2 ^ k < B
    · let M := 2 ^ j
      let N := 2 ^ k
      have hM1 : 1 ≤ M := Nat.one_le_pow j 2 (by norm_num)
      have hN1 : 1 ≤ N := Nat.one_le_pow k 2 (by norm_num)
      have hMub : (M : ℝ) ≤ y * x ^ (-ε) := le_trans (by exact_mod_cast hlt.1.le) hAub
      have hNub : (N : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε) := le_trans (by exact_mod_cast hlt.2.le) hBub
      let a' : ℕ → ℝ := fun m => if m ∈ Finset.Ioc M (min (2 * M) A) then α m / S_J else 0
      let b' : ℕ → ℝ := fun n => if n ∈ Finset.Ioc N (min (2 * N) B) then β n / S_J else 0
      have ha' : ∀ m, |a' m| ≤ 1 := by
        intro m; dsimp [a']; split_ifs with hm
        · obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
          rw [abs_div, abs_of_pos hSJ_pos, div_le_one hSJ_pos]
          exact hα m (Finset.mem_Icc.mpr ⟨by omega, hm2.trans (min_le_right _ _)⟩)
        · simp
      have hb' : ∀ n, |b' n| ≤ 1 := by
        intro n; dsimp [b']; split_ifs with hn
        · obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
          rw [abs_div, abs_of_pos hSJ_pos, div_le_one hSJ_pos]
          exact hβ n (Finset.mem_Icc.mpr ⟨by omega, hn2.trans (min_le_right _ _)⟩)
        · simp
      have hblock_eq : ∑ m ∈ Finset.Ioc M (min (2 * M) A),
          ∑ n ∈ Finset.Ioc N (min (2 * N) B),
            α m * β n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2) =
          S_J ^ 2 * ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
            a' m * b' n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2) := by
        symm
        rw [Finset.mul_sum]
        refine (Finset.sum_subset (Finset.Ioc_subset_Ioc_right (min_le_left (2 * M) A))
          fun m _ hmnot => ?_).symm.trans ?_
        · simp only [a', hmnot, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
        · refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mul_sum]
          refine (Finset.sum_subset (Finset.Ioc_subset_Ioc_right (min_le_left (2 * N) B))
            fun n _ hnnot => ?_).symm.trans ?_
          · simp only [b', hnnot, ↓reduceIte, mul_zero, zero_mul]
          · refine Finset.sum_congr rfl fun n hn => ?_
            simp only [a', b', hm, hn, ↓reduceIte]
            field_simp [hSJ_pos.ne']
      rw [hblock_eq, abs_mul, abs_of_nonneg (sq_nonneg S_J)]
      have hl4 := hL4 x y M N a' b' hx hy1 hy2 hM1 hN1 hMub hNub ha' hb'
      calc S_J ^ 2 * |∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
            a' m * b' n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)|
          ≤ (S_const ^ 2 * x ^ (δ4 / 4)) * (C4 * y * x ^ (-δ4)) :=
            mul_le_mul hSJ_sq hl4 (abs_nonneg _) (by positivity)
        _ = C4 * S_const ^ 2 * y * x ^ (-3 * δ4 / 4) := by
            have hx_eq : x ^ (δ4 / 4) * x ^ (-δ4) = x ^ (-3 * δ4 / 4) := by
              rw [← Real.rpow_add hxpos]; congr 1; ring
            calc S_const ^ 2 * x ^ (δ4 / 4) * (C4 * y * x ^ (-δ4))
                = C4 * S_const ^ 2 * y * (x ^ (δ4 / 4) * x ^ (-δ4)) := by ring
              _ = C4 * S_const ^ 2 * y * x ^ (-3 * δ4 / 4) := by rw [hx_eq]
    · rw [not_and_or, not_lt, not_lt] at hlt
      rcases hlt with h1 | h2
      · have hempty : Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) A) = ∅ := by
          ext m; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
        rw [hempty, Finset.sum_empty, abs_zero]; positivity
      · have hempty : Finset.Ioc (2 ^ k) (min (2 * 2 ^ k) B) = ∅ := by
          ext n; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
        simp only [hempty, Finset.sum_empty, Finset.sum_const_zero, abs_zero]; positivity
  have hlog_prod : ((Nat.log 2 A + 1 : ℕ) : ℝ) * ((Nat.log 2 B + 1 : ℕ) : ℝ) ≤
      Cl * (2 : ℝ) ^ (δ4 / 4) * x ^ (δ4 / 4) := by
    let M_AB := max A B
    have hMAB1 : 1 ≤ M_AB := hA1.trans (le_max_left A B)
    have hMAB_le : (M_AB : ℝ) + 1 ≤ 2 * x := by
      have : (M_AB : ℝ) ≤ x := by
        dsimp [M_AB]; rcases le_total A B with h | h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
      linarith only [this, hx]
    have h1 : (Nat.log 2 A : ℝ) + 1 ≤ (Nat.log 2 M_AB : ℝ) + 1 := by
      gcongr; exact le_max_left A B
    have h2 : (Nat.log 2 B : ℝ) + 1 ≤ (Nat.log 2 M_AB : ℝ) + 1 := by
      gcongr; exact le_max_right A B
    calc ((Nat.log 2 A + 1 : ℕ) : ℝ) * ((Nat.log 2 B + 1 : ℕ) : ℝ)
        = ((Nat.log 2 A : ℝ) + 1) * ((Nat.log 2 B : ℝ) + 1) := by push_cast; rfl
      _ ≤ ((Nat.log 2 M_AB : ℝ) + 1) * ((Nat.log 2 M_AB : ℝ) + 1) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ((Nat.log 2 M_AB : ℝ) + 1) ^ 2 := (sq _).symm
      _ ≤ Cl * ((M_AB : ℝ) + 1) ^ (δ4 / 4) := hCl_bound M_AB hMAB1
      _ ≤ Cl * (2 * x) ^ (δ4 / 4) := by gcongr
      _ = Cl * (2 : ℝ) ^ (δ4 / 4) * x ^ (δ4 / 4) := by
          rw [Real.mul_rpow (by norm_num) hxpos.le, mul_assoc]
  calc _ ≤ ∑ j ∈ Finset.range (Nat.log 2 A + 1), ∑ k ∈ Finset.range (Nat.log 2 B + 1),
        |∑ m ∈ Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) A),
          ∑ n ∈ Finset.Ioc (2 ^ k) (min (2 * 2 ^ k) B),
            α m * β n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 A + 1), ∑ _k ∈ Finset.range (Nat.log 2 B + 1),
        (C4 * S_const ^ 2 * y * x ^ (-3 * δ4 / 4)) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hdyad_block j hj k hk
    _ = (((Nat.log 2 A + 1 : ℕ) : ℝ) * ((Nat.log 2 B + 1 : ℕ) : ℝ)) *
        (C4 * S_const ^ 2 * y * x ^ (-3 * δ4 / 4)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ (Cl * (2 : ℝ) ^ (δ4 / 4) * x ^ (δ4 / 4)) *
        (C4 * S_const ^ 2 * y * x ^ (-3 * δ4 / 4)) := by gcongr
    _ = (Cl * C4 * S_const ^ 2 * (2 : ℝ) ^ (δ4 / 4)) * y * x ^ (-(δ4 / 2)) := by
        have hx_eq : x ^ (δ4 / 4) * x ^ (-3 * δ4 / 4) = x ^ (-(δ4 / 2)) := by
          rw [← Real.rpow_add hxpos]; congr 1; ring
        calc Cl * (2 : ℝ) ^ (δ4 / 4) * x ^ (δ4 / 4) * (C4 * S_const ^ 2 * y * x ^ (-3 * δ4 / 4))
            = (Cl * C4 * S_const ^ 2 * (2 : ℝ) ^ (δ4 / 4)) * y * (x ^ (δ4 / 4) * x ^ (-3 * δ4 / 4)) := by ring
          _ = (Cl * C4 * S_const ^ 2 * (2 : ℝ) ^ (δ4 / 4)) * y * x ^ (-(δ4 / 2)) := by rw [hx_eq]

/-- Lift of `lemma4_dyadic` to `Dyadic2k.RI.RealBilinearExpansion`. -/
theorem bilinear_remA_of_expansion
    (hL3t : Lemma3TrivProp) (hL3p : Lemma3PoissonProp) (hV4 : Vdc4SqrtProp)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 100) (J : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (x y : ℝ) (A B : ℕ) (c : ℕ → ℝ) (cost : ℝ),
        16 ≤ x → x ^ ((2 : ℝ) / 5) ≤ y → y ≤ x ^ ((1 : ℝ) / 2) →
        (A : ℝ) ≤ y * x ^ (-ε) → (B : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε) →
        0 ≤ cost →
        Dyadic2k.RI.RealBilinearExpansion (Finset.Ioc 0 (A * B)) c A B J cost →
        |∑ d ∈ Finset.Ioc 0 (A * B),
          c d * remA (fWeight (⌈4 / ε⌉₊ + 4) x y) ⌊x⌋₊ d (y / 2)| ≤
        C * cost * y * x ^ (-δ) := by
  let r : ℕ := ⌈4 / ε⌉₊ + 4
  obtain ⟨δ4_raw, hδ4_raw, C4, hC4pos, hL4_raw⟩ := lemma4_dyadic hL3t hL3p hV4 ε hε0 hε1
  let δ4 : ℝ := min δ4_raw 1
  have hδ4pos : 0 < δ4 := lt_min hδ4_raw zero_lt_one
  have hδ4le1 : δ4 ≤ 1 := min_le_right _ _
  let δ : ℝ := δ4 / 2
  have hδpos : 0 < δ := half_pos hδ4pos
  let ητ : ℝ := δ4 / (8 * ((J : ℝ) + 1))
  have hητpos : 0 < ητ := by dsimp [ητ]; positivity
  obtain ⟨Cτ, hCτpos, hCτ⟩ := tau_le_rpow ητ hητpos
  obtain ⟨Cl, hClpos, hCl⟩ := natLog_sq_le_rpow (δ4 / 4) (by positivity)
  let C_pois : ℝ := 4 * (2 * (r : ℝ) / Real.pi) ^ r
  let S_const : ℝ := (Cτ * (2 : ℝ) ^ ητ) ^ J
  let C_edge : ℝ := 2 * C_pois * S_const ^ 2
  let C_mid : ℝ := Cl * C4 * S_const ^ 2 * (2 : ℝ) ^ (δ4 / 4)
  let C : ℝ := C_edge + C_mid
  refine ⟨δ, hδpos, C, by positivity, fun x y A B c cost hx hy1 hy2 hAub hBub hcost hexp => ?_⟩
  have hxpos : 0 < x := by linarith only [hx]
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx]
  have hypos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hy1
  have hy_ge1 : 1 ≤ y := (Real.one_le_rpow hx1 (by norm_num)).trans hy1
  have hy_half : y ≤ x / 2 := by
    have hsq : x ^ ((1 : ℝ) / 2) ≤ x / 2 := by
      rw [← Real.sqrt_eq_rpow]
      have h16 : (4 : ℝ) ≤ Real.sqrt x := by
        rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hx
      have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
      nlinarith only [h16, hsqx]
    exact hy2.trans hsq
  by_cases hAB0 : A = 0 ∨ B = 0
  · have hzero : A * B = 0 := by rcases hAB0 with rfl | rfl <;> simp
    rw [hzero, Finset.Ioc_eq_empty (by omega), Finset.sum_empty, abs_zero]
    positivity
  push Not at hAB0
  have hA1 : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr hAB0.1
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr hAB0.2
  have hBub_eps : (B : ℝ) ≤ y * x ^ (-ε) := hBub.trans (by gcongr; norm_num)
  have hA_le_x : (A : ℝ) ≤ x := by
    have h1 : (A : ℝ) ≤ y := hAub.trans (by
      calc y * x ^ (-ε) ≤ y * 1 := by
            gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hε0])
        _ = y := mul_one y)
    linarith only [h1, hy_half, hx]
  have hB_le_x : (B : ℝ) ≤ x := by
    have h1 : (B : ℝ) ≤ y := hBub_eps.trans (by
      calc y * x ^ (-ε) ≤ y * 1 := by
            gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hε0])
        _ = y := mul_one y)
    linarith only [h1, hy_half, hx]
  obtain ⟨Nbox, w, α, β, hw, hdiv, hrew⟩ :=
    realBilinearExpansion_rewrite hexp (fun d => remA (fWeight r x y) ⌊x⌋₊ d (y / 2))
  let S_J : ℝ := S_const * x ^ ((J : ℝ) * ητ)
  have hSJ_pos : 0 < S_J := by dsimp [S_J, S_const]; positivity
  have hdiv_SJ : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ 2 * x → ((k.divisors.card : ℕ) : ℝ) ^ J ≤ S_J := by
    intro k hk1 hkx
    have h1 : ((k.divisors.card : ℕ) : ℝ) ≤ Cτ * (2 * x) ^ ητ := (hCτ k hk1).trans (by gcongr)
    calc ((k.divisors.card : ℕ) : ℝ) ^ J ≤ (Cτ * (2 * x) ^ ητ) ^ J :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 J
      _ = S_J := by
          dsimp [S_J, S_const]
          rw [Real.mul_rpow (by norm_num) hxpos.le, ← mul_assoc, mul_pow,
            ← Real.rpow_natCast (x ^ ητ) J, ← Real.rpow_mul hxpos.le, mul_comm ητ]
  have hSJ_sq : S_J ^ 2 ≤ S_const ^ 2 * x ^ (δ4 / 4) := by
    dsimp [S_J]
    rw [mul_pow, ← Real.rpow_natCast (x ^ ((J : ℝ) * ητ)) 2, ← Real.rpow_mul hxpos.le]
    have hexp : (J : ℝ) * ητ * ((2 : ℕ) : ℝ) ≤ δ4 / 4 := by
      dsimp [ητ]
      have hJpos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
      have h1 : (J : ℝ) / ((J : ℝ) + 1) ≤ 1 := (div_le_one hJpos).mpr (by linarith)
      calc (J : ℝ) * (δ4 / (8 * ((J : ℝ) + 1))) * 2 = ((J : ℝ) / ((J : ℝ) + 1)) * (δ4 / 4) := by
            field_simp [hJpos.ne']; ring
        _ ≤ 1 * (δ4 / 4) := by gcongr
        _ = δ4 / 4 := one_mul _
    gcongr
  have hL4_cap : ∀ (x' y' : ℝ) (M N : ℕ) (a b : ℕ → ℝ),
      16 ≤ x' → x' ^ ((2 : ℝ) / 5) ≤ y' → y' ≤ x' ^ ((1 : ℝ) / 2) →
      1 ≤ M → 1 ≤ N →
      (M : ℝ) ≤ y' * x' ^ (-ε) → (N : ℝ) ≤ y' * x' ^ (-(5 : ℝ) / 14 - ε) →
      (∀ m, |a m| ≤ 1) → (∀ n, |b n| ≤ 1) →
      |∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        a m * b n * remA (fWeight r x' y') ⌊x'⌋₊ (m * n) (y' / 2)| ≤ C4 * y' * x' ^ (-δ4) := by
    intro x' y' M N a b hx' hy1' hy2' hM hN hM' hN' ha' hb'
    have h1 := hL4_raw x' y' M N a b hx' hy1' hy2' hM hN hM' hN' ha' hb'
    rw [Real.norm_eq_abs] at h1
    have hx'1 : (1 : ℝ) ≤ x' := by linarith only [hx']
    have hy'pos : 0 < y' := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith only [hx']) _) hy1'
    exact h1.trans (by gcongr; exact min_le_left δ4_raw 1)
  have hbox : ∀ i : Fin Nbox,
      |∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B,
        α i m * β i n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)| ≤ C * y * x ^ (-δ) := by
    intro i
    have hα_SJ : ∀ m ∈ Finset.Icc 1 A, |α i m| ≤ S_J := fun m hm =>
      (hdiv i m).1.trans (hdiv_SJ m (Finset.mem_Icc.mp hm).1 (by
        have h1 : (m : ℝ) ≤ (A : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
        linarith only [h1, hA_le_x, hx]))
    have hβ_SJ : ∀ n ∈ Finset.Icc 1 B, |β i n| ≤ S_J := fun n hn =>
      (hdiv i n).2.trans (hdiv_SJ n (Finset.mem_Icc.mp hn).1 (by
        have h1 : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        linarith only [h1, hB_le_x, hx]))
    have hsplitA : Finset.Icc 1 A = insert 1 (Finset.Icc 2 A) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplitB : Finset.Icc 1 B = insert 1 (Finset.Icc 2 B) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplitA, Finset.sum_insert (by simp)]
    have hsplitB_sum : ∑ m ∈ Finset.Icc 2 A, ∑ n ∈ Finset.Icc 1 B,
        α i m * β i n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2) =
        (∑ m ∈ Finset.Icc 2 A, α i m * β i 1 * remA (fWeight r x y) ⌊x⌋₊ (m * 1) (y / 2)) +
        (∑ m ∈ Finset.Icc 2 A, ∑ n ∈ Finset.Icc 2 B,
          α i m * β i n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by rw [hsplitB, Finset.sum_insert (by simp)]
    rw [hsplitB_sum]
    have hslice1 : |∑ n ∈ Finset.Icc 1 B, α i 1 * β i n * remA (fWeight r x y) ⌊x⌋₊ (1 * n) (y / 2)| ≤
        C_pois * S_const ^ 2 * y * x ^ (-δ) := by
      simp_rw [one_mul]
      exact bilinear_remA_edge_slice hε0 rfl hδ4le1 hx hy_ge1 hy_half hBub_eps hSJ_pos hSJ_sq
        (fun n => α i 1 * β i n)
        (fun n hn => by
          rw [abs_mul, sq]
          exact mul_le_mul (hα_SJ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hA1⟩)) (hβ_SJ n hn) (abs_nonneg _) hSJ_pos.le)
        (Finset.Icc 1 B) Subset.rfl
    have hslice2 : |∑ m ∈ Finset.Icc 2 A, α i m * β i 1 * remA (fWeight r x y) ⌊x⌋₊ (m * 1) (y / 2)| ≤
        C_pois * S_const ^ 2 * y * x ^ (-δ) := by
      simp_rw [mul_one]
      exact bilinear_remA_edge_slice hε0 rfl hδ4le1 hx hy_ge1 hy_half hAub hSJ_pos hSJ_sq
        (fun m => α i m * β i 1)
        (fun m hm => by
          rw [abs_mul, sq]
          exact mul_le_mul (hα_SJ m hm) (hβ_SJ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hB1⟩)) (abs_nonneg _) hSJ_pos.le)
        (Finset.Icc 2 A) (Finset.Icc_subset_Icc_left (by omega))
    have hbulk := bilinear_remA_bulk_box hC4pos hClpos hδ4pos hL4_cap hCl hx hy1 hy2
      hA1 hB1 hAub hBub hA_le_x hB_le_x hSJ_pos hSJ_sq (α i) (β i) hα_SJ hβ_SJ
    have htri1 := abs_add_le
      (∑ n ∈ Finset.Icc 1 B, α i 1 * β i n * remA (fWeight r x y) ⌊x⌋₊ (1 * n) (y / 2))
      ((∑ m ∈ Finset.Icc 2 A, α i m * β i 1 * remA (fWeight r x y) ⌊x⌋₊ (m * 1) (y / 2)) +
        ∑ m ∈ Finset.Icc 2 A, ∑ n ∈ Finset.Icc 2 B,
          α i m * β i n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2))
    have htri2 := abs_add_le
      (∑ m ∈ Finset.Icc 2 A, α i m * β i 1 * remA (fWeight r x y) ⌊x⌋₊ (m * 1) (y / 2))
      (∑ m ∈ Finset.Icc 2 A, ∑ n ∈ Finset.Icc 2 B,
        α i m * β i n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2))
    dsimp [C, C_edge, C_mid, δ] at hslice1 hslice2 hbulk ⊢
    linarith only [htri1, htri2, hslice1, hslice2, hbulk]
  rw [hrew]
  calc |∑ i : Fin Nbox, w i *
        ∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B,
          α i m * β i n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)|
      ≤ ∑ i : Fin Nbox, |w i *
        ∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B,
          α i m * β i n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin Nbox, |w i| * (C * y * x ^ (-δ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hbox i) (abs_nonneg _)
    _ = (∑ i : Fin Nbox, |w i|) * (C * y * x ^ (-δ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ cost * (C * y * x ^ (-δ)) := by gcongr
    _ = C * cost * y * x ^ (-δ) := by ring

end

end IwaniecLaborde
