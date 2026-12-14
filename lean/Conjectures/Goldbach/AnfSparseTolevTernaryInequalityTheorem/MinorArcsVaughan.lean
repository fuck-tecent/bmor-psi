import Conjectures.Goldbach.AnfSparseTolevTernaryInequalityTheorem.MinorArcs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TolevTernary.Minor

open scoped BigOperators
open Real TolevTernary.VdC TolevTernary.Vaughan

/-! ### Part 4: Optimal H selection, dyadic Type II sum, and Vaughan minor-arc bound -/

lemma bilinear_block_opt_bound
    {X N₁ N₂ M₁ M₂ : ℕ}
    (hN1 : 1 ≤ N₁) (hN12 : N₁ ≤ N₂ - N₁) (hN2 : N₂ ≤ 4 * N₁)
    (hM1 : 1 ≤ M₁) (hM12 : M₁ ≤ M₂ - M₁) (hM2 : M₂ ≤ 4 * M₁)
    (f g : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ n, |f n| ≤ L) (hg : ∀ m, |g m| ≤ L)
    {c α : ℝ} (hc1 : 1 < c) (hc2 : c < 2) (hα : α ≠ 0)
    (hlam_le1 : |α| * c ^ 2 * (c - 1) * (N₁ : ℝ) ^ (c - 1) * (M₁ : ℝ) ^ (c - 2) ≤ 1) :
    let lam₀ : ℝ := |α| * c ^ 2 * (c - 1) * (N₁ : ℝ) ^ (c - 1) * (M₁ : ℝ) ^ (c - 2)
    ‖∑ m ∈ Finset.Ioc M₁ M₂, (g m : ℂ) *
      ∑ n ∈ Finset.Ioc N₁ N₂,
        (if X / 2 < n * m ∧ n * m ≤ X then (f n : ℂ) else 0) *
          e (α * ((n : ℝ) * (m : ℝ)) ^ c)‖ ^ 2 ≤
      L ^ 4 * (9 * (M₁ : ℝ) * (N₁ : ℝ)) ^ 2 *
        (2 / (N₁ : ℝ) + 244 * lam₀ ^ ((1 : ℝ) / 3) +
          600 / ((M₁ : ℝ) * lam₀ ^ ((1 : ℝ) / 3)) +
          400 / ((M₁ : ℝ) * Real.sqrt ((N₁ : ℝ) * lam₀)) + 4 / (M₁ : ℝ)) := by
  intro lam₀
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hcc_pos : 0 < c ^ 2 * (c - 1) := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hlam0_pos : 0 < lam₀ := by
    dsimp only [lam₀]
    have h1 : 0 < |α| * c ^ 2 * (c - 1) := by rw [mul_assoc]; exact mul_pos (abs_pos.mpr hα) hcc_pos
    exact mul_pos (mul_pos h1 (Real.rpow_pos_of_pos hN1_pos _)) (Real.rpow_pos_of_pos hM1_pos _)
  set H₀ : ℕ := Nat.floor (lam₀ ^ (-(1 : ℝ) / 3))
  have hpow_ge1 : 1 ≤ lam₀ ^ (-(1 : ℝ) / 3) := by
    rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hlam0_pos.le]
    have h1 : lam₀ ^ ((1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hlam0_pos.le hlam_le1 (by norm_num)
    exact one_le_inv₀ (Real.rpow_pos_of_pos hlam0_pos _) |>.mpr h1
  have hH0_ge1 : 1 ≤ H₀ := Nat.le_floor hpow_ge1
  set H : ℕ := min (N₂ - N₁) H₀
  have hH1 : 1 ≤ H := le_min (by omega) hH0_ge1
  have hHN : H ≤ N₂ - N₁ := min_le_left _ _
  have hbd := bilinear_dyadic_bound (X := X) hN1 (by omega : N₁ < N₂) hN2
    hM1 (by omega : M₁ < M₂) hM2 hH1 hHN f g L hL hf hg hc1 hc2 hα
  dsimp only at hbd
  set N : ℝ := ((N₂ - N₁ : ℕ) : ℝ)
  set M : ℝ := ((M₂ - M₁ : ℕ) : ℝ)
  have hM_ge : (M₁ : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast hM12
  have hN_ge : (N₁ : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hN12
  have hMN_le : M * N ≤ 9 * (M₁ : ℝ) * (N₁ : ℝ) := by
    have hM_le : M ≤ 3 * (M₁ : ℝ) := by dsimp only [M]; exact_mod_cast (by omega : M₂ - M₁ ≤ 3 * M₁)
    have hN_le : N ≤ 3 * (N₁ : ℝ) := by dsimp only [N]; exact_mod_cast (by omega : N₂ - N₁ ≤ 3 * N₁)
    have h1 := mul_le_mul hM_le hN_le (by positivity) (by positivity)
    linarith
  have hH_le_pow : (H : ℝ) ≤ lam₀ ^ (-(1 : ℝ) / 3) := by
    have h1 : (H : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast min_le_right (N₂ - N₁) H₀
    exact le_trans h1 (Nat.floor_le (by positivity))
  have hHlam_le : (H : ℝ) * lam₀ ≤ lam₀ ^ ((2 : ℝ) / 3) := by
    calc (H : ℝ) * lam₀ ≤ lam₀ ^ (-(1 : ℝ) / 3) * lam₀ :=
          mul_le_mul_of_nonneg_right hH_le_pow hlam0_pos.le
      _ = lam₀ ^ (-(1 : ℝ) / 3) * lam₀ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = lam₀ ^ (-(1 : ℝ) / 3 + 1) := (Real.rpow_add hlam0_pos _ _).symm
      _ = lam₀ ^ ((2 : ℝ) / 3) := by norm_num
  have hsqrt_le : Real.sqrt ((H : ℝ) * lam₀) ≤ lam₀ ^ ((1 : ℝ) / 3) := by
    have hsq : (lam₀ ^ ((1 : ℝ) / 3)) ^ 2 = lam₀ ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0_pos.le]; norm_num
    rw [← Real.sqrt_sq (Real.rpow_nonneg hlam0_pos.le ((1 : ℝ) / 3)), hsq]
    exact Real.sqrt_le_sqrt hHlam_le
  have h4M : 4 / M ≤ 4 / (M₁ : ℝ) := by gcongr
  -- Split on H₀ ≤ N₂ - N₁ vs N₂ - N₁ < H₀
  have hinner : 2 / (H : ℝ) + 240 * Real.sqrt ((H : ℝ) * lam₀) +
      400 / (M * Real.sqrt ((H : ℝ) * lam₀)) + 4 / M ≤
      2 / (N₁ : ℝ) + 244 * lam₀ ^ ((1 : ℝ) / 3) +
        600 / ((M₁ : ℝ) * lam₀ ^ ((1 : ℝ) / 3)) +
        400 / ((M₁ : ℝ) * Real.sqrt ((N₁ : ℝ) * lam₀)) + 4 / (M₁ : ℝ) := by
    have hpos_terms : 0 ≤ 2 / (N₁ : ℝ) ∧ 0 ≤ 600 / ((M₁ : ℝ) * lam₀ ^ ((1 : ℝ) / 3)) ∧
        0 ≤ 400 / ((M₁ : ℝ) * Real.sqrt ((N₁ : ℝ) * lam₀)) ∧ 0 ≤ lam₀ ^ ((1 : ℝ) / 3) :=
      ⟨by positivity, by positivity, by positivity, by positivity⟩
    by_cases hcase : H₀ ≤ N₂ - N₁
    · have hHeq : H = H₀ := min_eq_right hcase
      have hH_ge_half : (1 / 2 : ℝ) * lam₀ ^ (-(1 : ℝ) / 3) ≤ (H : ℝ) := by
        rw [hHeq]
        have hlt : lam₀ ^ (-(1 : ℝ) / 3) < (H₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH0_ge1
        linarith
      have h2H : 2 / (H : ℝ) ≤ 4 * lam₀ ^ ((1 : ℝ) / 3) := by
        have hinv : (lam₀ ^ (-(1 : ℝ) / 3))⁻¹ = lam₀ ^ ((1 : ℝ) / 3) := by
          rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hlam0_pos.le, inv_inv]
        calc 2 / (H : ℝ) ≤ 2 / ((1 / 2 : ℝ) * lam₀ ^ (-(1 : ℝ) / 3)) := by gcongr
          _ = 4 * (lam₀ ^ (-(1 : ℝ) / 3))⁻¹ := by field_simp; ring
          _ = 4 * lam₀ ^ ((1 : ℝ) / 3) := by rw [hinv]
      have hsqrt_ge : (2 / 3 : ℝ) * lam₀ ^ ((1 : ℝ) / 3) ≤ Real.sqrt ((H : ℝ) * lam₀) := by
        have hHlam_ge : (1 / 2 : ℝ) * lam₀ ^ ((2 : ℝ) / 3) ≤ (H : ℝ) * lam₀ := by
          calc (1 / 2 : ℝ) * lam₀ ^ ((2 : ℝ) / 3)
              = (1 / 2 : ℝ) * lam₀ ^ (-(1 : ℝ) / 3) * lam₀ := by
                rw [mul_assoc, ← Real.rpow_add_one hlam0_pos.ne']; norm_num
            _ ≤ (H : ℝ) * lam₀ := mul_le_mul_of_nonneg_right hH_ge_half hlam0_pos.le
        have h49 : ((2 / 3 : ℝ) * lam₀ ^ ((1 : ℝ) / 3)) ^ 2 ≤ (H : ℝ) * lam₀ := by
          have hsq : (lam₀ ^ ((1 : ℝ) / 3)) ^ 2 = lam₀ ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0_pos.le]; norm_num
          rw [mul_pow, hsq]
          have hnn : 0 ≤ lam₀ ^ ((2 : ℝ) / 3) := by positivity
          linarith
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 / 3 : ℝ) * lam₀ ^ ((1 : ℝ) / 3))]
        exact Real.sqrt_le_sqrt h49
      have h400 : 400 / (M * Real.sqrt ((H : ℝ) * lam₀)) ≤ 600 / ((M₁ : ℝ) * lam₀ ^ ((1 : ℝ) / 3)) := by
        have hpos1 : 0 < (M₁ : ℝ) * ((2 / 3 : ℝ) * lam₀ ^ ((1 : ℝ) / 3)) := by positivity
        calc 400 / (M * Real.sqrt ((H : ℝ) * lam₀))
            ≤ 400 / ((M₁ : ℝ) * ((2 / 3 : ℝ) * lam₀ ^ ((1 : ℝ) / 3))) := by gcongr
          _ = 600 / ((M₁ : ℝ) * lam₀ ^ ((1 : ℝ) / 3)) := by field_simp; ring
      linarith
    · have hHeq : H = N₂ - N₁ := min_eq_left (by omega)
      have hH_ge_N1 : (N₁ : ℝ) ≤ (H : ℝ) := by rw [hHeq]; exact_mod_cast hN12
      have h2H : 2 / (H : ℝ) ≤ 2 / (N₁ : ℝ) := by gcongr
      have h400 : 400 / (M * Real.sqrt ((H : ℝ) * lam₀)) ≤
          400 / ((M₁ : ℝ) * Real.sqrt ((N₁ : ℝ) * lam₀)) := by
        have hpos1 : 0 < (M₁ : ℝ) * Real.sqrt ((N₁ : ℝ) * lam₀) := by positivity
        gcongr
      linarith
  have hMN_sq : (M * N) ^ 2 ≤ (9 * (M₁ : ℝ) * (N₁ : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hMN_le 2
  have hL4 : 0 ≤ L ^ 4 := by positivity
  have hrhs_nn : 0 ≤ 2 / (H : ℝ) + 240 * Real.sqrt ((H : ℝ) * lam₀) +
      400 / (M * Real.sqrt ((H : ℝ) * lam₀)) + 4 / M := by positivity
  calc ‖∑ m ∈ Finset.Ioc M₁ M₂, (g m : ℂ) *
        ∑ n ∈ Finset.Ioc N₁ N₂,
          (if X / 2 < n * m ∧ n * m ≤ X then (f n : ℂ) else 0) *
            e (α * ((n : ℝ) * (m : ℝ)) ^ c)‖ ^ 2
      ≤ L ^ 4 * (M * N) ^ 2 *
          (2 / (H : ℝ) + 240 * Real.sqrt ((H : ℝ) * lam₀) +
            400 / (M * Real.sqrt ((H : ℝ) * lam₀)) + 4 / M) := hbd
    _ ≤ L ^ 4 * (9 * (M₁ : ℝ) * (N₁ : ℝ)) ^ 2 *
          (2 / (N₁ : ℝ) + 244 * lam₀ ^ ((1 : ℝ) / 3) +
            600 / ((M₁ : ℝ) * lam₀ ^ ((1 : ℝ) / 3)) +
            400 / ((M₁ : ℝ) * Real.sqrt ((N₁ : ℝ) * lam₀)) + 4 / (M₁ : ℝ)) := by
        gcongr

/-! ### Helper: bounding log powers by small powers of X -/

lemma log_pow_le_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (k : ℕ) :
    (Real.log x) ^ k ≤ (1 / ε) ^ k * x ^ ((k : ℝ) * ε) := by
  have h1 : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hε
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  calc (Real.log x) ^ k ≤ (x ^ ε / ε) ^ k := pow_le_pow_left₀ hlog_nn h1 k
    _ = (1 / ε) ^ k * (x ^ ε) ^ k := by rw [div_eq_mul_inv, mul_pow, one_div]; ring
    _ = (1 / ε) ^ k * x ^ ((k : ℝ) * ε) := by
        rw [← Real.rpow_natCast (x ^ ε) k, ← Real.rpow_mul (by linarith), mul_comm ε (k : ℝ)]

/-! ### Dyadic block bound in the Vaughan minor-arc range -/

private lemma bilinear_five_terms_bound
    {X N₁ M₁ : ℕ} (hX : 10000 ≤ X) (hN1 : 1 ≤ N₁) (hM1 : 1 ≤ M₁)
    (hM1_ge : (X : ℝ) ^ ((1 : ℝ) / 2) / 16 ≤ (M₁ : ℝ))
    (hN1_ge : (X : ℝ) ^ ((1 : ℝ) / 3) / 16 ≤ (N₁ : ℝ))
    (hprod_lo : (X : ℝ) / 64 ≤ (M₁ : ℝ) * (N₁ : ℝ))
    (hprod_hi : (M₁ : ℝ) * (N₁ : ℝ) ≤ 12 * (X : ℝ))
    {c α : ℝ} (hc1 : 1 < c) (hc2 : c < (15 : ℝ) / 14)
    (hα_lo : (X : ℝ) ^ ((3 : ℝ) / 2 - 2 * c - 2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))) ≤ |α|)
    (hα_hi : |α| ≤ (X : ℝ) ^ (2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1))))) :
    let δ : ℝ := (1 / 10 : ℝ) * (1 / 14 - (c - 1))
    let C₀ : ℝ := c ^ 2 * (c - 1)
    let lam₀ : ℝ := |α| * c ^ 2 * (c - 1) * (N₁ : ℝ) ^ (c - 1) * (M₁ : ℝ) ^ (c - 2)
    2 / (N₁ : ℝ) + 244 * lam₀ ^ ((1 : ℝ) / 3) +
      600 / ((M₁ : ℝ) * lam₀ ^ ((1 : ℝ) / 3)) +
      400 / ((M₁ : ℝ) * Real.sqrt ((N₁ : ℝ) * lam₀)) + 4 / (M₁ : ℝ) ≤
      (25600 * (C₀ ^ ((1 : ℝ) / 3) + C₀ ^ (-(1 : ℝ) / 3) + C₀ ^ (-(1 : ℝ) / 2) + 1)) *
        (X : ℝ) ^ (-(2 * (c - 1) + 4 * δ)) := by
  intro δ C₀ lam₀
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hc2' : c < 2 := by linarith
  have hC0_pos : 0 < C₀ := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  set A : ℝ := |α| * (X : ℝ) ^ c
  have hA_lo : (X : ℝ) ^ ((3 : ℝ) / 2 - c - 2 * δ) ≤ A := by
    dsimp only [A]
    calc (X : ℝ) ^ ((3 : ℝ) / 2 - c - 2 * δ)
        = (X : ℝ) ^ ((3 : ℝ) / 2 - 2 * c - 2 * δ) * (X : ℝ) ^ c := by
          rw [← Real.rpow_add hXpos]; congr 1; ring
      _ ≤ |α| * (X : ℝ) ^ c := mul_le_mul_of_nonneg_right hα_lo (by positivity)
  have hlam0_eq : lam₀ = C₀ * |α| * ((M₁ : ℝ) * (N₁ : ℝ)) ^ (c - 1) / (M₁ : ℝ) := by
    dsimp only [lam₀, C₀]
    rw [Real.mul_rpow hM1_pos.le hN1_pos.le,
      show c - 2 = (c - 1) - 1 by ring, Real.rpow_sub hM1_pos, Real.rpow_one]
    field_simp
  have hlam0_hi : lam₀ ≤ 192 * C₀ * (X : ℝ) ^ (c - 3 / 2 + 2 * δ) := by
    rw [hlam0_eq]
    have hpow_hi : ((M₁ : ℝ) * (N₁ : ℝ)) ^ (c - 1) ≤ 12 * (X : ℝ) ^ (c - 1) := by
      have h12 : (12 : ℝ) ^ (c - 1) ≤ 12 := by
        calc (12 : ℝ) ^ (c - 1) ≤ (12 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 12 := Real.rpow_one 12
      calc ((M₁ : ℝ) * (N₁ : ℝ)) ^ (c - 1) ≤ (12 * (X : ℝ)) ^ (c - 1) :=
            Real.rpow_le_rpow (by positivity) hprod_hi (by linarith)
        _ = (12 : ℝ) ^ (c - 1) * (X : ℝ) ^ (c - 1) := Real.mul_rpow (by norm_num) hXpos.le
        _ ≤ 12 * (X : ℝ) ^ (c - 1) := mul_le_mul_of_nonneg_right h12 (by positivity)
    calc C₀ * |α| * ((M₁ : ℝ) * (N₁ : ℝ)) ^ (c - 1) / (M₁ : ℝ)
        ≤ C₀ * (X : ℝ) ^ (2 * δ) * (12 * (X : ℝ) ^ (c - 1)) / ((X : ℝ) ^ ((1 : ℝ) / 2) / 16) := by
          gcongr
      _ = 192 * C₀ * ((X : ℝ) ^ (2 * δ) * (X : ℝ) ^ (c - 1) / (X : ℝ) ^ ((1 : ℝ) / 2)) := by ring
      _ = 192 * C₀ * (X : ℝ) ^ (c - 3 / 2 + 2 * δ) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_sub hXpos]; congr 2; ring
  have hlam0_lo : (C₀ / 64) * (A / ((X : ℝ) * (M₁ : ℝ))) ≤ lam₀ := by
    rw [hlam0_eq]
    have hpow_lo : (1 / 64 : ℝ) * (X : ℝ) ^ (c - 1) ≤ ((M₁ : ℝ) * (N₁ : ℝ)) ^ (c - 1) := by
      have h64 : (1 / 64 : ℝ) ≤ (1 / 64 : ℝ) ^ (c - 1) := by
        calc (1 / 64 : ℝ) = (1 / 64 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 64 : ℝ) ^ (c - 1) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      calc (1 / 64 : ℝ) * (X : ℝ) ^ (c - 1)
          ≤ (1 / 64 : ℝ) ^ (c - 1) * (X : ℝ) ^ (c - 1) := mul_le_mul_of_nonneg_right h64 (by positivity)
        _ = ((1 / 64 : ℝ) * (X : ℝ)) ^ (c - 1) := (Real.mul_rpow (by norm_num) hXpos.le).symm
        _ ≤ ((M₁ : ℝ) * (N₁ : ℝ)) ^ (c - 1) := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have hA_eq : A / ((X : ℝ) * (M₁ : ℝ)) = |α| * (X : ℝ) ^ (c - 1) / (M₁ : ℝ) := by
      dsimp only [A]
      rw [Real.rpow_sub hXpos, Real.rpow_one]
      field_simp
    rw [hA_eq]
    calc (C₀ / 64) * (|α| * (X : ℝ) ^ (c - 1) / (M₁ : ℝ))
        = C₀ * |α| * ((1 / 64 : ℝ) * (X : ℝ) ^ (c - 1)) / (M₁ : ℝ) := by ring
      _ ≤ C₀ * |α| * ((M₁ : ℝ) * (N₁ : ℝ)) ^ (c - 1) / (M₁ : ℝ) := by gcongr
  set E_exp : ℝ := -(2 * (c - 1) + 4 * δ)
  have hexp_1 : -(1 : ℝ) / 3 ≤ E_exp := by dsimp only [E_exp, δ]; linarith
  have hexp_2 : (c - 3 / 2 + 2 * δ) / 3 ≤ E_exp := by dsimp only [E_exp, δ]; linarith
  have hexp_3 : -(3 / 2 - c - 2 * δ) / 3 ≤ E_exp := by dsimp only [E_exp, δ]; linarith
  have hexp_4 : -(3 / 2 - c - 2 * δ) / 2 ≤ E_exp := by dsimp only [E_exp, δ]; linarith
  have hexp_5 : -(1 : ℝ) / 2 ≤ E_exp := by dsimp only [E_exp, δ]; linarith
  have ht1 : 2 / (N₁ : ℝ) ≤ 32 * (X : ℝ) ^ E_exp := by
    calc 2 / (N₁ : ℝ) ≤ 2 / ((X : ℝ) ^ ((1 : ℝ) / 3) / 16) := by gcongr
      _ = 32 * ((X : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by field_simp; norm_num
      _ = 32 * (X : ℝ) ^ (-(1 : ℝ) / 3) := by
          rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hXpos.le]
      _ ≤ 32 * (X : ℝ) ^ E_exp := by gcongr
  have ht2 : 244 * lam₀ ^ ((1 : ℝ) / 3) ≤ 244 * 6 * C₀ ^ ((1 : ℝ) / 3) * (X : ℝ) ^ E_exp := by
    have h192 : (192 : ℝ) ^ ((1 : ℝ) / 3) ≤ 6 := by
      rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 3),
        ← Real.rpow_mul (by norm_num)]
      norm_num
    calc 244 * lam₀ ^ ((1 : ℝ) / 3)
        ≤ 244 * (192 * C₀ * (X : ℝ) ^ (c - 3 / 2 + 2 * δ)) ^ ((1 : ℝ) / 3) := by gcongr
      _ = 244 * ((192 : ℝ) ^ ((1 : ℝ) / 3) * C₀ ^ ((1 : ℝ) / 3) * ((X : ℝ) ^ (c - 3 / 2 + 2 * δ)) ^ ((1 : ℝ) / 3)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hC0_pos.le]
      _ ≤ 244 * (6 * C₀ ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((c - 3 / 2 + 2 * δ) / 3)) := by
          rw [← Real.rpow_mul hXpos.le, show (c - 3 / 2 + 2 * δ) * (1 / 3) = (c - 3 / 2 + 2 * δ) / 3 by ring]
          gcongr
      _ ≤ 244 * 6 * C₀ ^ ((1 : ℝ) / 3) * (X : ℝ) ^ E_exp := by
          have := Real.rpow_le_rpow_of_exponent_le hX1 hexp_2
          calc 244 * (6 * C₀ ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((c - 3 / 2 + 2 * δ) / 3))
              = 244 * 6 * C₀ ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((c - 3 / 2 + 2 * δ) / 3) := by ring
            _ ≤ 244 * 6 * C₀ ^ ((1 : ℝ) / 3) * (X : ℝ) ^ E_exp := by gcongr
  have ht3 : 600 / ((M₁ : ℝ) * lam₀ ^ ((1 : ℝ) / 3)) ≤
      600 * 32 * C₀ ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ E_exp := by
    have hMlam : (1 / 32 : ℝ) * C₀ ^ ((1 : ℝ) / 3) * A ^ ((1 : ℝ) / 3) ≤
        (M₁ : ℝ) * lam₀ ^ ((1 : ℝ) / 3) := by
      have hM2 : (X : ℝ) / 256 ≤ (M₁ : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hM1_ge 2
        rw [div_pow, ← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hXpos.le] at hsq
        norm_num at hsq; linarith
      have hcube : ((1 / 32 : ℝ) * C₀ ^ ((1 : ℝ) / 3) * A ^ ((1 : ℝ) / 3)) ^ 3 ≤
          ((M₁ : ℝ) * lam₀ ^ ((1 : ℝ) / 3)) ^ 3 := by
        have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA_lo
        have hlam0_pos : 0 < lam₀ := lt_of_lt_of_le (by positivity) hlam0_lo
        have hc3 : (C₀ ^ ((1 : ℝ) / 3)) ^ 3 = C₀ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hC0_pos.le]; norm_num
        have hA3 : (A ^ ((1 : ℝ) / 3)) ^ 3 = A := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]; norm_num
        have hl3 : (lam₀ ^ ((1 : ℝ) / 3)) ^ 3 = lam₀ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0_pos.le]; norm_num
        rw [mul_pow, mul_pow, mul_pow, hc3, hA3, hl3]
        have h1 : (M₁ : ℝ) ^ 3 * ((C₀ / 64) * (A / ((X : ℝ) * (M₁ : ℝ)))) =
            (M₁ : ℝ) ^ 2 / (X : ℝ) * (C₀ * A / 64) := by field_simp
        have h2 : (1 / 256 : ℝ) ≤ (M₁ : ℝ) ^ 2 / (X : ℝ) := by
          rw [le_div_iff₀ hXpos]; linarith
        have h3 : (1 / 32 : ℝ) ^ 3 * C₀ * A ≤ (M₁ : ℝ) ^ 2 / (X : ℝ) * (C₀ * A / 64) := by
          have hCA_nn : 0 ≤ C₀ * A := by positivity
          have h4c : (1 / 32 : ℝ) ^ 3 ≤ (1 / 256 : ℝ) * (1 / 64) := by norm_num
          have h4 : (1 / 32 : ℝ) ^ 3 * (C₀ * A) ≤ (1 / 256 : ℝ) * (C₀ * A / 64) := by
            have := mul_le_mul_of_nonneg_right h4c hCA_nn; linarith
          have h5 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ C₀ * A / 64)
          linarith
        have h6 := mul_le_mul_of_nonneg_left hlam0_lo (by positivity : 0 ≤ (M₁ : ℝ) ^ 3)
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hcube
    have hA_pow : (X : ℝ) ^ ((3 / 2 - c - 2 * δ) / 3) ≤ A ^ ((1 : ℝ) / 3) := by
      calc (X : ℝ) ^ ((3 / 2 - c - 2 * δ) / 3)
          = ((X : ℝ) ^ ((3 : ℝ) / 2 - c - 2 * δ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_mul hXpos.le]; congr 1; ring
        _ ≤ A ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hA_lo (by norm_num)
    have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA_lo
    calc 600 / ((M₁ : ℝ) * lam₀ ^ ((1 : ℝ) / 3))
        ≤ 600 / ((1 / 32 : ℝ) * C₀ ^ ((1 : ℝ) / 3) * A ^ ((1 : ℝ) / 3)) := by gcongr
      _ ≤ 600 / ((1 / 32 : ℝ) * C₀ ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((3 / 2 - c - 2 * δ) / 3)) := by gcongr
      _ = 600 * 32 * (C₀ ^ ((1 : ℝ) / 3))⁻¹ * ((X : ℝ) ^ ((3 / 2 - c - 2 * δ) / 3))⁻¹ := by field_simp
      _ = 600 * 32 * C₀ ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ (-(3 / 2 - c - 2 * δ) / 3) := by
          rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hC0_pos.le,
            show -(3 / 2 - c - 2 * δ) / 3 = -((3 / 2 - c - 2 * δ) / 3) by ring, Real.rpow_neg hXpos.le]
      _ ≤ 600 * 32 * C₀ ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ E_exp := by gcongr
  have ht4 : 400 / ((M₁ : ℝ) * Real.sqrt ((N₁ : ℝ) * lam₀)) ≤
      400 * 64 * C₀ ^ (-(1 : ℝ) / 2) * (X : ℝ) ^ E_exp := by
    have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA_lo
    have hsq_ge : (1 / 64 : ℝ) * C₀ ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 2) ≤
        (M₁ : ℝ) * Real.sqrt ((N₁ : ℝ) * lam₀) := by
      have hsq : ((1 / 64 : ℝ) * C₀ ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 2)) ^ 2 ≤
          ((M₁ : ℝ) * Real.sqrt ((N₁ : ℝ) * lam₀)) ^ 2 := by
        have hlam0_pos : 0 < lam₀ := lt_of_lt_of_le (by positivity) hlam0_lo
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          ← Real.rpow_natCast (C₀ ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hC0_pos.le,
          ← Real.rpow_natCast (A ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hA_pos.le]
        norm_num
        have h1 : (M₁ : ℝ) ^ 2 * ((N₁ : ℝ) * ((C₀ / 64) * (A / ((X : ℝ) * (M₁ : ℝ))))) =
            ((M₁ : ℝ) * (N₁ : ℝ) / (X : ℝ)) * (C₀ * A / 64) := by field_simp
        have h2 : (1 / 64 : ℝ) ≤ (M₁ : ℝ) * (N₁ : ℝ) / (X : ℝ) := by
          rw [le_div_iff₀ hXpos]; linarith
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ C₀ * A / 64)
        have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlam0_lo hN1_pos.le) (sq_nonneg (M₁ : ℝ))
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
    have hA_pow : (X : ℝ) ^ ((3 / 2 - c - 2 * δ) / 2) ≤ A ^ ((1 : ℝ) / 2) := by
      calc (X : ℝ) ^ ((3 / 2 - c - 2 * δ) / 2)
          = ((X : ℝ) ^ ((3 : ℝ) / 2 - c - 2 * δ)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_mul hXpos.le]; congr 1; ring
        _ ≤ A ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hA_lo (by norm_num)
    calc 400 / ((M₁ : ℝ) * Real.sqrt ((N₁ : ℝ) * lam₀))
        ≤ 400 / ((1 / 64 : ℝ) * C₀ ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 2)) := by gcongr
      _ ≤ 400 / ((1 / 64 : ℝ) * C₀ ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((3 / 2 - c - 2 * δ) / 2)) := by gcongr
      _ = 400 * 64 * (C₀ ^ ((1 : ℝ) / 2))⁻¹ * ((X : ℝ) ^ ((3 / 2 - c - 2 * δ) / 2))⁻¹ := by field_simp
      _ = 400 * 64 * C₀ ^ (-(1 : ℝ) / 2) * (X : ℝ) ^ (-(3 / 2 - c - 2 * δ) / 2) := by
          rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hC0_pos.le,
            show -(3 / 2 - c - 2 * δ) / 2 = -((3 / 2 - c - 2 * δ) / 2) by ring, Real.rpow_neg hXpos.le]
      _ ≤ 400 * 64 * C₀ ^ (-(1 : ℝ) / 2) * (X : ℝ) ^ E_exp := by gcongr
  have ht5 : 4 / (M₁ : ℝ) ≤ 64 * (X : ℝ) ^ E_exp := by
    calc 4 / (M₁ : ℝ) ≤ 4 / ((X : ℝ) ^ ((1 : ℝ) / 2) / 16) := by gcongr
      _ = 64 * ((X : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by field_simp; norm_num
      _ = 64 * (X : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hXpos.le]
      _ ≤ 64 * (X : ℝ) ^ E_exp := by gcongr
  have hpos_C1 : 0 ≤ C₀ ^ ((1 : ℝ) / 3) := by positivity
  have hpos_C2 : 0 ≤ C₀ ^ (-(1 : ℝ) / 3) := by positivity
  have hpos_C3 : 0 ≤ C₀ ^ (-(1 : ℝ) / 2) := by positivity
  have hpos_X : 0 ≤ (X : ℝ) ^ E_exp := by positivity
  have h1 : 32 + 244 * 6 * C₀ ^ ((1 : ℝ) / 3) + 600 * 32 * C₀ ^ (-(1 : ℝ) / 3) +
      400 * 64 * C₀ ^ (-(1 : ℝ) / 2) + 64 ≤
      25600 * (C₀ ^ ((1 : ℝ) / 3) + C₀ ^ (-(1 : ℝ) / 3) + C₀ ^ (-(1 : ℝ) / 2) + 1) := by
    linarith only [hpos_C1, hpos_C2, hpos_C3]
  have h2 := mul_le_mul_of_nonneg_right h1 hpos_X
  linarith only [ht1, ht2, ht3, ht4, ht5, h2]

lemma bilinear_block_vaughan_bound
    {X N₁ N₂ M₁ M₂ : ℕ}
    (hX : 10000 ≤ X)
    (hN1 : 1 ≤ N₁) (hN12 : N₁ ≤ N₂ - N₁) (hN2 : N₂ ≤ 4 * N₁)
    (hM1 : 1 ≤ M₁) (hM12 : M₁ ≤ M₂ - M₁) (hM2 : M₂ ≤ 4 * M₁)
    (hM1_ge : (X : ℝ) ^ ((1 : ℝ) / 2) / 16 ≤ (M₁ : ℝ))
    (hN1_ge : (X : ℝ) ^ ((1 : ℝ) / 3) / 16 ≤ (N₁ : ℝ))
    (hprod_lo : (X : ℝ) / 64 ≤ (M₁ : ℝ) * (N₁ : ℝ))
    (hprod_hi : (M₁ : ℝ) * (N₁ : ℝ) ≤ 12 * (X : ℝ))
    (f g : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ n, |f n| ≤ L) (hg : ∀ m, |g m| ≤ L)
    {c α : ℝ} (hc1 : 1 < c) (hc2 : c < (15 : ℝ) / 14)
    (hα_lo : (X : ℝ) ^ ((3 : ℝ) / 2 - 2 * c - 2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))) ≤ |α|)
    (hα_hi : |α| ≤ (X : ℝ) ^ (2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))))
    (hlam_le1 : |α| * c ^ 2 * (c - 1) * (N₁ : ℝ) ^ (c - 1) * (M₁ : ℝ) ^ (c - 2) ≤ 1) :
    let δ : ℝ := (1 / 10 : ℝ) * (1 / 14 - (c - 1))
    let C_c : ℝ := 300000000 * ((c ^ 2 * (c - 1)) ^ ((1 : ℝ) / 3) +
        (c ^ 2 * (c - 1)) ^ (-(1 : ℝ) / 3) + (c ^ 2 * (c - 1)) ^ (-(1 : ℝ) / 2) + 1)
    ‖∑ m ∈ Finset.Ioc M₁ M₂, (g m : ℂ) *
      ∑ n ∈ Finset.Ioc N₁ N₂,
        (if X / 2 < n * m ∧ n * m ≤ X then (f n : ℂ) else 0) *
          e (α * ((n : ℝ) * (m : ℝ)) ^ c)‖ ^ 2 ≤
      C_c * L ^ 4 * (X : ℝ) ^ (2 * (2 - c - 2 * δ)) := by
  intro δ C_c
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hc2' : c < 2 := by linarith
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hα_lo
    linarith [Real.rpow_pos_of_pos hXpos ((3 : ℝ) / 2 - 2 * c - 2 * δ)]
  have hopt := bilinear_block_opt_bound (X := X) hN1 hN12 hN2 hM1 hM12 hM2 f g L hL hf hg hc1 hc2' hα_ne hlam_le1
  have hsum5 := bilinear_five_terms_bound hX hN1 hM1 hM1_ge hN1_ge hprod_lo hprod_hi hc1 hc2 hα_lo hα_hi
  set C₀ : ℝ := c ^ 2 * (c - 1)
  have hC0_pos : 0 < C₀ := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hMN2 : (9 * (M₁ : ℝ) * (N₁ : ℝ)) ^ 2 ≤ 11664 * (X : ℝ) ^ 2 := by
    have h1 : 9 * (M₁ : ℝ) * (N₁ : ℝ) ≤ 108 * (X : ℝ) := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith [show (108 * (X : ℝ)) ^ 2 = 11664 * (X : ℝ) ^ 2 by ring]
  have hpow_comb : (X : ℝ) ^ 2 * (X : ℝ) ^ (-(2 * (c - 1) + 4 * δ)) = (X : ℝ) ^ (2 * (2 - c - 2 * δ)) := by
    rw [← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_add hXpos]
    congr 1; push_cast; ring
  calc ‖∑ m ∈ Finset.Ioc M₁ M₂, (g m : ℂ) *
        ∑ n ∈ Finset.Ioc N₁ N₂,
          (if X / 2 < n * m ∧ n * m ≤ X then (f n : ℂ) else 0) *
            e (α * ((n : ℝ) * (m : ℝ)) ^ c)‖ ^ 2
      ≤ L ^ 4 * (9 * (M₁ : ℝ) * (N₁ : ℝ)) ^ 2 *
          (2 / (N₁ : ℝ) + 244 * (|α| * c ^ 2 * (c - 1) * (N₁ : ℝ) ^ (c - 1) * (M₁ : ℝ) ^ (c - 2)) ^ ((1 : ℝ) / 3) +
            600 / ((M₁ : ℝ) * (|α| * c ^ 2 * (c - 1) * (N₁ : ℝ) ^ (c - 1) * (M₁ : ℝ) ^ (c - 2)) ^ ((1 : ℝ) / 3)) +
            400 / ((M₁ : ℝ) * Real.sqrt ((N₁ : ℝ) * (|α| * c ^ 2 * (c - 1) * (N₁ : ℝ) ^ (c - 1) * (M₁ : ℝ) ^ (c - 2)))) +
            4 / (M₁ : ℝ)) := hopt
    _ ≤ L ^ 4 * (11664 * (X : ℝ) ^ 2) *
          ((25600 * (C₀ ^ ((1 : ℝ) / 3) + C₀ ^ (-(1 : ℝ) / 3) + C₀ ^ (-(1 : ℝ) / 2) + 1)) *
            (X : ℝ) ^ (-(2 * (c - 1) + 4 * δ))) := by gcongr
    _ ≤ C_c * L ^ 4 * (X : ℝ) ^ (2 * (2 - c - 2 * δ)) := by
        rw [← hpow_comb]
        dsimp only [C_c]
        have hnn : 0 ≤ L ^ 4 * ((X : ℝ) ^ 2 * (X : ℝ) ^ (-(2 * (c - 1) + 4 * δ))) := by positivity
        have hC_nn : 0 ≤ C₀ ^ ((1 : ℝ) / 3) + C₀ ^ (-(1 : ℝ) / 3) + C₀ ^ (-(1 : ℝ) / 2) + 1 := by positivity
        have hconst : (11664 * 25600 : ℝ) ≤ 300000000 := by norm_num
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hC_nn) hnn
        linarith only [h1]

lemma typeII_dyadic_block_bound
    {X D : ℕ} (hX : 10000 ≤ X)
    (hD_lo : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3)) ≤ D)
    (hD_hi : D ≤ X / Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3)))
    (f g : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ n, |f n| ≤ L) (hg : ∀ m, |g m| ≤ L)
    {c α : ℝ} (hc1 : 1 < c) (hc2 : c < (15 : ℝ) / 14)
    (hα_lo : (X : ℝ) ^ ((3 : ℝ) / 2 - 2 * c - 2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))) ≤ |α|)
    (hα_hi : |α| ≤ (X : ℝ) ^ (2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))))
    (hX_lam : 192 * (c ^ 2 * (c - 1)) * (X : ℝ) ^ (c - 3 / 2 + 2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))) ≤ 1) :
    let δ : ℝ := (1 / 10 : ℝ) * (1 / 14 - (c - 1))
    let C_c : ℝ := 300000000 * ((c ^ 2 * (c - 1)) ^ ((1 : ℝ) / 3) +
        (c ^ 2 * (c - 1)) ^ (-(1 : ℝ) / 3) + (c ^ 2 * (c - 1)) ^ (-(1 : ℝ) / 2) + 1)
    ‖∑ d ∈ Finset.Ioc D (2 * D), (f d : ℂ) *
      ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (g m : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c)‖ ≤
      2 * Real.sqrt C_c * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ) := by
  intro δ C_c
  set U := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3))
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX13_ge : (21 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (21 : ℝ) ^ 3 ≤ (X : ℝ) := by
      have : (21 : ℝ) ^ 3 = 9261 := by norm_num
      have hX' : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
    rw [← Real.rpow_natCast (21 : ℝ) 3, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2; exact h2
  have hU_ge21 : 21 ≤ U := Nat.le_floor hX13_ge
  have hU_le : (U : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hU_ge_half : (X : ℝ) ^ ((1 : ℝ) / 3) / 2 ≤ (U : ℝ) := by
    have hlt : (X : ℝ) ^ ((1 : ℝ) / 3) < (U : ℝ) + 1 := Nat.lt_floor_add_one _
    have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by omega : 1 ≤ U)
    linarith
  have hD_pos : 1 ≤ D := by omega
  set M₀ := X / (4 * D)
  have hDU_le : D * U ≤ X := by
    calc D * U ≤ (X / U) * U := Nat.mul_le_mul_right U hD_hi
      _ ≤ X := Nat.div_mul_le_self X U
  have hM0_ge_U4 : U / 4 ≤ M₀ := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 4 * D)]
    have h1 : (U / 4) * 4 ≤ U := Nat.div_mul_le_self U 4
    nlinarith
  have hM0_ge5 : 5 ≤ M₀ := by omega
  have hM0_lo : (X : ℝ) / (8 * (D : ℝ)) ≤ (M₀ : ℝ) := by
    have hlt : X < M₀ * (4 * D) + 4 * D := Nat.lt_div_mul_add (a := X) (by omega : 0 < 4 * D)
    have hle : X ≤ 8 * D * M₀ := by nlinarith
    have hle_r : (X : ℝ) ≤ 8 * (D : ℝ) * (M₀ : ℝ) := by exact_mod_cast hle
    rw [div_le_iff₀ (by positivity)]; linarith
  have hM0_hi : (M₀ : ℝ) ≤ (X : ℝ) / (4 * (D : ℝ)) := by
    have hle : M₀ * (4 * D) ≤ X := Nat.div_mul_le_self X (4 * D)
    have hle_r : (M₀ : ℝ) * (4 * (D : ℝ)) ≤ (X : ℝ) := by exact_mod_cast hle
    rw [le_div_iff₀ (by positivity)]; linarith
  have hXD_le : X / D ≤ 6 * M₀ := by
    have hlt : X < M₀ * (4 * D) + 4 * D := Nat.lt_div_mul_add (a := X) (by omega : 0 < 4 * D)
    have hle : (X / D) * D ≤ X := Nat.div_mul_le_self X D
    nlinarith
  -- Rewrite double sum over d ∈ Ioc D (2*D), m ∈ Ioc (X/(2*d)) (X/d) as sum over m ∈ Ioc M₀ (6*M₀)
  have hrew : ∑ d ∈ Finset.Ioc D (2 * D), (f d : ℂ) *
      ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (g m : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c) =
      ∑ m ∈ Finset.Ioc M₀ (6 * M₀), (g m : ℂ) *
        ∑ d ∈ Finset.Ioc D (2 * D),
          (if X / 2 < d * m ∧ d * m ≤ X then (f d : ℂ) else 0) * e (α * ((d : ℝ) * (m : ℝ)) ^ c) := by
    have h1 : ∀ d ∈ Finset.Ioc D (2 * D),
        (f d : ℂ) * ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (g m : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c) =
        ∑ m ∈ Finset.Ioc M₀ (6 * M₀),
          (g m : ℂ) * ((if X / 2 < d * m ∧ d * m ≤ X then (f d : ℂ) else 0) * e (α * ((d : ℝ) * (m : ℝ)) ^ c)) := by
      intro d hd
      rw [Finset.mem_Ioc] at hd
      rw [Finset.mul_sum]
      have hsub : Finset.Ioc (X / (2 * d)) (X / d) ⊆ Finset.Ioc M₀ (6 * M₀) := by
        intro m hm
        rw [Finset.mem_Ioc] at hm ⊢
        refine ⟨?_, ?_⟩
        · have : M₀ ≤ X / (2 * d) := Nat.div_le_div_left (by omega) (by omega)
          omega
        · have : X / d ≤ X / D := Nat.div_le_div_left hd.1.le (by omega)
          omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Ioc] at hm
        have hcond : X / 2 < d * m ∧ d * m ≤ X := by
          refine ⟨?_, ?_⟩
          · rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * d)] at hm
            have : m * (2 * d) = 2 * (d * m) := by ring
            omega
          · rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hm.2
        simp only [hcond, and_self, ↓reduceIte, Nat.cast_mul]; ring
      · intro m _ hnot
        have hnc : ¬(X / 2 < d * m ∧ d * m ≤ X) := by
          intro hc; apply hnot
          rw [Finset.mem_Ioc]
          refine ⟨?_, ?_⟩
          · rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * d)]
            have : m * (2 * d) = 2 * (d * m) := by ring
            omega
          · exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by rw [mul_comm]; exact hc.2)
        simp only [hnc, ↓reduceIte, zero_mul, mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
  -- Split Ioc M₀ (6*M₀) into Ioc M₀ (3*M₀) and Ioc (3*M₀) (6*M₀)
  have hsplit : Finset.Ioc M₀ (6 * M₀) = Finset.Ioc M₀ (3 * M₀) ∪ Finset.Ioc (3 * M₀) (6 * M₀) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ioc M₀ (3 * M₀)) (Finset.Ioc (3 * M₀) (6 * M₀)) := by
    rw [Finset.disjoint_left]; intro m h1 h2; rw [Finset.mem_Ioc] at h1 h2; omega
  rw [hrew, hsplit, Finset.sum_union hdisj]
  -- Helper to bound either sub-block (M₁, M₂) with M₀ ≤ M₁ ≤ 3*M₀, M₁ ≤ M₂ - M₁, M₂ ≤ 4*M₁
  have hsub_bd : ∀ M₁ M₂ : ℕ, M₀ ≤ M₁ → M₁ ≤ 3 * M₀ → M₁ ≤ M₂ - M₁ → M₂ ≤ 4 * M₁ →
      ‖∑ m ∈ Finset.Ioc M₁ M₂, (g m : ℂ) *
        ∑ d ∈ Finset.Ioc D (2 * D),
          (if X / 2 < d * m ∧ d * m ≤ X then (f d : ℂ) else 0) * e (α * ((d : ℝ) * (m : ℝ)) ^ c)‖ ≤
        Real.sqrt C_c * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ) := by
    intro M₁ M₂ hM1_lo hM1_hi hM12 hM2
    have hM1_pos : 1 ≤ M₁ := by omega
    have hprod_lo : (X : ℝ) / 64 ≤ (M₁ : ℝ) * (D : ℝ) := by
      have h1 : (X : ℝ) / 8 ≤ (M₀ : ℝ) * (D : ℝ) := by
        have := mul_le_mul_of_nonneg_right hM0_lo (Nat.cast_nonneg D)
        have hD_ne : (D : ℝ) ≠ 0 := by positivity
        field_simp at this ⊢; linarith
      have h2 : (M₀ : ℝ) * (D : ℝ) ≤ (M₁ : ℝ) * (D : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hM1_lo) (Nat.cast_nonneg D)
      linarith
    have hprod_hi : (M₁ : ℝ) * (D : ℝ) ≤ 12 * (X : ℝ) := by
      have h1 : (M₁ : ℝ) ≤ 3 * (M₀ : ℝ) := by exact_mod_cast hM1_hi
      have h2 : (M₀ : ℝ) * (D : ℝ) ≤ (X : ℝ) / 4 := by
        have := mul_le_mul_of_nonneg_right hM0_hi (Nat.cast_nonneg D)
        have hD_ne : (D : ℝ) ≠ 0 := by positivity
        field_simp at this ⊢; linarith
      nlinarith
    have hC_nn : 0 ≤ C_c := by
      dsimp only [C_c]
      have : 0 < c ^ 2 * (c - 1) := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
      positivity
    -- Helper to check lam₀ ≤ 1 from hX_lam
    have hcheck_lam : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
        (X : ℝ) ^ ((1 : ℝ) / 2) / 16 ≤ (b : ℝ) → (b : ℝ) * (a : ℝ) ≤ 12 * (X : ℝ) →
        |α| * c ^ 2 * (c - 1) * (a : ℝ) ^ (c - 1) * (b : ℝ) ^ (c - 2) ≤ 1 := by
      intro a b ha hb hb_ge hab_hi
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hC0_pos : 0 < c ^ 2 * (c - 1) := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
      have heq : |α| * c ^ 2 * (c - 1) * (a : ℝ) ^ (c - 1) * (b : ℝ) ^ (c - 2) =
          (c ^ 2 * (c - 1)) * |α| * ((b : ℝ) * (a : ℝ)) ^ (c - 1) / (b : ℝ) := by
        rw [Real.mul_rpow hb_pos.le ha_pos.le,
          show c - 2 = (c - 1) - 1 by ring, Real.rpow_sub hb_pos, Real.rpow_one]
        field_simp
      rw [heq]
      have hpow_hi : ((b : ℝ) * (a : ℝ)) ^ (c - 1) ≤ 12 * (X : ℝ) ^ (c - 1) := by
        have h12 : (12 : ℝ) ^ (c - 1) ≤ 12 := by
          calc (12 : ℝ) ^ (c - 1) ≤ (12 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 12 := Real.rpow_one 12
        calc ((b : ℝ) * (a : ℝ)) ^ (c - 1) ≤ (12 * (X : ℝ)) ^ (c - 1) :=
              Real.rpow_le_rpow (by positivity) hab_hi (by linarith)
          _ = (12 : ℝ) ^ (c - 1) * (X : ℝ) ^ (c - 1) := Real.mul_rpow (by norm_num) hXpos.le
          _ ≤ 12 * (X : ℝ) ^ (c - 1) := mul_le_mul_of_nonneg_right h12 (by positivity)
      calc (c ^ 2 * (c - 1)) * |α| * ((b : ℝ) * (a : ℝ)) ^ (c - 1) / (b : ℝ)
          ≤ (c ^ 2 * (c - 1)) * (X : ℝ) ^ (2 * δ) * (12 * (X : ℝ) ^ (c - 1)) / ((X : ℝ) ^ ((1 : ℝ) / 2) / 16) := by
            gcongr
        _ = 192 * (c ^ 2 * (c - 1)) * ((X : ℝ) ^ (2 * δ) * (X : ℝ) ^ (c - 1) / (X : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ = 192 * (c ^ 2 * (c - 1)) * (X : ℝ) ^ (c - 3 / 2 + 2 * δ) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_sub hXpos]; congr 2; ring
        _ ≤ 1 := hX_lam
    have hsq_to_norm : ∀ S : ℂ, ‖S‖ ^ 2 ≤ C_c * L ^ 4 * (X : ℝ) ^ (2 * (2 - c - 2 * δ)) →
        ‖S‖ ≤ Real.sqrt C_c * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ) := by
      intro S hsq
      have hrhs_sq : (Real.sqrt C_c * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ)) ^ 2 =
          C_c * L ^ 4 * (X : ℝ) ^ (2 * (2 - c - 2 * δ)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC_nn,
          ← Real.rpow_natCast ((X : ℝ) ^ (2 - c - 2 * δ)) 2, ← Real.rpow_mul hXpos.le]
        push_cast; ring
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) (by rw [hrhs_sq]; exact hsq)
    by_cases hD_le : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2)
    · -- D is short, M₁ is long
      have hM1_ge : (X : ℝ) ^ ((1 : ℝ) / 2) / 16 ≤ (M₁ : ℝ) := by
        have h1 : (X : ℝ) ^ ((1 : ℝ) / 2) / 8 ≤ (X : ℝ) / (8 * (D : ℝ)) := by
          have hsq : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) := by
            rw [← Real.rpow_add hXpos]; norm_num
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [Real.rpow_pos_of_pos hXpos ((1 : ℝ) / 2)]
        have h2 : (M₀ : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM1_lo
        linarith [Real.rpow_pos_of_pos hXpos ((1 : ℝ) / 2)]
      have hD_ge : (X : ℝ) ^ ((1 : ℝ) / 3) / 16 ≤ (D : ℝ) := by
        have h1 : (U : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_lo
        linarith [Real.rpow_pos_of_pos hXpos ((1 : ℝ) / 3)]
      have hlam1 := hcheck_lam D M₁ hD_pos hM1_pos hM1_ge hprod_hi
      have hsq := bilinear_block_vaughan_bound (X := X) (N₁ := D) (N₂ := 2 * D) hX hD_pos (by omega) (by omega)
        hM1_pos hM12 hM2 hM1_ge hD_ge hprod_lo hprod_hi f g L hL hf hg hc1 hc2 hα_lo hα_hi hlam1
      exact hsq_to_norm _ hsq
    · -- D is long, M₁ is short: swap the two sums!
      have hD_ge : (X : ℝ) ^ ((1 : ℝ) / 2) / 16 ≤ (D : ℝ) := by
        have := not_le.mp hD_le
        linarith [Real.rpow_pos_of_pos hXpos ((1 : ℝ) / 2)]
      have hM1_ge : (X : ℝ) ^ ((1 : ℝ) / 3) / 16 ≤ (M₁ : ℝ) := by
        have h1 : (U : ℝ) / 8 ≤ (M₀ : ℝ) := by
          have hlt := Nat.lt_div_mul_add (a := U) (by norm_num : 0 < 4)
          have hle : U ≤ 8 * (U / 4) := by omega
          have hle2 : (U : ℝ) ≤ 8 * (M₀ : ℝ) := by exact_mod_cast (by omega : U ≤ 8 * M₀)
          linarith
        have h2 : (M₀ : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM1_lo
        linarith
      have hswap : ∑ m ∈ Finset.Ioc M₁ M₂, (g m : ℂ) *
          ∑ d ∈ Finset.Ioc D (2 * D),
            (if X / 2 < d * m ∧ d * m ≤ X then (f d : ℂ) else 0) * e (α * ((d : ℝ) * (m : ℝ)) ^ c) =
          ∑ d ∈ Finset.Ioc D (2 * D), (f d : ℂ) *
            ∑ m ∈ Finset.Ioc M₁ M₂,
              (if X / 2 < m * d ∧ m * d ≤ X then (g m : ℂ) else 0) * e (α * ((m : ℝ) * (d : ℝ)) ^ c) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => ?_
        rw [Nat.mul_comm d m, mul_comm (d : ℝ) (m : ℝ)]
        split_ifs <;> ring
      rw [hswap]
      have hprod_lo' : (X : ℝ) / 64 ≤ (D : ℝ) * (M₁ : ℝ) := by linarith
      have hprod_hi' : (D : ℝ) * (M₁ : ℝ) ≤ 12 * (X : ℝ) := by linarith
      have hlam1 := hcheck_lam M₁ D hM1_pos hD_pos hD_ge hprod_hi'
      have hsq := bilinear_block_vaughan_bound (X := X) (M₁ := D) (M₂ := 2 * D) hX hM1_pos hM12 hM2
        hD_pos (by omega) (by omega) hD_ge hM1_ge hprod_lo' hprod_hi' g f L hL hg hf hc1 hc2 hα_lo hα_hi hlam1
      exact hsq_to_norm _ hsq
  have hb1 := hsub_bd M₀ (3 * M₀) le_rfl (by omega) (by omega) (by omega)
  have hb2 := hsub_bd (3 * M₀) (6 * M₀) (by omega) le_rfl (by omega) (by omega)
  calc ‖(∑ m ∈ Finset.Ioc M₀ (3 * M₀), (g m : ℂ) *
          ∑ d ∈ Finset.Ioc D (2 * D),
            (if X / 2 < d * m ∧ d * m ≤ X then (f d : ℂ) else 0) * e (α * ((d : ℝ) * (m : ℝ)) ^ c)) +
        (∑ m ∈ Finset.Ioc (3 * M₀) (6 * M₀), (g m : ℂ) *
          ∑ d ∈ Finset.Ioc D (2 * D),
            (if X / 2 < d * m ∧ d * m ≤ X then (f d : ℂ) else 0) * e (α * ((d : ℝ) * (m : ℝ)) ^ c))‖
      ≤ ‖∑ m ∈ Finset.Ioc M₀ (3 * M₀), (g m : ℂ) *
          ∑ d ∈ Finset.Ioc D (2 * D),
            (if X / 2 < d * m ∧ d * m ≤ X then (f d : ℂ) else 0) * e (α * ((d : ℝ) * (m : ℝ)) ^ c)‖ +
        ‖∑ m ∈ Finset.Ioc (3 * M₀) (6 * M₀), (g m : ℂ) *
          ∑ d ∈ Finset.Ioc D (2 * D),
            (if X / 2 < d * m ∧ d * m ≤ X then (f d : ℂ) else 0) * e (α * ((d : ℝ) * (m : ℝ)) ^ c)‖ :=
        norm_add_le _ _
    _ ≤ 2 * Real.sqrt C_c * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ) := by linarith

lemma typeII_full_bound
    {X D_max : ℕ} (hX : 10000 ≤ X)
    (hDmax : D_max ≤ X / Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3)))
    (f g : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ n, |f n| ≤ L) (hg : ∀ m, |g m| ≤ L)
    {c α : ℝ} (hc1 : 1 < c) (hc2 : c < (15 : ℝ) / 14)
    (hα_lo : (X : ℝ) ^ ((3 : ℝ) / 2 - 2 * c - 2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))) ≤ |α|)
    (hα_hi : |α| ≤ (X : ℝ) ^ (2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))))
    (hX_lam : 192 * (c ^ 2 * (c - 1)) * (X : ℝ) ^ (c - 3 / 2 + 2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))) ≤ 1) :
    let U := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3))
    let δ : ℝ := (1 / 10 : ℝ) * (1 / 14 - (c - 1))
    let C_c : ℝ := 300000000 * ((c ^ 2 * (c - 1)) ^ ((1 : ℝ) / 3) +
        (c ^ 2 * (c - 1)) ^ (-(1 : ℝ) / 3) + (c ^ 2 * (c - 1)) ^ (-(1 : ℝ) / 2) + 1)
    ‖∑ d ∈ Finset.Ioc U D_max, (f d : ℂ) *
      ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (g m : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c)‖ ≤
      (4 * Real.log (X : ℝ) + 4) * Real.sqrt C_c * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ) := by
  intro U δ C_c
  by_cases hUD : D_max ≤ U
  · have hempty : Finset.Ioc U D_max = ∅ := Finset.Ioc_eq_empty (not_lt.mpr hUD)
    rw [hempty, Finset.sum_empty, norm_zero]
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
    positivity
  · push Not at hUD
    have hU_ge1 : 1 ≤ U := by
      have h1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      exact Nat.le_floor h1
    let f' : ℕ → ℝ := fun d => if d ≤ D_max then f d else 0
    have hf' : ∀ n, |f' n| ≤ L := by
      intro n; dsimp only [f']; split_ifs
      · exact hf n
      · simp [hL]
    set K := Nat.log 2 (D_max / U) + 1
    have hUK_ge : D_max ≤ U * 2 ^ K := by
      have hlt : D_max / U < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (D_max / U)
      have h1 : D_max < (D_max / U + 1) * U := by
        have := Nat.lt_div_mul_add (a := D_max) (by omega : 0 < U); linarith
      nlinarith
    -- Decompose Ioc U (U * 2^K) into K dyadic blocks Ioc (U * 2^k) (U * 2^(k+1))
    have hdecomp : ∀ (m : ℕ) (h : ℕ → ℂ),
        ∑ d ∈ Finset.Ioc U (U * 2 ^ m), h d =
          ∑ k ∈ Finset.range m, ∑ d ∈ Finset.Ioc (U * 2 ^ k) (U * 2 ^ (k + 1)), h d := by
      intro m h
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hsplit : Finset.Ioc U (U * 2 ^ (k + 1)) =
            Finset.Ioc U (U * 2 ^ k) ∪ Finset.Ioc (U * 2 ^ k) (U * 2 ^ (k + 1)) := by
          ext d; simp only [Finset.mem_Ioc, Finset.mem_union]
          have h1 : U ≤ U * 2 ^ k := Nat.le_mul_of_pos_right U (by positivity)
          have h2 : U * 2 ^ k ≤ U * 2 ^ (k + 1) :=
            Nat.mul_le_mul_left U (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
          omega
        have hdisj : Disjoint (Finset.Ioc U (U * 2 ^ k)) (Finset.Ioc (U * 2 ^ k) (U * 2 ^ (k + 1))) := by
          rw [Finset.disjoint_left]; intro d h1 h2; rw [Finset.mem_Ioc] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
    have hsum_eq : ∑ d ∈ Finset.Ioc U D_max, (f d : ℂ) *
        ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (g m : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c) =
        ∑ d ∈ Finset.Ioc U (U * 2 ^ K), (f' d : ℂ) *
        ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (g m : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c) := by
      have hsub : Finset.Ioc U D_max ⊆ Finset.Ioc U (U * 2 ^ K) :=
        Finset.Ioc_subset_Ioc_right hUK_ge
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_Ioc] at hd
        simp only [f', hd.2, ↓reduceIte]
      · intro d hd hnot
        rw [Finset.mem_Ioc] at hd hnot
        have hgt : ¬(d ≤ D_max) := fun hle => hnot ⟨hd.1, hle⟩
        simp only [f', hgt, ↓reduceIte, Complex.ofReal_zero, zero_mul]
    rw [hsum_eq, hdecomp K]
    -- Each k ∈ range K has U * 2^k ≤ D_max ≤ X / U
    have hk_bd : ∀ k ∈ Finset.range K,
        ‖∑ d ∈ Finset.Ioc (U * 2 ^ k) (U * 2 ^ (k + 1)), (f' d : ℂ) *
          ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (g m : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c)‖ ≤
          2 * Real.sqrt C_c * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hD_lo : U ≤ U * 2 ^ k := Nat.le_mul_of_pos_right U (by positivity)
      have hD_hi : U * 2 ^ k ≤ X / U := by
        have h1 : 2 ^ k ≤ D_max / U := by
          have hk' : k ≤ Nat.log 2 (D_max / U) := by omega
          exact le_trans (Nat.pow_le_pow_right (by norm_num) hk')
            (Nat.pow_log_le_self 2 (by
              have : 1 ≤ D_max / U := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
              omega))
        have h2 : U * 2 ^ k ≤ D_max := by
          calc U * 2 ^ k ≤ U * (D_max / U) := Nat.mul_le_mul_left U h1
            _ ≤ D_max := by rw [mul_comm]; exact Nat.div_mul_le_self D_max U
        exact le_trans h2 hDmax
      have h2eq : U * 2 ^ (k + 1) = 2 * (U * 2 ^ k) := by ring
      rw [h2eq]
      exact typeII_dyadic_block_bound hX hD_lo hD_hi f' g L hL hf' hg hc1 hc2 hα_lo hα_hi hX_lam
    have hK_le : (K : ℝ) ≤ 2 * Real.log (X : ℝ) + 2 := by
      have h2k : (2 : ℝ) ^ (Nat.log 2 (D_max / U)) ≤ (X : ℝ) := by
        have h1 : 2 ^ Nat.log 2 (D_max / U) ≤ D_max / U :=
          Nat.pow_log_le_self 2 (by
            have : 1 ≤ D_max / U := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            omega)
        have h2 : D_max / U ≤ X := le_trans (Nat.div_le_self _ _) (le_trans hDmax (Nat.div_le_self _ _))
        exact_mod_cast le_trans h1 h2
      have hlog : (Nat.log 2 (D_max / U) : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
        have h := Real.log_le_log (by positivity) h2k
        rwa [Real.log_pow] at h
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have hn : (Nat.log 2 (D_max / U) : ℝ) ≤ 2 * Real.log (X : ℝ) := by nlinarith
      dsimp only [K]; push_cast; linarith
    calc ‖∑ k ∈ Finset.range K, ∑ d ∈ Finset.Ioc (U * 2 ^ k) (U * 2 ^ (k + 1)), (f' d : ℂ) *
            ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (g m : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c)‖
        ≤ ∑ k ∈ Finset.range K, ‖∑ d ∈ Finset.Ioc (U * 2 ^ k) (U * 2 ^ (k + 1)), (f' d : ℂ) *
            ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (g m : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range K, 2 * Real.sqrt C_c * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ) :=
          Finset.sum_le_sum hk_bd
      _ = (K : ℝ) * (2 * Real.sqrt C_c * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * Real.log (X : ℝ) + 2) * (2 * Real.sqrt C_c * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ)) := by
          gcongr
      _ = (4 * Real.log (X : ℝ) + 4) * Real.sqrt C_c * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ) := by ring

private lemma vaughan_TypeI_common
    {X : ℕ} (hX10000 : 10000 ≤ X)
    {c α : ℝ} (hc1 : 1 < c) (hc2 : c < (15 : ℝ) / 14)
    (hα_lo : (X : ℝ) ^ ((3 : ℝ) / 2 - 2 * c - 2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))) ≤ |α|)
    (hα_hi : |α| ≤ (X : ℝ) ^ (2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1))))) :
    let U := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3))
    let δ : ℝ := (1 / 10 : ℝ) * (1 / 14 - (c - 1))
    60 * Real.sqrt (c * (c - 1)) * (U : ℝ) * Real.sqrt (|α| * (X : ℝ) ^ c) +
      (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) * (Real.log (U : ℝ) + 1) / Real.sqrt (|α| * (X : ℝ) ^ c) + (U : ℝ) ≤
      (60 * Real.sqrt (c * (c - 1)) + 100 / Real.sqrt (c * (c - 1)) + 1) * Real.log (X : ℝ) * (X : ℝ) ^ (2 - c - 2 * δ) := by
  intro U δ
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hU_ge1 : 1 ≤ U := Nat.le_floor (Real.one_le_rpow hX1 (by norm_num))
  have hU_le_X13 : (U : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have := Real.exp_one_lt_d9
      have hX' : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX10000
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hA_hi : |α| * (X : ℝ) ^ c ≤ (X : ℝ) ^ (c + 2 * δ) := by
    calc |α| * (X : ℝ) ^ c ≤ (X : ℝ) ^ (2 * δ) * (X : ℝ) ^ c := mul_le_mul_of_nonneg_right hα_hi (by positivity)
      _ = (X : ℝ) ^ (c + 2 * δ) := by rw [← Real.rpow_add hXpos]; congr 1; ring
  have hA_lo : (X : ℝ) ^ ((3 : ℝ) / 2 - c - 2 * δ) ≤ |α| * (X : ℝ) ^ c := by
    calc (X : ℝ) ^ ((3 : ℝ) / 2 - c - 2 * δ)
        = (X : ℝ) ^ ((3 : ℝ) / 2 - 2 * c - 2 * δ) * (X : ℝ) ^ c := by
          rw [← Real.rpow_add hXpos]; congr 1; ring
      _ ≤ |α| * (X : ℝ) ^ c := mul_le_mul_of_nonneg_right hα_lo (by positivity)
  have ht1 : (U : ℝ) * Real.sqrt (|α| * (X : ℝ) ^ c) ≤ (X : ℝ) ^ (2 - c - 2 * δ) := by
    have hsq : Real.sqrt (|α| * (X : ℝ) ^ c) ≤ (X : ℝ) ^ ((c + 2 * δ) / 2) := by
      rw [show (X : ℝ) ^ ((c + 2 * δ) / 2) = Real.sqrt ((X : ℝ) ^ (c + 2 * δ)) by
        rw [← Real.sqrt_sq (Real.rpow_nonneg hXpos.le ((c + 2 * δ) / 2)),
          ← Real.rpow_natCast ((X : ℝ) ^ ((c + 2 * δ) / 2)) 2, ← Real.rpow_mul hXpos.le]
        congr 2; push_cast; ring]
      exact Real.sqrt_le_sqrt hA_hi
    calc (U : ℝ) * Real.sqrt (|α| * (X : ℝ) ^ c)
        ≤ (X : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((c + 2 * δ) / 2) :=
          mul_le_mul hU_le_X13 hsq (Real.sqrt_nonneg _) (by positivity)
      _ = (X : ℝ) ^ ((1 : ℝ) / 3 + (c + 2 * δ) / 2) := (Real.rpow_add hXpos _ _).symm
      _ ≤ (X : ℝ) ^ (2 - c - 2 * δ) := Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [δ]; linarith)
  have ht2 : (X : ℝ) * (Real.log (U : ℝ) + 1) / Real.sqrt (|α| * (X : ℝ) ^ c) ≤
      2 * L * (X : ℝ) ^ (2 - c - 2 * δ) := by
    have hlogU : Real.log (U : ℝ) + 1 ≤ 2 * L := by
      have hU_le_X : (U : ℝ) ≤ (X : ℝ) :=
        le_trans hU_le_X13 (by simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 : ℝ) / 3 ≤ 1))
      have := Real.log_le_log (by positivity : (0 : ℝ) < (U : ℝ)) hU_le_X
      linarith
    have hsq : (X : ℝ) ^ (((3 : ℝ) / 2 - c - 2 * δ) / 2) ≤ Real.sqrt (|α| * (X : ℝ) ^ c) := by
      rw [show (X : ℝ) ^ (((3 : ℝ) / 2 - c - 2 * δ) / 2) = Real.sqrt ((X : ℝ) ^ ((3 : ℝ) / 2 - c - 2 * δ)) by
        rw [← Real.sqrt_sq (Real.rpow_nonneg hXpos.le _),
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]
        congr 2; push_cast; ring]
      exact Real.sqrt_le_sqrt hA_lo
    calc (X : ℝ) * (Real.log (U : ℝ) + 1) / Real.sqrt (|α| * (X : ℝ) ^ c)
        ≤ (X : ℝ) * (2 * L) / (X : ℝ) ^ (((3 : ℝ) / 2 - c - 2 * δ) / 2) := by gcongr
      _ = 2 * L * ((X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ (((3 : ℝ) / 2 - c - 2 * δ) / 2)) := by
          rw [Real.rpow_one]; ring
      _ = 2 * L * (X : ℝ) ^ (1 - ((3 : ℝ) / 2 - c - 2 * δ) / 2) := by rw [← Real.rpow_sub hXpos]
      _ ≤ 2 * L * (X : ℝ) ^ (2 - c - 2 * δ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [δ]; linarith))
            (by positivity)
  have ht3 : (U : ℝ) ≤ (X : ℝ) ^ (2 - c - 2 * δ) :=
    le_trans hU_le_X13 (Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [δ]; linarith))
  have h1L : (X : ℝ) ^ (2 - c - 2 * δ) ≤ L * (X : ℝ) ^ (2 - c - 2 * δ) := by
    have := mul_le_mul_of_nonneg_right hL_ge1 (Real.rpow_nonneg hXpos.le (2 - c - 2 * δ))
    linarith
  have hcc : 0 < c * (c - 1) := by nlinarith
  have hterm1 : 60 * Real.sqrt (c * (c - 1)) * (U : ℝ) * Real.sqrt (|α| * (X : ℝ) ^ c) ≤
      60 * Real.sqrt (c * (c - 1)) * L * (X : ℝ) ^ (2 - c - 2 * δ) := by
    have := mul_le_mul_of_nonneg_left (le_trans ht1 h1L) (by positivity : 0 ≤ 60 * Real.sqrt (c * (c - 1)))
    linarith
  have hterm2 : (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) * (Real.log (U : ℝ) + 1) / Real.sqrt (|α| * (X : ℝ) ^ c) ≤
      (100 / Real.sqrt (c * (c - 1))) * L * (X : ℝ) ^ (2 - c - 2 * δ) := by
    have := mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ 50 / Real.sqrt (c * (c - 1)))
    linarith [show (50 / Real.sqrt (c * (c - 1))) * ((X : ℝ) * (Real.log (U : ℝ) + 1) / Real.sqrt (|α| * (X : ℝ) ^ c)) =
      (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) * (Real.log (U : ℝ) + 1) / Real.sqrt (|α| * (X : ℝ) ^ c) by ring,
      show (50 / Real.sqrt (c * (c - 1))) * (2 * L * (X : ℝ) ^ (2 - c - 2 * δ)) =
      (100 / Real.sqrt (c * (c - 1))) * L * (X : ℝ) ^ (2 - c - 2 * δ) by ring]
  linarith

private lemma vaughan_S2_bound
    {X : ℕ} (hX10000 : 10000 ≤ X)
    {c α : ℝ} (hc1 : 1 < c) (hc2 : c < (15 : ℝ) / 14)
    (hα_lo : (X : ℝ) ^ ((3 : ℝ) / 2 - 2 * c - 2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))) ≤ |α|)
    (hα_hi : |α| ≤ (X : ℝ) ^ (2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))))
    (hX_lam : 192 * (c ^ 2 * (c - 1)) * (X : ℝ) ^ (c - 3 / 2 + 2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))) ≤ 1)
    (hTypeI_common :
      let U := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3))
      let δ : ℝ := (1 / 10 : ℝ) * (1 / 14 - (c - 1))
      60 * Real.sqrt (c * (c - 1)) * (U : ℝ) * Real.sqrt (|α| * (X : ℝ) ^ c) +
        (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) * (Real.log (U : ℝ) + 1) / Real.sqrt (|α| * (X : ℝ) ^ c) + (U : ℝ) ≤
        (60 * Real.sqrt (c * (c - 1)) + 100 / Real.sqrt (c * (c - 1)) + 1) * Real.log (X : ℝ) * (X : ℝ) ^ (2 - c - 2 * δ)) :
    let U := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3))
    let a := cut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let b := cut U ArithmeticFunction.vonMangoldt
    let δ : ℝ := (1 / 10 : ℝ) * (1 / 14 - (c - 1))
    let C_c : ℝ := 300000000 * ((c ^ 2 * (c - 1)) ^ ((1 : ℝ) / 3) +
        (c ^ 2 * (c - 1)) ^ (-(1 : ℝ) / 3) + (c ^ 2 * (c - 1)) ^ (-(1 : ℝ) / 2) + 1)
    let C_I : ℝ := 4 * (60 * Real.sqrt (c * (c - 1)) + 100 / Real.sqrt (c * (c - 1)) + 1)
    let L : ℝ := Real.log (X : ℝ)
    ‖∑ n ∈ Finset.Ioc (X / 2) X,
      (((a * b) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℂ) * e (α * (n : ℝ) ^ c)‖ ≤
      ((C_I / 2) * L ^ 2 + (4 * L + 4) * Real.sqrt C_c * L ^ 2) * (X : ℝ) ^ (2 - c - 2 * δ) := by
  intro U a b δ C_c C_I L
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hc2' : c < 2 := by linarith
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hα_lo
    linarith [Real.rpow_pos_of_pos hXpos ((3 : ℝ) / 2 - 2 * c - 2 * δ)]
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have := Real.exp_one_lt_d9
      have hX' : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX10000
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hU_ge1 : 1 ≤ U := Nat.le_floor (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num))
  have hU_le_X13 : (U : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hU3_le : U * U * U ≤ X := by
    have h1 : (U : ℝ) ^ 3 ≤ (X : ℝ) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg U) hU_le_X13 3
      rw [← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hXpos.le] at h
      norm_num at h; exact h
    have h2 : ((U * U * U : ℕ) : ℝ) ≤ (X : ℝ) := by push_cast; linarith [show (U : ℝ) ^ 3 = (U : ℝ) * (U : ℝ) * (U : ℝ) by ring]
    exact_mod_cast h2
  have hUU_le_X : U * U ≤ X := by nlinarith
  have hUU_le_XU : U * U ≤ X / U := (Nat.le_div_iff_mul_le (by omega : 0 < U)).mpr hU3_le
  rw [sum_conv_Ioc]
  have hab_zero : ∀ d, U * U < d → (a * b) d = 0 := by
    intro d hd
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
    by_cases h1 : x.1 ≤ U
    · have h2 : ¬(x.2 ≤ U) := fun h2' => by nlinarith
      simp [b, cut_apply, h2]
    · simp [a, cut_apply, h1]
  have hsplit_d : ∑ d ∈ Finset.Icc 1 X, ((a * b) d : ℂ) *
      ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) m : ℝ) : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c) =
      (∑ d ∈ Finset.Icc 1 U, ((a * b) d : ℂ) *
        ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), ((1 : ℝ) : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c)) +
      (∑ d ∈ Finset.Ioc U (U * U), ((a * b) d : ℂ) *
        ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), ((1 : ℝ) : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c)) := by
    have hsub : Finset.Icc 1 (U * U) ⊆ Finset.Icc 1 X := Finset.Icc_subset_Icc_right hUU_le_X
    rw [← Finset.sum_subset hsub]
    · have hpart : Finset.Icc 1 (U * U) = Finset.Icc 1 U ∪ Finset.Ioc U (U * U) := by
        have hU_le_UU : U ≤ U * U := Nat.le_mul_self U
        ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 U) (Finset.Ioc U (U * U)) := by
        rw [Finset.disjoint_left]; intro d h1 h2; rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
      rw [hpart, Finset.sum_union hdisj]
      refine congr_arg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun d _ => congr_arg (((a * b) d : ℂ) * ·) ?_
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Ioc] at hm
        have hm0 : m ≠ 0 := by have := Nat.zero_le (X / (2 * d)); omega
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hm0]
      · refine Finset.sum_congr rfl fun d _ => congr_arg (((a * b) d : ℂ) * ·) ?_
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Ioc] at hm
        have hm0 : m ≠ 0 := by have := Nat.zero_le (X / (2 * d)); omega
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hm0]
    · intro d hd hnot
      rw [Finset.mem_Icc] at hd hnot
      rw [hab_zero d (by omega), Complex.ofReal_zero, zero_mul]
  rw [hsplit_d]
  have hab_bd : ∀ d, |(if d ≤ X then (a * b) d else 0)| ≤ L := by
    intro d; split_ifs with h
    · by_cases hd0 : d = 0
      · subst hd0; simp; linarith
      · exact le_trans (abs_ab_le_log U U d) (Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast h))
    · simp; linarith
  have h2a : ‖∑ d ∈ Finset.Icc 1 U, ((a * b) d : ℂ) *
      ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), ((1 : ℝ) : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c)‖ ≤
      (C_I / 2) * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ) := by
    have hrew : ∑ d ∈ Finset.Icc 1 U, ((a * b) d : ℂ) *
        ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), ((1 : ℝ) : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c) =
        ∑ d ∈ Finset.Icc 1 U, ((if d ≤ X then (a * b) d else 0 : ℝ) : ℂ) *
        ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), ((1 : ℝ) : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c) :=
      Finset.sum_congr rfl fun d hd => by
        rw [Finset.mem_Icc] at hd; simp [show d ≤ X by nlinarith]
    rw [hrew]
    have hbd := typeI_sum_bound (by omega : 1000 ≤ X) hU_ge1 hUU_le_X
      (fun d => if d ≤ X then (a * b) d else 0) (fun _ => (1 : ℝ)) L 1 (by linarith) (by norm_num)
      hab_bd (fun _ _ _ => by norm_num) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) hc1 hc2' hα_ne
    calc _ ≤ 2 * L * 1 * ((60 * Real.sqrt (c * (c - 1)) + 100 / Real.sqrt (c * (c - 1)) + 1) * L * (X : ℝ) ^ (2 - c - 2 * δ)) :=
          le_trans hbd (mul_le_mul_of_nonneg_left hTypeI_common (by positivity))
      _ = (C_I / 2) * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ) := by dsimp only [C_I]; ring
  have h2b : ‖∑ d ∈ Finset.Ioc U (U * U), ((a * b) d : ℂ) *
      ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), ((1 : ℝ) : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c)‖ ≤
      (4 * L + 4) * Real.sqrt C_c * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ) := by
    have hrew : ∑ d ∈ Finset.Ioc U (U * U), ((a * b) d : ℂ) *
        ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), ((1 : ℝ) : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c) =
        ∑ d ∈ Finset.Ioc U (U * U), ((if d ≤ X then (a * b) d else 0 : ℝ) : ℂ) *
        ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), ((1 : ℝ) : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c) :=
      Finset.sum_congr rfl fun d hd => by
        rw [Finset.mem_Ioc] at hd; simp [show d ≤ X by nlinarith]
    rw [hrew]
    exact typeII_full_bound hX10000 hUU_le_XU (fun d => if d ≤ X then (a * b) d else 0) (fun _ => 1)
      L (by linarith) hab_bd (fun _ => by simp [hL_ge1]) hc1 hc2 hα_lo hα_hi hX_lam
  calc _ ≤ _ + _ := norm_add_le _ _
    _ ≤ ((C_I / 2) * L ^ 2 + (4 * L + 4) * Real.sqrt C_c * L ^ 2) * (X : ℝ) ^ (2 - c - 2 * δ) := by linarith

private lemma vaughan_S3_bound
    {X : ℕ} (hX10000 : 10000 ≤ X)
    {c α : ℝ} (hc1 : 1 < c) (hc2 : c < (15 : ℝ) / 14)
    (hα_lo : (X : ℝ) ^ ((3 : ℝ) / 2 - 2 * c - 2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))) ≤ |α|)
    (hα_hi : |α| ≤ (X : ℝ) ^ (2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))))
    (hX_lam : 192 * (c ^ 2 * (c - 1)) * (X : ℝ) ^ (c - 3 / 2 + 2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))) ≤ 1) :
    let U := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3))
    let a := cut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let b := cut U ArithmeticFunction.vonMangoldt
    let δ : ℝ := (1 / 10 : ℝ) * (1 / 14 - (c - 1))
    let C_c : ℝ := 300000000 * ((c ^ 2 * (c - 1)) ^ ((1 : ℝ) / 3) +
        (c ^ 2 * (c - 1)) ^ (-(1 : ℝ) / 3) + (c ^ 2 * (c - 1)) ^ (-(1 : ℝ) / 2) + 1)
    let L : ℝ := Real.log (X : ℝ)
    ‖∑ n ∈ Finset.Ioc (X / 2) X,
      ((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - a) *
        ((ArithmeticFunction.vonMangoldt - b) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) n : ℂ) *
        e (α * (n : ℝ) ^ c)‖ ≤
      (4 * L + 4) * Real.sqrt C_c * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ) := by
  intro U a b δ C_c L
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have := Real.exp_one_lt_d9
      have hX' : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX10000
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hU_ge1 : 1 ≤ U := Nat.le_floor (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num))
  rw [sum_conv_Ioc]
  set g3 : ArithmeticFunction ℝ := (ArithmeticFunction.vonMangoldt - b) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hg3_zero : ∀ m, m ≤ U → g3 m = 0 := by
    intro m hm
    dsimp only [g3]
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hx1_le : x.1 ≤ m := by
      by_cases hx2 : x.2 = 0
      · rw [hx2, mul_zero] at hprod; exact absurd hprod.symm (Nat.mem_divisorsAntidiagonal.mp hx).2
      · calc x.1 = x.1 * 1 := (mul_one _).symm
          _ ≤ x.1 * x.2 := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hx2)
          _ = m := hprod
    have hleU : x.1 ≤ U := le_trans hx1_le hm
    change (ArithmeticFunction.vonMangoldt x.1 - b x.1) * _ = 0
    simp [b, cut_apply, hleU]
  have htrunc : ∑ d ∈ Finset.Icc 1 X, (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - a) d : ℂ) *
      ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (g3 m : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c) =
      ∑ d ∈ Finset.Ioc U (X / U), (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - a) d : ℂ) *
      ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), ((if m ≤ X then g3 m else 0 : ℝ) : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c) := by
    have hsub : Finset.Ioc U (X / U) ⊆ Finset.Icc 1 X := by
      intro d hd; rw [Finset.mem_Ioc] at hd; rw [Finset.mem_Icc]
      exact ⟨by omega, le_trans hd.2 (Nat.div_le_self X U)⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ => ?_
      refine congr_arg _ (Finset.sum_congr rfl fun m hm => ?_)
      rw [Finset.mem_Ioc] at hm
      have hmX : m ≤ X := le_trans hm.2 (Nat.div_le_self X d)
      simp [hmX]
    · intro d hd hnot
      rw [Finset.mem_Icc] at hd
      rw [Finset.mem_Ioc] at hnot
      by_cases hdU : d ≤ U
      · change (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) d - a d : ℝ) : ℂ) * _ = 0
        simp [a, cut_apply, hdU]
      · have hd_gt : X / U < d := by omega
        have hinner0 : ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (g3 m : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c) = 0 := by
          refine Finset.sum_eq_zero fun m hm => ?_
          rw [Finset.mem_Ioc] at hm
          have hmU : m ≤ U := by
            have h1 : m * d ≤ X := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hm.2
            have h2 : X < (X / U) * U + U := Nat.lt_div_mul_add (a := X) (by omega : 0 < U)
            nlinarith
          rw [hg3_zero m hmU, Complex.ofReal_zero, zero_mul]
        rw [hinner0, mul_zero]
  rw [htrunc]
  have hf3 : ∀ d, |((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - a) d| ≤ L := by
    intro d
    change |(ArithmeticFunction.moebius : ArithmeticFunction ℝ) d - a d| ≤ L
    dsimp only [a]; rw [cut_apply]; split_ifs
    · simp; linarith
    · rw [sub_zero]; exact le_trans (abs_moebius_le_one d) hL_ge1
  have hg3_bd : ∀ m, |(if m ≤ X then g3 m else 0)| ≤ L := by
    intro m; split_ifs with hm
    · by_cases hm0 : m = 0
      · subst hm0; simp [g3]; linarith
      · exact le_trans (abs_tail_mul_zeta_le_log U m)
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hm))
    · simp; linarith
  exact typeII_full_bound hX10000 le_rfl (fun d => ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - a) d)
    (fun m => if m ≤ X then g3 m else 0) L (by linarith) hf3 hg3_bd hc1 hc2 hα_lo hα_hi hX_lam

theorem vaughan_minor_bound {c : ℝ} (hc1 : 1 < c) (hc2 : c < (15 : ℝ) / 14) :
    let δ : ℝ := (1 / 10 : ℝ) * (1 / 14 - (c - 1))
    ∃ X₀ : ℕ, 10000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ α : ℝ, (X : ℝ) ^ ((3 : ℝ) / 2 - 2 * c - 2 * δ) ≤ |α| → |α| ≤ (X : ℝ) ^ (2 * δ) →
        ‖∑ n ∈ Finset.Ioc (X / 2) X, (ArithmeticFunction.vonMangoldt n : ℂ) * e (α * (n : ℝ) ^ c)‖ ≤
          (X : ℝ) ^ (2 - c - δ) := by
  intro δ
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hc2' : c < 2 := by linarith
  set C₀ : ℝ := c ^ 2 * (c - 1)
  have hC0_pos : 0 < C₀ := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  set C_c : ℝ := 300000000 * (C₀ ^ ((1 : ℝ) / 3) + C₀ ^ (-(1 : ℝ) / 3) + C₀ ^ (-(1 : ℝ) / 2) + 1)
  have hC_pos : 0 < C_c := by positivity
  set C_I : ℝ := 4 * (60 * Real.sqrt (c * (c - 1)) + 100 / Real.sqrt (c * (c - 1)) + 1)
  set C_tot : ℝ := (C_I + 16 * Real.sqrt C_c) * (1 + 1 / (δ / 6)) ^ 3
  have hCtot_pos : 0 < C_tot := by
    have hcc : 0 < c * (c - 1) := by nlinarith
    have : 0 < C_I := by positivity
    positivity
  -- Choose X₀ large enough for both hX_lam and C_tot * X^(-δ/2) ≤ 1
  set X₁ : ℝ := (192 * C₀ + 1) ^ (4 : ℝ)
  set X₂ : ℝ := (C_tot + 1) ^ (2 / δ)
  refine ⟨max 10000 (max (Nat.ceil X₁) (Nat.ceil X₂)), le_max_left _ _, fun X hX α hα_lo hα_hi => ?_⟩
  have hX10000 : 10000 ≤ X := le_trans (le_max_left _ _) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hα_lo
    linarith [Real.rpow_pos_of_pos hXpos ((3 : ℝ) / 2 - 2 * c - 2 * δ)]
  -- Verify hX_lam
  have hX_lam : 192 * C₀ * (X : ℝ) ^ (c - 3 / 2 + 2 * δ) ≤ 1 := by
    have hX_ge1 : X₁ ≤ (X : ℝ) := le_trans (Nat.le_ceil X₁) (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX))
    have hpow_le : (X : ℝ) ^ (c - 3 / 2 + 2 * δ) ≤ (X : ℝ) ^ (-(1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [δ]; linarith)
    have h1 : (192 * C₀ + 1) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have h := Real.rpow_le_rpow (by positivity) hX_ge1 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
      dsimp only [X₁] at h
      rw [← Real.rpow_mul (by positivity)] at h
      norm_num at h; exact h
    calc 192 * C₀ * (X : ℝ) ^ (c - 3 / 2 + 2 * δ)
        ≤ (192 * C₀ + 1) * (X : ℝ) ^ (-(1 : ℝ) / 4) := by
          exact mul_le_mul (by linarith) hpow_le (by positivity) (by positivity)
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ (-(1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := by rw [← Real.rpow_add hXpos]; norm_num
  -- Set U = V = ⌊X^(1/3)⌋
  set U := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3))
  have hX13_ge : (21 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (21 : ℝ) ^ 3 ≤ (X : ℝ) := by
      have : (21 : ℝ) ^ 3 = 9261 := by norm_num
      have hX' : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX10000
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
    rw [← Real.rpow_natCast (21 : ℝ) 3, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2; exact h2
  have hU_ge21 : 21 ≤ U := Nat.le_floor hX13_ge
  have hU_le_X13 : (U : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hU3_le : U * U * U ≤ X := by
    have h1 : (U : ℝ) ^ 3 ≤ (X : ℝ) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg U) hU_le_X13 3
      rw [← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hXpos.le] at h
      norm_num at h; exact h
    have h2 : ((U * U * U : ℕ) : ℝ) ≤ (X : ℝ) := by push_cast; linarith [show (U : ℝ) ^ 3 = (U : ℝ) * (U : ℝ) * (U : ℝ) by ring]
    exact_mod_cast h2
  have hUU_le_X : U * U ≤ X := by nlinarith
  have hUU_le_XU : U * U ≤ X / U := (Nat.le_div_iff_mul_le (by omega : 0 < U)).mpr hU3_le
  -- Apply Vaughan's identity
  let a := cut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  let b := cut U ArithmeticFunction.vonMangoldt
  let φ : ℕ → ℂ := fun n => e (α * (n : ℝ) ^ c)
  have hvaugh : ∑ n ∈ Finset.Ioc (X / 2) X, (ArithmeticFunction.vonMangoldt n : ℂ) * φ n =
      (∑ n ∈ Finset.Ioc (X / 2) X, ((a * ArithmeticFunction.log) n : ℂ) * φ n) -
      (∑ n ∈ Finset.Ioc (X / 2) X, (((a * b) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℂ) * φ n) +
      (∑ n ∈ Finset.Ioc (X / 2) X,
        ((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - a) *
          ((ArithmeticFunction.vonMangoldt - b) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) n : ℂ) * φ n) := by
    have hid := vaughan_identity U U
    have hterm : ∀ n ∈ Finset.Ioc (X / 2) X,
        (ArithmeticFunction.vonMangoldt n : ℂ) * φ n =
          ((a * ArithmeticFunction.log) n : ℂ) * φ n -
          (((a * b) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℂ) * φ n +
          ((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - a) *
            ((ArithmeticFunction.vonMangoldt - b) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) n : ℂ) * φ n := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      have hbn : b n = 0 := by
        dsimp only [b]; rw [cut_apply]
        have h2U : 2 * U < X := by nlinarith
        have hgt : ¬(n ≤ U) := by omega
        simp [hgt]
      have hval := congr_arg (fun f : ArithmeticFunction ℝ => f n) hid
      change ArithmeticFunction.vonMangoldt n =
        b n + (a * ArithmeticFunction.log) n - ((a * b) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n +
          (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - a) *
            ((ArithmeticFunction.vonMangoldt - b) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) n at hval
      rw [hbn, zero_add] at hval
      rw [hval]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have := Real.exp_one_lt_d9
      have hX' : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX10000
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  -- Common bound on Type I terms
  have hTypeI_common := vaughan_TypeI_common hX10000 hc1 hc2 hα_lo hα_hi
  -- Bound Sum 1: a * log (Type I)
  have hS1 : ‖∑ n ∈ Finset.Ioc (X / 2) X, ((a * ArithmeticFunction.log) n : ℂ) * φ n‖ ≤
      (C_I / 2) * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ) := by
    rw [sum_conv_Ioc]
    have hsub : Finset.Icc 1 U ⊆ Finset.Icc 1 X := Finset.Icc_subset_Icc_right (by nlinarith)
    have htrunc : ∑ d ∈ Finset.Icc 1 X, (a d : ℂ) *
        ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (ArithmeticFunction.log m : ℂ) * φ (d * m) =
        ∑ d ∈ Finset.Icc 1 U, (a d : ℂ) *
        ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (Real.log (m : ℝ) : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c) := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d _ => ?_
        refine congr_arg ((a d : ℂ) * ·) (Finset.sum_congr rfl fun m _ => by simp [ArithmeticFunction.log_apply, φ])
      · intro d hd hnot
        rw [Finset.mem_Icc] at hd hnot
        have hgt : ¬(d ≤ U) := fun hle => hnot ⟨hd.1, hle⟩
        simp [a, cut_apply, hgt]
    rw [htrunc]
    have hbd := typeI_sum_bound (by omega : 1000 ≤ X) (by omega : 1 ≤ U) hUU_le_X
      (fun d => a d) (fun m => Real.log (m : ℝ)) 1 L (by norm_num) (by linarith)
      (fun d => by dsimp only [a]; rw [cut_apply]; split_ifs; exact abs_moebius_le_one d; simp)
      (fun n hn _ => Real.log_nonneg (by exact_mod_cast hn))
      (fun n hn hnX => Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnX))
      (fun n hn _ => Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast Nat.le_succ n))
      hc1 hc2' hα_ne
    calc ‖∑ d ∈ Finset.Icc 1 U, (a d : ℂ) *
            ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (Real.log (m : ℝ) : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c)‖
        ≤ 2 * 1 * L * (60 * Real.sqrt (c * (c - 1)) * (U : ℝ) * Real.sqrt (|α| * (X : ℝ) ^ c) +
            (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) * (Real.log (U : ℝ) + 1) / Real.sqrt (|α| * (X : ℝ) ^ c) + (U : ℝ)) := hbd
      _ ≤ 2 * 1 * L * ((60 * Real.sqrt (c * (c - 1)) + 100 / Real.sqrt (c * (c - 1)) + 1) * L * (X : ℝ) ^ (2 - c - 2 * δ)) :=
          mul_le_mul_of_nonneg_left hTypeI_common (by positivity)
      _ = (C_I / 2) * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ) := by dsimp only [C_I]; ring
  -- Bound Sum 2: (a * b) * ζ — split into d ≤ U (Type I) and U < d ≤ U*U (Type II)
  have hS2 : ‖∑ n ∈ Finset.Ioc (X / 2) X, (((a * b) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℂ) * φ n‖ ≤
      ((C_I / 2) * L ^ 2 + (4 * L + 4) * Real.sqrt C_c * L ^ 2) * (X : ℝ) ^ (2 - c - 2 * δ) :=
    vaughan_S2_bound hX10000 hc1 hc2 hα_lo hα_hi hX_lam hTypeI_common
  -- Bound Sum 3: (μ - a) * ((Λ - b) * ζ) (pure Type II)
  have hS3 : ‖∑ n ∈ Finset.Ioc (X / 2) X,
      ((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - a) *
        ((ArithmeticFunction.vonMangoldt - b) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) n : ℂ) * φ n‖ ≤
      (4 * L + 4) * Real.sqrt C_c * L ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ) :=
    vaughan_S3_bound hX10000 hc1 hc2 hα_lo hα_hi hX_lam
  -- Combine hS1, hS2, hS3 and absorb the (log X)^3 factor into X^δ
  have hlog_abs : (C_I + 16 * Real.sqrt C_c) * L ^ 3 ≤ (X : ℝ) ^ δ := by
    have hL_le : L ≤ (1 / (δ / 6)) * (X : ℝ) ^ (δ / 6) := by
      have h1 := log_pow_le_rpow hX1 (by positivity : 0 < δ / 6) 1
      simpa using h1
    have hL3 : L ^ 3 ≤ (1 + 1 / (δ / 6)) ^ 3 * (X : ℝ) ^ (δ / 2) := by
      have h1 : L ≤ (1 + 1 / (δ / 6)) * (X : ℝ) ^ (δ / 6) := by
        have hnn : 0 ≤ (X : ℝ) ^ (δ / 6) := by positivity
        linarith only [hL_le, hnn]
      calc L ^ 3 ≤ ((1 + 1 / (δ / 6)) * (X : ℝ) ^ (δ / 6)) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
        _ = (1 + 1 / (δ / 6)) ^ 3 * ((X : ℝ) ^ (δ / 6)) ^ 3 := mul_pow _ _ 3
        _ = (1 + 1 / (δ / 6)) ^ 3 * (X : ℝ) ^ (δ / 2) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ (δ / 6)) 3, ← Real.rpow_mul hXpos.le]
            congr 2; push_cast; ring
    have hX_ge2 : X₂ ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil X₂) (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
    have hC_le : C_tot ≤ (X : ℝ) ^ (δ / 2) := by
      have h := Real.rpow_le_rpow (by positivity) hX_ge2 (by positivity : 0 ≤ δ / 2)
      dsimp only [X₂] at h
      rw [← Real.rpow_mul (by positivity)] at h
      have h1 : 2 / δ * (δ / 2) = 1 := by field_simp
      rw [h1, Real.rpow_one] at h
      linarith
    have hCI_nn : 0 ≤ C_I + 16 * Real.sqrt C_c := by
      have hcc : 0 < c * (c - 1) := by nlinarith
      positivity
    calc (C_I + 16 * Real.sqrt C_c) * L ^ 3
        ≤ (C_I + 16 * Real.sqrt C_c) * ((1 + 1 / (δ / 6)) ^ 3 * (X : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left hL3 hCI_nn
      _ = C_tot * (X : ℝ) ^ (δ / 2) := by dsimp only [C_tot]; ring
      _ ≤ (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) := mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = (X : ℝ) ^ δ := by rw [← Real.rpow_add hXpos]; congr 1; ring
  have hsum_bd : ‖∑ n ∈ Finset.Ioc (X / 2) X, (ArithmeticFunction.vonMangoldt n : ℂ) * φ n‖ ≤
      (C_I + 16 * Real.sqrt C_c) * L ^ 3 * (X : ℝ) ^ (2 - c - 2 * δ) := by
    rw [hvaugh]
    set z1 : ℂ := ∑ n ∈ Finset.Ioc (X / 2) X, ((a * ArithmeticFunction.log) n : ℂ) * φ n
    set z2 : ℂ := ∑ n ∈ Finset.Ioc (X / 2) X, (((a * b) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℂ) * φ n
    set z3 : ℂ := ∑ n ∈ Finset.Ioc (X / 2) X,
      ((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - a) *
        ((ArithmeticFunction.vonMangoldt - b) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) n : ℂ) * φ n
    have htri : ‖z1 - z2 + z3‖ ≤ ‖z1‖ + ‖z2‖ + ‖z3‖ :=
      le_trans (norm_add_le (z1 - z2) z3) (add_le_add (norm_sub_le z1 z2) le_rfl)
    have hL2_le_L3 : L ^ 2 ≤ L ^ 3 := by
      rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg L) hL_ge1
    have hL_4 : 2 * (4 * L + 4) * L ^ 2 ≤ 16 * L ^ 3 := by
      have h1 : 2 * (4 * L + 4) ≤ 16 * L := by linarith only [hL_ge1]
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg L)
      linarith only [h2, show 16 * L * L ^ 2 = 16 * L ^ 3 by ring]
    have hCI_nn : 0 ≤ C_I := by have : 0 < c * (c - 1) := mul_pos (by linarith only [hc1]) (by linarith only [hc1]); positivity
    have hpow_nn : 0 ≤ (X : ℝ) ^ (2 - c - 2 * δ) := by positivity
    have hcoef : C_I * L ^ 2 + 2 * (4 * L + 4) * Real.sqrt C_c * L ^ 2 ≤
        (C_I + 16 * Real.sqrt C_c) * L ^ 3 := by
      have h1 : C_I * L ^ 2 ≤ C_I * L ^ 3 := mul_le_mul_of_nonneg_left hL2_le_L3 hCI_nn
      have h2 : 2 * (4 * L + 4) * Real.sqrt C_c * L ^ 2 ≤ 16 * Real.sqrt C_c * L ^ 3 := by
        have h := mul_le_mul_of_nonneg_right hL_4 (Real.sqrt_nonneg C_c)
        linarith only [h]
      linarith only [h1, h2]
    have hmul := mul_le_mul_of_nonneg_right hcoef hpow_nn
    linarith only [htri, hS1, hS2, hS3, hmul]
  calc ‖∑ n ∈ Finset.Ioc (X / 2) X, (ArithmeticFunction.vonMangoldt n : ℂ) * φ n‖
      ≤ (C_I + 16 * Real.sqrt C_c) * L ^ 3 * (X : ℝ) ^ (2 - c - 2 * δ) := hsum_bd
    _ ≤ (X : ℝ) ^ δ * (X : ℝ) ^ (2 - c - 2 * δ) := mul_le_mul_of_nonneg_right hlog_abs (by positivity)
    _ = (X : ℝ) ^ (2 - c - δ) := by rw [← Real.rpow_add hXpos]; congr 1; ring

end TolevTernary.Minor
