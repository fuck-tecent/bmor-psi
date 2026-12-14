import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeII2AdicDefsFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIPrimeGrossenFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIFejerProfileFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIAngularFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeII2AdicSplitCoreFI

/-!
# 2-Adic Dispersion Reduction for Type II Sums (FI 1998)

Combines:
1. `bilinear_fiOddRep_eq_gaussian_sum` & `bilinear_fiCompWeight_eq_gaussian_sum`,
2. `tail_fiOddInnerSum_bound_FI` (`≤ 1/8 * x^(3/4) / (log x)^20`),
3. `twoAdic_smooth_comparison_bound_FI` (`≤ 1/8 * x^(3/4) / (log x)^20`, proved here via
   exact 2-adic character orthogonality mod `8 * 4^k`, narrow-ramp `2π`-periodic Fejér
   approximation, 4-unit Grössencharacter collapse, and `TypeIIPrimeGrossenFI`),
4. `angular_comparison_bound_FI` (`≤ 1/2 * x^(3/4) / (log x)^20`), and
5. Cauchy-Schwarz dispersion on each 2-adic layer `k ∈ Finset.range (twoAdicCutoffK x + 1)`

to export `bilinear_diff_2adic_dispersion_reduction`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Elementary Scaling, Geometric Sums, and Pointwise Identities -/

private lemma gtoC_re' (u : GaussianInt) : ((u : ℂ)).re = (u.re : ℝ) := by
  unfold GaussianInt.toComplex; simp

private lemma gtoC_im' (u : GaussianInt) : ((u : ℂ)).im = (u.im : ℝ) := by
  unfold GaussianInt.toComplex; simp

private lemma norm_toComplex_eq_sqrt_norm' (u : GaussianInt) :
    ‖(u : ℂ)‖ = Real.sqrt (u.norm : ℝ) := by
  have hsq : ‖(u : ℂ)‖ ^ 2 = (u.norm : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, gnorm_eq, gtoC_re', gtoC_im']
    push_cast; ring
  have hnn : 0 ≤ (u.norm : ℝ) := by exact_mod_cast gnorm_nonneg u
  rw [← Real.sqrt_sq (norm_nonneg (u : ℂ)), hsq]

private lemma arg_mem_Ioo_firstQuad {u : GaussianInt} (hre : 1 ≤ u.re) (him : 1 ≤ u.im) :
    0 < Complex.arg (u : ℂ) ∧ Complex.arg (u : ℂ) < Real.pi / 2 := by
  have hreR : (0 : ℝ) < ((u : ℂ)).re := by rw [gtoC_re']; exact_mod_cast (by omega : 0 < u.re)
  have himR : (0 : ℝ) < ((u : ℂ)).im := by rw [gtoC_im']; exact_mod_cast (by omega : 0 < u.im)
  have hu_ne : (u : ℂ) ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hreR; linarith
  have hnorm_pos : 0 < ‖(u : ℂ)‖ := norm_pos_iff.mpr hu_ne
  have hcos_pos : 0 < Real.cos (Complex.arg (u : ℂ)) := by rw [Complex.cos_arg hu_ne]; positivity
  have hsin_pos : 0 < Real.sin (Complex.arg (u : ℂ)) := by rw [Complex.sin_arg]; positivity
  have hmem := Complex.arg_mem_Ioc (u : ℂ)
  constructor
  · by_contra hle; push Not at hle
    have hsin_le : Real.sin (Complex.arg (u : ℂ)) ≤ 0 := by
      have h1 : Real.sin (-Complex.arg (u : ℂ)) ≥ 0 :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hmem.1])
      rw [Real.sin_neg] at h1; linarith
    linarith
  · by_contra hge; push Not at hge
    have hcos_le : Real.cos (Complex.arg (u : ℂ)) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (hmem.2.trans (by linarith [Real.pi_pos]))
    linarith

private lemma geom_half_sum (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (1 / (2 * (2 ^ k : ℝ))) = 1 - 1 / (2 ^ (K + 1) : ℝ) := by
  induction K with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : (2 ^ (n + 1) : ℝ) ≠ 0 := by positivity
    rw [show (2 ^ (n + 1 + 1) : ℝ) = 2 * (2 ^ (n + 1) : ℝ) by rw [pow_succ]; ring]
    field_simp [hpos]; ring

private lemma sum_two_pow_le (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (2 ^ k : ℝ) ≤ 2 * (2 ^ K : ℝ) := by
  have heq : ∑ k ∈ Finset.range (K + 1), (2 ^ k : ℝ) = 2 * (2 ^ K : ℝ) - 1 := by
    induction K with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  linarith

private lemma sum_eight_pow_le (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (8 ^ k : ℝ) ≤ 2 * (8 ^ K : ℝ) := by
  have heq : 7 * ∑ k ∈ Finset.range (K + 1), (8 ^ k : ℝ) = 8 * (8 ^ K : ℝ) - 1 := by
    induction K with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have h8nn : (0 : ℝ) ≤ (8 ^ K : ℝ) := by positivity
  linarith

private lemma twoAdicCutoffK_pow_bounds {x : ℝ} (hL2 : (2 : ℝ) ≤ Real.log x) :
    (Real.log x) ^ 24 ≤ (2 ^ (twoAdicCutoffK x) : ℝ) ∧
    (2 ^ (twoAdicCutoffK x) : ℝ) ≤ 2 * (Real.log x) ^ 24 := by
  set K₂ := twoAdicCutoffK x
  have hL_pos : 0 < Real.log x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harg_nn : 0 ≤ 24 * Real.log (Real.log x) / Real.log 2 := by
    have hlogL : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
    positivity
  have hlo : 24 * Real.log (Real.log x) / Real.log 2 ≤ (K₂ : ℝ) := Nat.le_ceil _
  have hhi : (K₂ : ℝ) < 24 * Real.log (Real.log x) / Real.log 2 + 1 := Nat.ceil_lt_add_one harg_nn
  constructor
  · have hexp : 24 * Real.log (Real.log x) ≤ (K₂ : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2_pos).mp hlo
    calc (Real.log x) ^ 24 = Real.exp (24 * Real.log (Real.log x)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL_pos]; push_cast; ring_nf
      _ ≤ Real.exp ((K₂ : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hexp
      _ = (2 : ℝ) ^ (K₂ : ℝ) := by rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
      _ = (2 ^ K₂ : ℝ) := by rw [Real.rpow_natCast]
  · have hexp : (K₂ : ℝ) * Real.log 2 ≤ 24 * Real.log (Real.log x) + Real.log 2 := by
      have h1 : (K₂ : ℝ) * Real.log 2 < (24 * Real.log (Real.log x) / Real.log 2 + 1) * Real.log 2 :=
        mul_lt_mul_of_pos_right hhi hlog2_pos
      have h2 : (24 * Real.log (Real.log x) / Real.log 2 + 1) * Real.log 2 =
          24 * Real.log (Real.log x) + Real.log 2 := by field_simp [hlog2_pos.ne']
      linarith
    calc (2 ^ K₂ : ℝ) = (2 : ℝ) ^ (K₂ : ℝ) := (Real.rpow_natCast _ _).symm
      _ = Real.exp ((K₂ : ℝ) * Real.log 2) := by rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
      _ ≤ Real.exp (24 * Real.log (Real.log x) + Real.log 2) := Real.exp_le_exp.mpr hexp
      _ = Real.exp (Real.log 2) * Real.exp (24 * Real.log (Real.log x)) := by rw [Real.exp_add]; ring
      _ = 2 * (Real.log x) ^ 24 := by
          rw [Real.exp_log (by norm_num), ← Real.rpow_natCast, Real.rpow_def_of_pos hL_pos]
          push_cast; ring_nf

private lemma dyadic_box_scale_le'' {x : ℝ} (hx : 0 ≤ x) {D₀ D₁ M₀ M₁ : ℕ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁ : D₁ ≤ 2 * D₀)
    (hM₀ : 1 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁ : M₁ ≤ 2 * M₀)
    (hDM : D₁ * M₁ ≤ ⌊x⌋₊) :
    (M₁ : ℝ) * (D₁ : ℝ) * (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) ≤ 2 * x ^ ((3 : ℝ) / 4) := by
  have hD₀_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (le_trans hD₀ hD₀₁)
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (le_trans hM₀ hM₀₁)
  have hDM_pos : (0 : ℝ) < (D₁ : ℝ) * (M₁ : ℝ) := mul_pos hD₁_pos hM₁_pos
  have hDM_le_x : (D₁ : ℝ) * (M₁ : ℝ) ≤ x := by
    have h1 : ((D₁ * M₁ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hDM
    exact (by simpa [Nat.cast_mul] using h1 : (D₁ : ℝ) * (M₁ : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx)
  have hratio : ((D₁ : ℝ) * (M₁ : ℝ)) / 4 ≤ (D₀ : ℝ) * (M₀ : ℝ) := by
    have h1 : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁
    have h2 : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁
    nlinarith
  have hrpow_le : ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) ≤
      (4 : ℝ) ^ ((1 : ℝ) / 4) * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (-(1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hratio (by norm_num : (-(1 : ℝ) / 4) ≤ 0)
    rw [Real.div_rpow hDM_pos.le (by norm_num : (0 : ℝ) ≤ 4)] at h1
    have h4eq : (4 : ℝ) ^ (-(1 : ℝ) / 4) = ((4 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
      rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (by norm_num)]
    rw [h4eq, div_inv_eq_mul, mul_comm (((D₁ : ℝ) * (M₁ : ℝ)) ^ (-(1 : ℝ) / 4))] at h1
    exact h1
  have h4_le2 : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
    calc (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ ((2 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by norm_num) h4 (by norm_num)
      _ = (2 : ℝ) ^ ((4 : ℝ) * ((1 : ℝ) / 4)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ = 2 := by norm_num
  have hcomb : (M₁ : ℝ) * (D₁ : ℝ) * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (-(1 : ℝ) / 4) =
      ((D₁ : ℝ) * (M₁ : ℝ)) ^ ((3 : ℝ) / 4) := by
    have h1 : (M₁ : ℝ) * (D₁ : ℝ) = ((D₁ : ℝ) * (M₁ : ℝ)) ^ (1 : ℝ) := by rw [Real.rpow_one, mul_comm]
    rw [h1, ← Real.rpow_add hDM_pos]; congr 1; ring
  calc (M₁ : ℝ) * (D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)
      ≤ (M₁ : ℝ) * (D₁ : ℝ) * ((4 : ℝ) ^ ((1 : ℝ) / 4) * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (-(1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    _ = (4 : ℝ) ^ ((1 : ℝ) / 4) * ((M₁ : ℝ) * (D₁ : ℝ) * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (-(1 : ℝ) / 4)) := by ring
    _ = (4 : ℝ) ^ ((1 : ℝ) / 4) * ((D₁ : ℝ) * (M₁ : ℝ)) ^ ((3 : ℝ) / 4) := by rw [hcomb]
    _ ≤ 2 * x ^ ((3 : ℝ) / 4) :=
        mul_le_mul h4_le2 (Real.rpow_le_rpow hDM_pos.le hDM_le_x (by norm_num)) (by positivity) (by norm_num)

private lemma dyadic_grossen_scale_le'' {x : ℝ} (hx : 0 ≤ x) {D₁ M₀ M₁ : ℕ}
    (hM₀ : 1 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁ : M₁ ≤ 2 * M₀)
    (hDM : D₁ * M₁ ≤ ⌊x⌋₊) :
    (M₁ : ℝ) * (M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 * x ^ ((3 : ℝ) / 4) := by
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (le_trans hM₀ hM₀₁)
  have hDM_le_x : (D₁ : ℝ) * (M₁ : ℝ) ≤ x := by
    have h1 : ((D₁ * M₁ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hDM
    exact (by simpa [Nat.cast_mul] using h1 : (D₁ : ℝ) * (M₁ : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx)
  have hratio : (M₁ : ℝ) / 2 ≤ (M₀ : ℝ) := by
    have : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁
    linarith
  have hrpow_le : (M₀ : ℝ) ^ (-(1 : ℝ) / 4) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * (M₁ : ℝ) ^ (-(1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hratio (by norm_num : (-(1 : ℝ) / 4) ≤ 0)
    rw [Real.div_rpow hM₁_pos.le (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have h2eq : (2 : ℝ) ^ (-(1 : ℝ) / 4) = ((2 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
      rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (by norm_num)]
    rw [h2eq, div_inv_eq_mul, mul_comm ((M₁ : ℝ) ^ (-(1 : ℝ) / 4))] at h1
    exact h1
  have h2_le2 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) / 4 ≤ 1)
    rwa [Real.rpow_one] at h1
  have hcomb : (M₁ : ℝ) * (M₁ : ℝ) ^ (-(1 : ℝ) / 4) = (M₁ : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 := (Real.rpow_add hM₁_pos (1 : ℝ) (-(1 : ℝ) / 4)).symm
    rw [Real.rpow_one] at h1
    rw [h1]; congr 1; ring
  calc (M₁ : ℝ) * (M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)
      ≤ (M₁ : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (M₁ : ℝ) ^ (-(1 : ℝ) / 4)) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hM₁_pos.le) (by positivity)
    _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * (((D₁ : ℝ) * (M₁ : ℝ)) ^ ((3 : ℝ) / 4)) := by
        rw [Real.mul_rpow (Nat.cast_nonneg D₁) hM₁_pos.le]
        calc _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * (((M₁ : ℝ) * (M₁ : ℝ) ^ (-(1 : ℝ) / 4)) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) := by ring
          _ = _ := by rw [hcomb]; ring
    _ ≤ 2 * x ^ ((3 : ℝ) / 4) :=
        mul_le_mul h2_le2 (Real.rpow_le_rpow (by positivity) hDM_le_x (by norm_num)) (by positivity) (by norm_num)

private lemma localSmooth_term_eq_sharp {δ_ang : ℝ} (hδ : 0 < δ_ang)
    (α : ℕ → ℝ) {w z : GaussianInt} (hcomp : IsCompPair w z) :
    (if δ_ang * Real.sqrt ((w * z).norm : ℝ) ≤ ((w * z).im : ℝ)
      then α z.norm.toNat / (2 * Real.sqrt ((w * z).im : ℝ))
      else 0) =
      α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) := by
  rcases hcomp with ⟨_, hre1, him1, _⟩
  set u : GaussianInt := w * z
  set N : ℝ := (u.norm : ℝ)
  set θ : ℝ := Complex.arg (u : ℂ)
  have hN_pos : 0 < N := by
    dsimp only [N]
    have : 1 ≤ u.norm := by rw [gnorm_eq]; nlinarith
    exact_mod_cast (by omega : 0 < u.norm)
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hnorm_u : ‖(u : ℂ)‖ = Real.sqrt N := norm_toComplex_eq_sqrt_norm' u
  have hsin_eq : Real.sin θ = (u.im : ℝ) / Real.sqrt N := by
    dsimp only [θ]; rw [Complex.sin_arg, gtoC_im', hnorm_u]
  have him_eq : (u.im : ℝ) = Real.sin θ * Real.sqrt N := by
    rw [hsin_eq, div_mul_cancel₀ _ hsqN_pos.ne']
  have hiff : δ_ang * Real.sqrt N ≤ (u.im : ℝ) ↔ δ_ang ≤ Real.sin θ := by
    rw [him_eq, mul_le_mul_iff_left₀ hsqN_pos]
  have hpow4 : (Real.sqrt (Real.sqrt N))⁻¹ = N ^ (-(1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le]
    congr 1; ring
  unfold sharpAngDensity
  by_cases hcond : δ_ang * Real.sqrt N ≤ (u.im : ℝ)
  · have hsin_ge : δ_ang ≤ Real.sin θ := hiff.mp hcond
    simp only [hcond, hsin_ge, ↓reduceIte]
    have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le hδ hsin_ge
    have hsq_im : Real.sqrt (u.im : ℝ) = Real.sqrt (Real.sin θ) * Real.sqrt (Real.sqrt N) := by
      rw [him_eq, Real.sqrt_mul hsin_pos.le]
    rw [hsq_im, ← hpow4]
    have h1 : Real.sqrt (Real.sin θ) ≠ 0 := (Real.sqrt_pos.mpr hsin_pos).ne'
    have h2 : Real.sqrt (Real.sqrt N) ≠ 0 := (Real.sqrt_pos.mpr hsqN_pos).ne'
    field_simp [h1, h2]
  · have hsin_lt : ¬ δ_ang ≤ Real.sin θ := fun h => hcond (hiff.mpr h)
    simp only [hcond, hsin_lt, ↓reduceIte, mul_zero]

private lemma smoothK_sub_scaled_local_eq {k : ℕ} {δ_ang : ℝ} (hδ : 0 < δ_ang)
    (D₀ D₁ : ℕ) (α : ℕ → ℝ) (w : GaussianInt) :
    fiSmoothInnerSumK k δ_ang D₀ D₁ α w -
      (1 / (2 * (2 ^ k : ℝ))) * fiLocalSmoothInnerSum δ_ang D₀ D₁ α w =
    ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z),
      (((if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℝ) else 0) * (4 * (2 ^ k : ℝ)) -
        1 / (2 * (2 ^ k : ℝ))) *
        (α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
          sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)))) := by
  let Sw := (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z)
  have hSK : fiSmoothInnerSumK k δ_ang D₀ D₁ α w =
      ∑ z ∈ Sw,
        (if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℝ) else 0) * (4 * (2 ^ k : ℝ)) *
          (α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
            sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ))) := by
    unfold fiSmoothInnerSumK
    have hfilt' : @Finset.filter _ (fun z => IsCompPairK k δ_ang w z) (fun z => Classical.propDecidable _) (gBoxAll D₀ D₁) =
        Sw.filter (fun z => δ_ang * Real.sqrt ((w * z).norm : ℝ) ≤ ((w * z).im : ℝ) ∧
          (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ)) := by
      ext z
      simp only [Sw, Finset.mem_filter]
      unfold IsCompPairK
      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
    rw [hfilt', Finset.sum_filter]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hcomp := (Finset.mem_filter.mp hz).2
    have hloc := localSmooth_term_eq_sharp hδ α hcomp
    by_cases hmod : (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ)
    · by_cases hang : δ_ang * Real.sqrt ((w * z).norm : ℝ) ≤ ((w * z).im : ℝ)
      · simp only [hang, hmod, and_self, ↓reduceIte, one_mul]
        simp only [hang, ↓reduceIte] at hloc
        rw [← hloc]; ring
      · simp only [hang, hmod, false_and, ↓reduceIte, one_mul]
        simp only [hang, ↓reduceIte] at hloc
        rw [← hloc, mul_zero]
    · simp only [hmod, and_false, ↓reduceIte, zero_mul]
  have hLoc : fiLocalSmoothInnerSum δ_ang D₀ D₁ α w =
      ∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) := by
    unfold fiLocalSmoothInnerSum
    have hfilt' : @Finset.filter _ (fun z => IsCompPair w z) (fun z => Classical.propDecidable _) (gBoxAll D₀ D₁) = Sw := by
      ext z; simp [Sw]
    rw [hfilt']
    refine Finset.sum_congr rfl fun z hz => localSmooth_term_eq_sharp hδ α (Finset.mem_filter.mp hz).2
  rw [hSK, hLoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => by ring

/-! ### Section 2: Per-`(w, k)` 2-Adic Character + Fejér + Grössencharacter Bounds -/

private lemma per_wk_ramp_err_le {x δ_ang ε : ℝ} {k D₀ D₁ M₀ : ℕ} {α : ℕ → ℝ} {w : GaussianInt}
    (hL_pos : 0 < Real.log x)
    (hδ0 : 0 < δ_ang) (hδ16 : δ_ang ≤ 1 / 16)
    (hsqrt_δ : Real.sqrt δ_ang = 1 / (Real.log x) ^ 22)
    (hε_eq : ε = 1 / (Real.log x) ^ 200) (hε0 : 0 < ε) (hεδ : ε ≤ δ_ang / 4)
    (hD₁_ge1 : 1 ≤ D₁) (hD₁_ge_log400 : (Real.log x) ^ 400 ≤ (D₁ : ℝ))
    (hα : PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α)
    (hw_ne : w ≠ 0)
    (hnorm_wz_le : ∀ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z),
      ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) ≤ ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) :
    |∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z),
        (((if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℝ) else 0) * (4 * (2 ^ k : ℝ)) -
          1 / (2 * (2 ^ k : ℝ))) *
          (α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
            (sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
             rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ)))))| ≤
      (60 * (2 ^ k : ℝ) / (Real.log x) ^ 178) *
        ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) := by
  let Sw := (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z)
  let S1 := (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z ∧
    Real.arcsin δ_ang ≤ Complex.arg ((w * z : GaussianInt) : ℂ) ∧
    Complex.arg ((w * z : GaussianInt) : ℂ) ≤ Real.arcsin δ_ang + ε)
  let S2 := (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z ∧
    Real.pi / 2 - ε ≤ Complex.arg ((w * z : GaussianInt) : ℂ) ∧
    Complex.arg ((w * z : GaussianInt) : ℂ) ≤ Real.pi / 2)
  have ha_pos : 0 < Real.arcsin δ_ang := by
    rw [← Real.arcsin_zero]; exact Real.arcsin_lt_arcsin (by norm_num) hδ0 (by linarith)
  have ha_le : Real.arcsin δ_ang ≤ Real.pi / 4 := by
    have h1 : Real.arcsin δ_ang ≤ Real.arcsin (1 / 2) := Real.arcsin_le_arcsin (by linarith)
    have h2 : Real.arcsin (1 / 2) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    linarith [Real.pi_pos]
  have hcard1 : (S1.card : ℝ) ≤ 4 * ε * (D₁ : ℝ) + 6 * Real.sqrt (D₁ : ℝ) + 2 := by
    have h := card_gBoxAll_sector_le (D₀ := D₀) hD₁_ge1 hw_ne ha_pos
      (by linarith [Real.pi_gt_three] : Real.arcsin δ_ang + ε ≤ Real.pi / 2)
      (by linarith : 0 < Real.arcsin δ_ang + ε - Real.arcsin δ_ang)
      (by linarith [Real.pi_gt_three] : Real.arcsin δ_ang + ε - Real.arcsin δ_ang ≤ Real.pi / 4)
    rw [add_sub_cancel_left] at h
    exact h
  have hcard2 : (S2.card : ℝ) ≤ 4 * ε * (D₁ : ℝ) + 6 * Real.sqrt (D₁ : ℝ) + 2 := by
    have h := card_gBoxAll_sector_le (D₀ := D₀) hD₁_ge1 hw_ne
      (by linarith [Real.pi_gt_three] : 0 < Real.pi / 2 - ε) le_rfl
      (by linarith : 0 < Real.pi / 2 - (Real.pi / 2 - ε))
      (by linarith [Real.pi_gt_three] : Real.pi / 2 - (Real.pi / 2 - ε) ≤ Real.pi / 4)
    rw [sub_sub_cancel] at h
    exact h
  have hcard_union : ((S1 ∪ S2).card : ℝ) ≤ 24 * ε * (D₁ : ℝ) := by
    have hcu : ((S1 ∪ S2).card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le S1 S2
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (D₁ : ℝ) := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg D₁)]; exact_mod_cast hD₁_ge1
    have hsq_le_εD : Real.sqrt (D₁ : ℝ) ≤ ε * (D₁ : ℝ) := by
      have h1 : (Real.log x) ^ 200 ≤ Real.sqrt (D₁ : ℝ) := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg D₁)]
        calc ((Real.log x) ^ 200) ^ 2 = (Real.log x) ^ 400 := by ring
          _ ≤ (D₁ : ℝ) := hD₁_ge_log400
      have h2 : (D₁ : ℝ) = Real.sqrt (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg D₁)).symm
      rw [hε_eq, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      calc Real.sqrt (D₁ : ℝ) * (Real.log x) ^ 200
          ≤ Real.sqrt (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = (D₁ : ℝ) := h2.symm
    linarith [hcu, hcard1, hcard2, hsq_ge1, hsq_le_εD]
  have hwt_le : ∀ z : GaussianInt,
      |(if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℝ) else 0) * (4 * (2 ^ k : ℝ)) -
        1 / (2 * (2 ^ k : ℝ))| ≤ 5 * (2 ^ k : ℝ) := by
    intro z
    have h2k_ge1 : (1 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hinv_nn : (0 : ℝ) ≤ 1 / (2 * (2 ^ k : ℝ)) := by positivity
    have hinv_le : 1 / (2 * (2 ^ k : ℝ)) ≤ (2 ^ k : ℝ) := by
      have h1 : 1 / (2 * (2 ^ k : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hterm_le : ∀ z ∈ Sw,
      |((if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℝ) else 0) * (4 * (2 ^ k : ℝ)) -
          1 / (2 * (2 ^ k : ℝ))) *
        (α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
          (sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
           rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ))))| ≤
      if z ∈ S1 ∪ S2 then
        (5 * (2 ^ k : ℝ)) * (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (1 / (2 * Real.sqrt δ_ang)))
      else 0 := by
    intro z hz
    have hzB := (Finset.mem_filter.mp hz).1
    have hcomp := (Finset.mem_filter.mp hz).2
    have harg := arg_mem_Ioo_firstQuad hcomp.2.1 hcomp.2.2.1
    have hsh := abs_sharp_sub_rampProfile2Pi_le hδ0 hδ16 hε0 hεδ harg.1 harg.2
    have hmem_iff : z ∈ S1 ∪ S2 ↔
        (Real.arcsin δ_ang ≤ Complex.arg ((w * z : GaussianInt) : ℂ) ∧
          Complex.arg ((w * z : GaussianInt) : ℂ) ≤ Real.arcsin δ_ang + ε) ∨
        (Real.pi / 2 - ε ≤ Complex.arg ((w * z : GaussianInt) : ℂ) ∧
          Complex.arg ((w * z : GaussianInt) : ℂ) ≤ Real.pi / 2) := by
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩); exact Or.inl h; exact Or.inr h
      · rintro (h | h); exact Or.inl ⟨hzB, hcomp, h⟩; exact Or.inr ⟨hzB, hcomp, h⟩
    have hwz_nn : 0 ≤ ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) :=
      Real.rpow_nonneg (by exact_mod_cast gnorm_nonneg _) _
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hwz_nn]
    by_cases hmem : z ∈ S1 ∪ S2
    · simp only [hmem, ↓reduceIte]
      have hm := hmem_iff.mp hmem
      simp only [hm, ↓reduceIte] at hsh
      have hinner : |α z.norm.toNat| * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
            |sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
             rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ))| ≤
          ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (1 / (2 * Real.sqrt δ_ang)) := by
        calc _ ≤ 1 * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (1 / (2 * Real.sqrt δ_ang)) :=
              mul_le_mul (mul_le_mul (hα.bound _) (hnorm_wz_le z hz) hwz_nn zero_le_one)
                hsh (abs_nonneg _) (by positivity)
          _ = _ := by ring
      exact mul_le_mul (hwt_le z) hinner (by positivity) (by positivity)
    · simp only [hmem, ↓reduceIte]
      have hnm : ¬ ((Real.arcsin δ_ang ≤ Complex.arg ((w * z : GaussianInt) : ℂ) ∧
          Complex.arg ((w * z : GaussianInt) : ℂ) ≤ Real.arcsin δ_ang + ε) ∨
        (Real.pi / 2 - ε ≤ Complex.arg ((w * z : GaussianInt) : ℂ) ∧
          Complex.arg ((w * z : GaussianInt) : ℂ) ≤ Real.pi / 2)) := fun h => hmem (hmem_iff.mpr h)
      simp only [hnm, ↓reduceIte] at hsh
      have h0 : |sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
          rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ))| = 0 :=
        le_antisymm hsh (abs_nonneg _)
      rw [h0, mul_zero, mul_zero]
  have hsub_u : S1 ∪ S2 ⊆ Sw := by
    intro z hz
    rcases Finset.mem_union.mp hz with h1 | h2
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h1).2.1⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).1, (Finset.mem_filter.mp h2).2.1⟩
  calc _ ≤ ∑ z ∈ Sw,
          |((if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℝ) else 0) * (4 * (2 ^ k : ℝ)) -
              1 / (2 * (2 ^ k : ℝ))) *
            (α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
              (sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
               rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ))))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ Sw, if z ∈ S1 ∪ S2 then
          (5 * (2 ^ k : ℝ)) * (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (1 / (2 * Real.sqrt δ_ang)))
        else 0 := Finset.sum_le_sum hterm_le
    _ = ((S1 ∪ S2).card : ℝ) *
          ((5 * (2 ^ k : ℝ)) * (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (1 / (2 * Real.sqrt δ_ang)))) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_u,
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ (24 * ε * (D₁ : ℝ)) *
          ((5 * (2 ^ k : ℝ)) * (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (1 / (2 * Real.sqrt δ_ang)))) :=
        mul_le_mul_of_nonneg_right hcard_union (by positivity)
    _ = (60 * (2 ^ k : ℝ) / (Real.log x) ^ 178) *
          ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) := by
        rw [hε_eq, hsqrt_δ]
        field_simp [hL_pos.ne']; ring

private lemma per_w_char_ramp_sum_le {x δ_ang ε η C_gross : ℝ} {k K D₀ D₁ M₀ : ℕ}
    {α : ℕ → ℝ} {w : GaussianInt}
    (hL_pos : 0 < Real.log x) (hL1 : 1 ≤ Real.log x)
    (hδ0 : 0 < δ_ang) (hδ16 : δ_ang ≤ 1 / 16)
    (hδ_neg_half : δ_ang ^ (-(1 : ℝ) / 2) = (Real.log x) ^ 22)
    (hε_eq : ε = 1 / (Real.log x) ^ 200) (hε0 : 0 < ε) (hεδ : ε ≤ δ_ang / 4)
    (hη_eq : η = 1 / (Real.log x) ^ 330) (hη0 : 0 < η) (hη_le : η ≤ Real.pi / 4)
    (hK_le : (K : ℝ) ≤ (Real.log x) ^ 460) (hK1_ge : (Real.log x) ^ 460 ≤ ((K + 1 : ℕ) : ℝ))
    (hC_gross : 0 < C_gross)
    (hD₀_ge2 : 2 ≤ D₀) (hD₁_ge1 : 1 ≤ D₁) (hM₀ : 1 ≤ M₀)
    (hα : PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α)
    (hw_odd : Odd w.norm) (hw_lo : (M₀ : ℤ) ≤ w.norm)
    (χ : GaussianChen.GaussianChar (qTwoAdic k)) (_hχ_ne : χ ≠ 1)
    (hgross : ∀ (m : ℤ), IsCompatibleGrossenChar χ m → |(m : ℝ)| ≤ (Real.log x) ^ (500 : ℝ) →
      ‖∑ z₀ ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
          (α z₀.norm.toNat : ℂ) * (((z₀.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            gGrossenCharM χ m z₀‖ ≤
        C_gross * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ (600 : ℝ)) :
    ‖∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z),
        (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          (rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ)) : ℂ) *
          GaussianChen.gCharEval χ (w * z)‖ ≤
      (72 / (Real.log x) ^ 108) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
      (12 * C_gross / (Real.log x) ^ 118) * ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) := by
  let Sw := (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z)
  let Allw := (gBoxAll D₀ D₁).filter (fun z => IsPrimitive (w * z))
  have hw_pos : 1 ≤ w.norm := le_trans (by exact_mod_cast hM₀) hw_lo
  -- Extend sum from `Sw` to `Allw` since `rampProfile2Pi δ_ang ε (arg (w * z)) = 0` outside Q1
  have hSw_sub : Sw ⊆ Allw := fun z hz =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.1⟩
  have hext : (∑ z ∈ Sw,
      (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
        (rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ)) : ℂ) *
        GaussianChen.gCharEval χ (w * z)) =
      ∑ z ∈ Allw,
        (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          (rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ)) : ℂ) *
          GaussianChen.gCharEval χ (w * z) := by
    refine Finset.sum_subset hSw_sub fun z hzAll hzNot => ?_
    rcases Finset.mem_filter.mp hzAll with ⟨hzBox, hprim_wz⟩
    rcases mem_gBoxAll_iff.mp hzBox with ⟨_, hz_odd, hz_lo, _⟩
    have hnorm_wz : 2 ≤ (w * z).norm := by
      rw [Zsqrtd.norm_mul]
      have hz2 : (2 : ℤ) ≤ z.norm := le_trans (by exact_mod_cast hD₀_ge2) hz_lo
      calc (2 : ℤ) = 1 * 2 := by norm_num
        _ ≤ w.norm * z.norm := mul_le_mul hw_pos hz2 (by norm_num) (by omega)
    have hre_ne : (w * z).re ≠ 0 := by
      intro h0
      have hg : Int.gcd (w * z).re (w * z).im = 1 := hprim_wz
      rw [h0] at hg
      have him1 : (w * z).im.natAbs = 1 := by simpa [Int.gcd] using hg
      have him_sq : (w * z).im ^ 2 = 1 := by
        have h1 : ((w * z).im.natAbs : ℤ) ^ 2 = (w * z).im ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
        rw [← h1, him1]; norm_num
      have hnorm1 : (w * z).norm = 1 := by rw [gnorm_eq, h0, him_sq]; norm_num
      omega
    have him_ne : (w * z).im ≠ 0 := by
      intro h0
      have hg : Int.gcd (w * z).re (w * z).im = 1 := hprim_wz
      rw [h0] at hg
      have hre1 : (w * z).re.natAbs = 1 := by simpa [Int.gcd] using hg
      have hre_sq : (w * z).re ^ 2 = 1 := by
        have h1 : ((w * z).re.natAbs : ℤ) ^ 2 = (w * z).re ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
        rw [← h1, hre1]; norm_num
      have hnorm1 : (w * z).norm = 1 := by rw [gnorm_eq, h0, hre_sq]; norm_num
      omega
    have hnot_q1 : ¬ (1 ≤ (w * z).re ∧ 1 ≤ (w * z).im) := by
      rintro ⟨h1, h2⟩
      apply hzNot
      refine Finset.mem_filter.mpr ⟨hzBox, hprim_wz, h1, h2, ?_⟩
      rw [Zsqrtd.norm_mul]
      exact Int.odd_mul.mpr ⟨hw_odd, hz_odd⟩
    rw [rampProfile2Pi_eq_zero_of_not_firstQuad hδ0 hδ16 hε0 hεδ hre_ne him_ne hnot_q1]
    simp
  -- Rescaled `π/2`-periodic profile `h_prof v = rampProfile2Pi δ_ang ε (4 * v)`
  let h_prof : ℝ → ℝ := fun v => rampProfile2Pi δ_ang ε (4 * v)
  let P_K : ℝ → ℝ := fun θ =>
    (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), h_prof u * fejer4 K (θ / 4 - u)
  have hh_per : ∀ v, h_prof (v + Real.pi / 2) = h_prof v := by
    intro v; dsimp only [h_prof]
    rw [show 4 * (v + Real.pi / 2) = 4 * v + 2 * Real.pi by ring]
    exact rampProfile2Pi_periodic δ_ang ε (4 * v)
  have hh_bd : ∀ v, |h_prof v| ≤ δ_ang ^ (-(1 : ℝ) / 2) := fun v =>
    rampProfile2Pi_abs_le hδ0 hδ16 hε0 hεδ (4 * v)
  have hh_lip : ∀ v₁ v₂, |h_prof v₁ - h_prof v₂| ≤ (4 * (δ_ang ^ (-(1 : ℝ) / 2) / ε)) * |v₁ - v₂| := by
    intro v₁ v₂
    have h1 := rampProfile2Pi_lipschitz hδ0 hδ16 hε0 hεδ (4 * v₁) (4 * v₂)
    have h2 : |4 * v₁ - 4 * v₂| = 4 * |v₁ - v₂| := by
      rw [show 4 * v₁ - 4 * v₂ = 4 * (v₁ - v₂) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [h2] at h1
    linarith
  have hh_cont : Continuous h_prof := by
    rw [Metric.continuous_iff]
    intro v r hr
    set L := 4 * (δ_ang ^ (-(1 : ℝ) / 2) / ε)
    have hL_nn : 0 ≤ L := by positivity
    refine ⟨r / (L + 1), div_pos hr (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have h1 := hh_lip y v
    have h2 : L * |y - v| < (L + 1) * (r / (L + 1)) := by
      have : L * |y - v| ≤ (L + 1) * |y - v| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have h3 : (L + 1) * |y - v| < (L + 1) * (r / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
      linarith
    have h3 : (L + 1) * (r / (L + 1)) = r := mul_div_cancel₀ r (by linarith)
    linarith
  -- Split `rampProfile2Pi = (rampProfile2Pi - P_K) + P_K` on `Allw`
  have hsplit : (∑ z ∈ Allw,
      (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
        (rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ)) : ℂ) *
        GaussianChen.gCharEval χ (w * z)) =
      (∑ z ∈ Allw,
        (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          ((rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ)) -
            P_K (Complex.arg ((w * z : GaussianInt) : ℂ)) : ℝ) : ℂ) *
          GaussianChen.gCharEval χ (w * z)) +
      (∑ z ∈ Allw,
        (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          (P_K (Complex.arg ((w * z : GaussianInt) : ℂ)) : ℂ) *
          GaussianChen.gCharEval χ (w * z)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by rw [Complex.ofReal_sub]; ring
  -- Bound Part 1: Fejér approximation error on `Allw`
  have hPart1 : ‖∑ z ∈ Allw,
      (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
        ((rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ)) -
          P_K (Complex.arg ((w * z : GaussianInt) : ℂ)) : ℝ) : ℂ) *
        GaussianChen.gCharEval χ (w * z)‖ ≤
      (72 / (Real.log x) ^ 108) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) := by
    have hconv_pt : ∀ θ : ℝ, |rampProfile2Pi δ_ang ε θ - P_K θ| ≤ 8 / (Real.log x) ^ 108 := by
      intro θ
      have h := fejer4_conv_approx (h := h_prof)
        (L := 4 * (δ_ang ^ (-(1 : ℝ) / 2) / ε)) (M := δ_ang ^ (-(1 : ℝ) / 2))
        (by positivity) (by positivity) hh_per hh_bd hh_lip K hη0 hη_le (θ / 4)
      have hh_val : h_prof (θ / 4) = rampProfile2Pi δ_ang ε θ := by
        dsimp only [h_prof]; congr 1; ring
      rw [hh_val] at h
      rw [abs_sub_comm]
      have hterm1 : 4 * (δ_ang ^ (-(1 : ℝ) / 2) / ε) * η = 4 / (Real.log x) ^ 108 := by
        rw [hδ_neg_half, hε_eq, hη_eq]; field_simp [hL_pos.ne']
      have hterm2 : 4 * δ_ang ^ (-(1 : ℝ) / 2) / (((K + 1 : ℕ) : ℝ) * η) ≤ 4 / (Real.log x) ^ 108 := by
        rw [hδ_neg_half]
        have hden : (Real.log x) ^ 130 ≤ ((K + 1 : ℕ) : ℝ) * η := by
          rw [hη_eq]
          have hmul := mul_le_mul_of_nonneg_right hK1_ge (by positivity : (0 : ℝ) ≤ 1 / (Real.log x) ^ 330)
          have heq : (Real.log x) ^ 460 * (1 / (Real.log x) ^ 330) = (Real.log x) ^ 130 := by
            field_simp [hL_pos.ne']
          linarith [hmul, heq]
        calc 4 * (Real.log x) ^ 22 / (((K + 1 : ℕ) : ℝ) * η)
            ≤ 4 * (Real.log x) ^ 22 / (Real.log x) ^ 130 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = 4 / (Real.log x) ^ 108 := by field_simp [hL_pos.ne']
      have h8 : 4 / (Real.log x) ^ 108 + 4 / (Real.log x) ^ 108 = 8 / (Real.log x) ^ 108 := by ring
      change |P_K θ - rampProfile2Pi δ_ang ε θ| ≤ _ at h
      linarith [h, hterm1, hterm2, h8]
    have hAll_card : (Allw.card : ℝ) ≤ 9 * (D₁ : ℝ) := by
      have h1 : Allw.card ≤ (gDisk D₁).card := Finset.card_le_card fun z hz =>
        mem_gDisk_of_norm_le (mem_gBoxAll_iff.mp (Finset.mem_filter.mp hz).1).2.2.2
      exact_mod_cast h1.trans (card_gDisk_le D₁ hD₁_ge1)
    calc _ ≤ ∑ z ∈ Allw,
            ‖(α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              ((rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ)) -
                P_K (Complex.arg ((w * z : GaussianInt) : ℂ)) : ℝ) : ℂ) *
              GaussianChen.gCharEval χ (w * z)‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ Allw, (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (8 / (Real.log x) ^ 108)) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hz_lo := (mem_gBoxAll_iff.mp (Finset.mem_filter.mp hz).1).2.2.1
          have hprod_ge : (D₀ : ℝ) * (M₀ : ℝ) ≤ ((w * z).norm : ℝ) := by
            rw [Zsqrtd.norm_mul, Int.cast_mul]
            have h1 : (D₀ : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast hz_lo
            have h2 : (M₀ : ℝ) ≤ (w.norm : ℝ) := by exact_mod_cast hw_lo
            calc (D₀ : ℝ) * (M₀ : ℝ) = (M₀ : ℝ) * (D₀ : ℝ) := mul_comm _ _
              _ ≤ (w.norm : ℝ) * (z.norm : ℝ) :=
                mul_le_mul h2 h1 (Nat.cast_nonneg D₀) (le_trans (Nat.cast_nonneg M₀) h2)
          have hDM0_pos : (0 : ℝ) < (D₀ : ℝ) * (M₀ : ℝ) :=
            mul_pos (by exact_mod_cast (by omega : 0 < D₀)) (by exact_mod_cast (by omega : 0 < M₀))
          have hnorm_le := Real.rpow_le_rpow_of_nonpos hDM0_pos hprod_ge (by norm_num : -(1 : ℝ) / 4 ≤ 0)
          have hwz_nn : 0 ≤ ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) :=
            Real.rpow_nonneg (by exact_mod_cast gnorm_nonneg _) _
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hwz_nn]
          have hch : ‖GaussianChen.gCharEval χ (w * z)‖ ≤ 1 :=
            GaussianChen.norm_gCharEval_le_one (qTwoAdic_ne_zero k) χ (w * z)
          calc _ ≤ (1 * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (8 / (Real.log x) ^ 108)) * 1 :=
                mul_le_mul
                  (mul_le_mul (mul_le_mul (hα.bound _) hnorm_le hwz_nn zero_le_one)
                    (hconv_pt _) (abs_nonneg _) (by positivity))
                  hch (norm_nonneg _) (by positivity)
            _ = _ := by ring
      _ = (Allw.card : ℝ) * (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (8 / (Real.log x) ^ 108)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 * (D₁ : ℝ)) * (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (8 / (Real.log x) ^ 108)) :=
          mul_le_mul_of_nonneg_right hAll_card (by positivity)
      _ = (72 / (Real.log x) ^ 108) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) := by ring
  -- Bound Part 2: Trig-poly expansion + 4-unit collapse + `TypeIIPrimeGrossenFI`
  have hPart2 : ‖∑ z ∈ Allw,
      (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
        (P_K (Complex.arg ((w * z : GaussianInt) : ℂ)) : ℂ) *
        GaussianChen.gCharEval χ (w * z)‖ ≤
      (12 * C_gross / (Real.log x) ^ 118) * ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) := by
    have hP_eq : (∑ z ∈ Allw,
        (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          (P_K (Complex.arg ((w * z : GaussianInt) : ℂ)) : ℂ) *
          GaussianChen.gCharEval χ (w * z)) =
        ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          fejerCoeff h_prof K m *
            ∑ z ∈ Allw,
              (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                gGrossenCharM χ m (w * z) := by
      have hinner : ∀ z ∈ Allw,
          (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            (P_K (Complex.arg ((w * z : GaussianInt) : ℂ)) : ℂ) *
            GaussianChen.gCharEval χ (w * z) =
          ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            fejerCoeff h_prof K m *
              ((α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                gGrossenCharM χ m (w * z)) := by
        intro z hz
        have hz_lo := (mem_gBoxAll_iff.mp (Finset.mem_filter.mp hz).1).2.2.1
        have hwz_ne : (w * z : GaussianInt) ≠ 0 := by
          intro h0
          have h1 : (w * z).norm = 0 := by rw [h0, Zsqrtd.norm_zero]
          rw [Zsqrtd.norm_mul] at h1
          have hz2 : (2 : ℤ) ≤ z.norm := le_trans (by exact_mod_cast hD₀_ge2) hz_lo
          have hge2 : (2 : ℤ) ≤ w.norm * z.norm := by
            calc (2 : ℤ) = 1 * 2 := by norm_num
              _ ≤ w.norm * z.norm := mul_le_mul hw_pos hz2 (by norm_num) (by omega)
          omega
        have hwzc_ne : ((w * z : GaussianInt) : ℂ) ≠ 0 :=
          (gaussianInt_toComplex_eq_zero_iff (w * z)).not.mpr hwz_ne
        have hpoly := fejer4_conv_eq_trig_poly h_prof hh_cont K (Complex.arg ((w * z : GaussianInt) : ℂ) / 4)
        change (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          ((2 / Real.pi * ∫ u in (0 : ℝ)..(Real.pi / 2),
              h_prof u * fejer4 K (Complex.arg ((w * z : GaussianInt) : ℂ) / 4 - u) : ℝ) : ℂ) *
          GaussianChen.gCharEval χ (w * z) = _
        rw [hpoly, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hexp : Complex.exp (4 * (m : ℂ) * Complex.I * ((Complex.arg ((w * z : GaussianInt) : ℂ) / 4 : ℝ) : ℂ)) =
            gAngCharM m (w * z) := by
          unfold gAngCharM
          rw [gComplexAngCharM_eq_exp_arg hwzc_ne]
          congr 1; push_cast; ring
        rw [hexp]
        unfold gGrossenCharM
        ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
    rw [hP_eq]
    have hw_rpow_le : (w.norm : ℝ) ^ (-(1 : ℝ) / 4) ≤ (M₀ : ℝ) ^ (-(1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < M₀)) (by exact_mod_cast hw_lo) (by norm_num)
    have hK_ge1_bound : ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) ≤ 3 * (Real.log x) ^ 460 := by
      have hcard : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by rw [Int.card_Icc]; omega
      have h1 : (1 : ℝ) ≤ (Real.log x) ^ 460 := one_le_pow₀ hL1
      rw [hcard]; push_cast; linarith
    calc _ ≤ ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            ‖fejerCoeff h_prof K m *
              ∑ z ∈ Allw,
                (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                  gGrossenCharM χ m (w * z)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            ((Real.log x) ^ 22 *
              (4 * (M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (C_gross * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ (600 : ℝ)))) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [norm_mul, sum_gBoxAll_primitive_grossenM_collapse hD₀_ge2 α hw_pos χ m]
          split_ifs with hcompat
          · have hfc : ‖fejerCoeff h_prof K m‖ ≤ (Real.log x) ^ 22 := by
              rw [← hδ_neg_half]
              exact norm_fejerCoeff_le (by positivity) hh_cont hh_bd K m
            have hm_le : |(m : ℝ)| ≤ (Real.log x) ^ (500 : ℝ) := by
              rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
              have hm_abs : |(m : ℝ)| ≤ (K : ℝ) := abs_le.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
              have hpow_le : (Real.log x) ^ 460 ≤ (Real.log x) ^ (500 : ℝ) := by
                rw [show (500 : ℝ) = ((500 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                exact pow_le_pow_right₀ hL1 (by norm_num)
              exact hm_abs.trans (hK_le.trans hpow_le)
            have hgr := hgross m hcompat hm_le
            have hwang : ‖((((w.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * gGrossenCharM χ m w)‖ ≤
                (M₀ : ℝ) ^ (-(1 : ℝ) / 4) := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
              exact (mul_le_of_le_one_right (by positivity)
                (norm_gGrossenCharM_le_one (qTwoAdic_ne_zero k) χ m w)).trans hw_rpow_le
            have h4norm : ‖(4 : ℂ)‖ = 4 := by norm_num
            rw [norm_mul, norm_mul, h4norm]
            exact mul_le_mul hfc
              (mul_le_mul (mul_le_mul_of_nonneg_left hwang (by norm_num)) hgr (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
          · rw [norm_zero, mul_zero]; positivity
      _ = ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) *
            ((Real.log x) ^ 22 *
              (4 * (M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (C_gross * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ (600 : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (Real.log x) ^ 460) *
            ((Real.log x) ^ 22 *
              (4 * (M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (C_gross * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ (600 : ℝ)))) :=
          mul_le_mul_of_nonneg_right hK_ge1_bound (by positivity)
      _ = (12 * C_gross / (Real.log x) ^ 118) * ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) := by
          rw [show (600 : ℝ) = ((600 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hL_pos.ne']; ring
  rw [hext, hsplit]
  exact (norm_add_le _ _).trans (by linarith [hPart1, hPart2])

private lemma per_wk_smooth_diff_le {x δ_ang ε η C_gross : ℝ} {k K D₀ D₁ M₀ : ℕ}
    {α : ℕ → ℝ} {w : GaussianInt}
    (hL_pos : 0 < Real.log x) (hL1 : 1 ≤ Real.log x)
    (hδ0 : 0 < δ_ang) (hδ16 : δ_ang ≤ 1 / 16)
    (hsqrt_δ : Real.sqrt δ_ang = 1 / (Real.log x) ^ 22)
    (hδ_neg_half : δ_ang ^ (-(1 : ℝ) / 2) = (Real.log x) ^ 22)
    (hε_eq : ε = 1 / (Real.log x) ^ 200) (hε0 : 0 < ε) (hεδ : ε ≤ δ_ang / 4)
    (hη_eq : η = 1 / (Real.log x) ^ 330) (hη0 : 0 < η) (hη_le : η ≤ Real.pi / 4)
    (hK_le : (K : ℝ) ≤ (Real.log x) ^ 460) (hK1_ge : (Real.log x) ^ 460 ≤ ((K + 1 : ℕ) : ℝ))
    (hC_gross : 0 < C_gross)
    (hD₀_ge2 : 2 ≤ D₀) (hD₁_ge1 : 1 ≤ D₁) (hD₁_ge_log400 : (Real.log x) ^ 400 ≤ (D₁ : ℝ))
    (hM₀ : 1 ≤ M₀)
    (hα : PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α)
    (hw_odd : Odd w.norm) (hw_lo : (M₀ : ℤ) ≤ w.norm)
    (hgross : ∀ (χ : GaussianChen.GaussianChar (qTwoAdic k)), χ ≠ 1 →
      ∀ (m : ℤ), IsCompatibleGrossenChar χ m → |(m : ℝ)| ≤ (Real.log x) ^ (500 : ℝ) →
      ‖∑ z₀ ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
          (α z₀.norm.toNat : ℂ) * (((z₀.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            gGrossenCharM χ m z₀‖ ≤
        C_gross * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ (600 : ℝ)) :
    |fiSmoothInnerSumK k δ_ang D₀ D₁ α w -
      (1 / (2 * (2 ^ k : ℝ))) * fiLocalSmoothInnerSum δ_ang D₀ D₁ α w| ≤
      (60 * (2 ^ k : ℝ) / (Real.log x) ^ 178 + 1152 * (8 ^ k : ℝ) / (Real.log x) ^ 108) *
        ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
      (192 * C_gross * (8 ^ k : ℝ) / (Real.log x) ^ 118) *
        ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) := by
  let Sw := (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z)
  have hw_pos : 1 ≤ w.norm := le_trans (by exact_mod_cast hM₀) hw_lo
  have hw_ne : w ≠ 0 := fun h0 => by rw [h0, gnorm_eq] at hw_pos; norm_num at hw_pos
  have hnorm_wz_le : ∀ z ∈ Sw,
      ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) ≤ ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) := by
    intro z hz
    have hz_lo := (mem_gBoxAll_iff.mp (Finset.mem_filter.mp hz).1).2.2.1
    have hprod_ge : (D₀ : ℝ) * (M₀ : ℝ) ≤ ((w * z).norm : ℝ) := by
      rw [Zsqrtd.norm_mul, Int.cast_mul]
      have h1 : (D₀ : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast hz_lo
      have h2 : (M₀ : ℝ) ≤ (w.norm : ℝ) := by exact_mod_cast hw_lo
      calc (D₀ : ℝ) * (M₀ : ℝ) = (M₀ : ℝ) * (D₀ : ℝ) := mul_comm _ _
        _ ≤ (w.norm : ℝ) * (z.norm : ℝ) :=
          mul_le_mul h2 h1 (Nat.cast_nonneg D₀) (le_trans (Nat.cast_nonneg M₀) h2)
    have hDM0_pos : (0 : ℝ) < (D₀ : ℝ) * (M₀ : ℝ) :=
      mul_pos (by exact_mod_cast (by omega : 0 < D₀)) (by exact_mod_cast (by omega : 0 < M₀))
    exact Real.rpow_le_rpow_of_nonpos hDM0_pos hprod_ge (by norm_num)
  -- Split `sharp = (sharp - ramp) + ramp`
  have hsplit : fiSmoothInnerSumK k δ_ang D₀ D₁ α w -
        (1 / (2 * (2 ^ k : ℝ))) * fiLocalSmoothInnerSum δ_ang D₀ D₁ α w =
      (∑ z ∈ Sw,
        (((if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℝ) else 0) * (4 * (2 ^ k : ℝ)) -
          1 / (2 * (2 ^ k : ℝ))) *
          (α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
            (sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
             rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ)))))) +
      (∑ z ∈ Sw,
        (((if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℝ) else 0) * (4 * (2 ^ k : ℝ)) -
          1 / (2 * (2 ^ k : ℝ))) *
          (α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
            rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ))))) := by
    rw [smoothK_sub_scaled_local_eq hδ0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  have hRampErr := per_wk_ramp_err_le (k := k) hL_pos hδ0 hδ16 hsqrt_δ hε_eq hε0 hεδ
    hD₁_ge1 hD₁_ge_log400 hα hw_ne hnorm_wz_le
  -- Bound the ramp sum via exact character orthogonality mod `qTwoAdic k`
  have hCharSum : |∑ z ∈ Sw,
      (((if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℝ) else 0) * (4 * (2 ^ k : ℝ)) -
        1 / (2 * (2 ^ k : ℝ))) *
        (α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
          rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ))))| ≤
      (1152 * (8 ^ k : ℝ) / (Real.log x) ^ 108) *
        ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
      (192 * C_gross * (8 ^ k : ℝ) / (Real.log x) ^ 118) *
        ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) := by
    let _ : Fintype (GaussianChen.GaussianChar (qTwoAdic k)) :=
      GaussianChen.fintypeGaussianChar (qTwoAdic_ne_zero k)
    have hnorm_eq : |∑ z ∈ Sw,
        (((if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℝ) else 0) * (4 * (2 ^ k : ℝ)) -
          1 / (2 * (2 ^ k : ℝ))) *
          (α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
            rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ))))| =
        ‖((∑ z ∈ Sw,
          (((if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℝ) else 0) * (4 * (2 ^ k : ℝ)) -
            1 / (2 * (2 ^ k : ℝ))) *
            (α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
              rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ)))) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hC_eq : ((∑ z ∈ Sw,
        (((if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℝ) else 0) * (4 * (2 ^ k : ℝ)) -
          1 / (2 * (2 ^ k : ℝ))) *
          (α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
            rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ)))) : ℝ) : ℂ) =
        ((4 * (2 ^ k : ℂ)) / (GaussianChen.gPhi (qTwoAdic k) : ℂ)) *
          ∑ χ ∈ Finset.univ.erase (1 : GaussianChen.GaussianChar (qTwoAdic k)),
            (∑ r ∈ twoAdicClassSet k, χ⁻¹ r) *
              ∑ z ∈ Sw,
                (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                  (rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ)) : ℂ) *
                  GaussianChen.gCharEval χ (w * z) := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ z ∈ Sw,
          ((((if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℝ) else 0) * (4 * (2 ^ k : ℝ)) -
            1 / (2 * (2 ^ k : ℝ))) *
            (α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
              rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ))) : ℝ) : ℂ) =
          ((4 * (2 ^ k : ℂ)) / (GaussianChen.gPhi (qTwoAdic k) : ℂ)) *
            ∑ χ ∈ Finset.univ.erase (1 : GaussianChen.GaussianChar (qTwoAdic k)),
              (∑ r ∈ twoAdicClassSet k, χ⁻¹ r) *
                ((α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                  (rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ)) : ℂ) *
                  GaussianChen.gCharEval χ (w * z)) := by
        intro z hz
        have hodd_wz : Odd (w * z).norm := (Finset.mem_filter.mp hz).2.2.2.2
        have horth := twoAdic_indicator_eq_char_sum k hodd_wz
        have hwtC : ((((if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℝ) else 0) * (4 * (2 ^ k : ℝ)) -
              1 / (2 * (2 ^ k : ℝ)) : ℝ) : ℂ)) =
            ((4 * (2 ^ k : ℂ)) / (GaussianChen.gPhi (qTwoAdic k) : ℂ)) *
              ∑ χ ∈ Finset.univ.erase (1 : GaussianChen.GaussianChar (qTwoAdic k)),
                (∑ r ∈ twoAdicClassSet k, χ⁻¹ r) * GaussianChen.gCharEval χ (w * z) := by
          have hindC : (((if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ)) =
              (if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℂ) else 0) := by
            split_ifs <;> simp
          push_cast
          rw [hindC, horth]
          have h2k_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
          have h4k_eq : ((4 : ℂ) ^ k) = (2 : ℂ) ^ k * (2 : ℂ) ^ k := by rw [← mul_pow]; norm_num
          have hcancel : (1 / ((8 * 4 ^ k : ℕ) : ℂ)) * (4 * (2 : ℂ) ^ k) = 1 / (2 * (2 : ℂ) ^ k) := by
            push_cast; rw [h4k_eq]; field_simp [h2k_ne]; ring
          calc (1 / ((8 * 4 ^ k : ℕ) : ℂ) +
                1 / (GaussianChen.gPhi (qTwoAdic k) : ℂ) *
                  ∑ χ ∈ Finset.univ.erase (1 : GaussianChen.GaussianChar (qTwoAdic k)),
                    (∑ r ∈ twoAdicClassSet k, χ⁻¹ r) * GaussianChen.gCharEval χ (w * z)) *
                (4 * (2 : ℂ) ^ k) - 1 / (2 * (2 : ℂ) ^ k)
              = ((1 / ((8 * 4 ^ k : ℕ) : ℂ)) * (4 * (2 : ℂ) ^ k) - 1 / (2 * (2 : ℂ) ^ k)) +
                ((4 * (2 : ℂ) ^ k) / (GaussianChen.gPhi (qTwoAdic k) : ℂ)) *
                  ∑ χ ∈ Finset.univ.erase (1 : GaussianChen.GaussianChar (qTwoAdic k)),
                    (∑ r ∈ twoAdicClassSet k, χ⁻¹ r) * GaussianChen.gCharEval χ (w * z) := by ring
            _ = _ := by rw [hcancel, sub_self, zero_add]
        rw [Complex.ofReal_mul, hwtC]
        push_cast
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun χ _ => by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun χ _ => (Finset.mul_sum _ _ _).symm
    rw [hnorm_eq, hC_eq, norm_mul, norm_div]
    have hphi_pos : (0 : ℝ) < (GaussianChen.gPhi (qTwoAdic k) : ℝ) := by
      rw [gPhi_qTwoAdic]; positivity
    have hnum_norm : ‖(4 * (2 ^ k : ℂ))‖ = 4 * (2 ^ k : ℝ) := by
      rw [norm_mul, norm_pow]; norm_num
    have hden_norm : ‖(GaussianChen.gPhi (qTwoAdic k) : ℂ)‖ = (GaussianChen.gPhi (qTwoAdic k) : ℝ) :=
      Complex.norm_natCast _
    rw [hnum_norm, hden_norm]
    set B := (72 / (Real.log x) ^ 108) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
      (12 * C_gross / (Real.log x) ^ 118) * ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4))
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hcard_char : ((Finset.univ.erase (1 : GaussianChen.GaussianChar (qTwoAdic k))).card : ℝ) ≤
        (GaussianChen.gPhi (qTwoAdic k) : ℝ) := by
      have h1 : (Finset.univ.erase (1 : GaussianChen.GaussianChar (qTwoAdic k))).card ≤
          Fintype.card (GaussianChen.GaussianChar (qTwoAdic k)) :=
        (Finset.card_erase_le).trans (by simp)
      rw [GaussianChen.card_gaussianChar (qTwoAdic_ne_zero k)] at h1
      exact_mod_cast h1
    have hsum_bd : ‖∑ χ ∈ Finset.univ.erase (1 : GaussianChen.GaussianChar (qTwoAdic k)),
          (∑ r ∈ twoAdicClassSet k, χ⁻¹ r) *
            ∑ z ∈ Sw,
              (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                (rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ)) : ℂ) *
                GaussianChen.gCharEval χ (w * z)‖ ≤
        (GaussianChen.gPhi (qTwoAdic k) : ℝ) * ((4 * (4 ^ k : ℝ)) * B) := by
      calc _ ≤ ∑ χ ∈ Finset.univ.erase (1 : GaussianChen.GaussianChar (qTwoAdic k)),
              ‖(∑ r ∈ twoAdicClassSet k, χ⁻¹ r) *
                ∑ z ∈ Sw,
                  (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                    (rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ)) : ℂ) *
                    GaussianChen.gCharEval χ (w * z)‖ := norm_sum_le _ _
        _ ≤ ∑ _χ ∈ Finset.univ.erase (1 : GaussianChen.GaussianChar (qTwoAdic k)),
              ((4 * (4 ^ k : ℝ)) * B) := by
            refine Finset.sum_le_sum fun χ hχ => ?_
            have hχ_ne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
            rw [norm_mul]
            have hc_bd : ‖∑ r ∈ twoAdicClassSet k, χ⁻¹ r‖ ≤ 4 * (4 ^ k : ℝ) := by
              calc _ ≤ ∑ r ∈ twoAdicClassSet k, ‖χ⁻¹ r‖ := norm_sum_le _ _
                _ ≤ ∑ _r ∈ twoAdicClassSet k, (1 : ℝ) :=
                    Finset.sum_le_sum fun r _ => GaussianChen.norm_gChar_le_one (qTwoAdic_ne_zero k) χ⁻¹ r
                _ = ((twoAdicClassSet k).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                _ = 4 * (4 ^ k : ℝ) := by rw [card_twoAdicClassSet]; push_cast; ring
            have hinner := per_w_char_ramp_sum_le hL_pos hL1 hδ0 hδ16 hδ_neg_half hε_eq hε0 hεδ
              hη_eq hη0 hη_le hK_le hK1_ge hC_gross hD₀_ge2 hD₁_ge1 hM₀ hα hw_odd hw_lo χ hχ_ne
              (hgross χ hχ_ne)
            exact mul_le_mul hc_bd hinner (norm_nonneg _) (by positivity)
        _ = ((Finset.univ.erase (1 : GaussianChen.GaussianChar (qTwoAdic k))).card : ℝ) *
              ((4 * (4 ^ k : ℝ)) * B) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (GaussianChen.gPhi (qTwoAdic k) : ℝ) * ((4 * (4 ^ k : ℝ)) * B) :=
            mul_le_mul_of_nonneg_right hcard_char (by positivity)
    have h8k : (2 ^ k : ℝ) * (4 ^ k : ℝ) = (8 ^ k : ℝ) := by rw [← mul_pow]; norm_num
    calc (4 * (2 ^ k : ℝ)) / (GaussianChen.gPhi (qTwoAdic k) : ℝ) *
          ‖∑ χ ∈ Finset.univ.erase (1 : GaussianChen.GaussianChar (qTwoAdic k)), _‖
        ≤ (4 * (2 ^ k : ℝ)) / (GaussianChen.gPhi (qTwoAdic k) : ℝ) *
            ((GaussianChen.gPhi (qTwoAdic k) : ℝ) * ((4 * (4 ^ k : ℝ)) * B)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = 16 * ((2 ^ k : ℝ) * (4 ^ k : ℝ)) * B := by field_simp [hphi_pos.ne']; ring
      _ = 16 * (8 ^ k : ℝ) * B := by rw [h8k]
      _ = (1152 * (8 ^ k : ℝ) / (Real.log x) ^ 108) *
            ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
          (192 * C_gross * (8 ^ k : ℝ) / (Real.log x) ^ 118) *
            ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) := by dsimp only [B]; ring
  rw [hsplit]
  have htri := abs_add_le
    (∑ z ∈ Sw, (((if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℝ) else 0) * (4 * (2 ^ k : ℝ)) -
        1 / (2 * (2 ^ k : ℝ))) *
        (α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
          (sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
           rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ))))))
    (∑ z ∈ Sw, (((if (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℝ) else 0) * (4 * (2 ^ k : ℝ)) -
        1 / (2 * (2 ^ k : ℝ))) *
        (α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
          rampProfile2Pi δ_ang ε (Complex.arg ((w * z : GaussianInt) : ℂ)))))
  have hdist : (60 * (2 ^ k : ℝ) / (Real.log x) ^ 178 + 1152 * (8 ^ k : ℝ) / (Real.log x) ^ 108) *
      ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) =
      (60 * (2 ^ k : ℝ) / (Real.log x) ^ 178) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
      (1152 * (8 ^ k : ℝ) / (Real.log x) ^ 108) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) := by ring
  linarith [htri, hRampErr, hCharSum, hdist]

private lemma twoAdic_truncation_bound_le {x δ_ang : ℝ} {D₀ D₁ M₀ M₁ : ℕ} {α β : ℕ → ℝ}
    (hx_pos : 0 < x) (hL_ge2000 : (2000 : ℝ) ≤ Real.log x)
    (hD₀_ge2 : 2 ≤ D₀) (hD₁_ge1 : 1 ≤ D₁) (hM₀ : 1 ≤ M₀) (hM₁_ge1 : 1 ≤ M₁)
    (hα : PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α)
    (hβ : ∀ m, |β m| ≤ 1)
    (hscale_box : (M₁ : ℝ) * (D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) ≤ 2 * x ^ ((3 : ℝ) / 4))
    (hang : |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        (fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w)| ≤
      (1 / 2) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20)) :
    |(1 / (2 ^ (twoAdicCutoffK x + 1) : ℝ)) *
      ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat * fiLocalSmoothInnerSum δ_ang D₀ D₁ α w| ≤
      (1 / 16) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by
  have hL_pos : 0 < Real.log x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  have hK2_bds := twoAdicCutoffK_pow_bounds (by linarith : (2 : ℝ) ≤ Real.log x)
  have hsm_bd : |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat * fiSmoothInnerSum D₀ D₁ α w| ≤
      162 * x ^ ((3 : ℝ) / 4) := by
    have hcard_M : ((gBoxPrimary M₀ M₁).card : ℝ) ≤ 9 * (M₁ : ℝ) := by
      exact_mod_cast card_gBoxPrimary_le hM₁_ge1
    have h3pi : 3 * fiIntegral / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith [fiIntegral_le_one, Real.pi_gt_three]
    have h3pi_nn : 0 ≤ 3 * fiIntegral / Real.pi := by have := fiIntegral_pos; positivity
    have hper : ∀ w ∈ gBoxPrimary M₀ M₁,
        |fiSmoothInnerSum D₀ D₁ α w| ≤ 9 * (D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) := by
      intro w hw
      have hw_lo := (mem_gBoxPrimary_iff.mp hw).2.2.2.1
      let Sw := (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z)
      have hSw_card : (Sw.card : ℝ) ≤ 9 * (D₁ : ℝ) := by
        have h1 : Sw.card ≤ (gDisk D₁).card := Finset.card_le_card fun z hz =>
          mem_gDisk_of_norm_le (mem_gBoxAll_iff.mp (Finset.mem_filter.mp hz).1).2.2.2
        exact_mod_cast h1.trans (card_gDisk_le D₁ hD₁_ge1)
      unfold fiSmoothInnerSum
      have hfilt' : @Finset.filter _ (fun z => IsCompPair w z) (fun z => Classical.propDecidable _) (gBoxAll D₀ D₁) = Sw := by
        ext z; simp [Sw]
      rw [hfilt']
      calc _ ≤ ∑ z ∈ Sw, |α z.norm.toNat * (3 * fiIntegral / Real.pi) *
              ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _z ∈ Sw, ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hz_lo := (mem_gBoxAll_iff.mp (Finset.mem_filter.mp hz).1).2.2.1
            have hprod_ge : (D₀ : ℝ) * (M₀ : ℝ) ≤ ((w * z).norm : ℝ) := by
              rw [Zsqrtd.norm_mul, Int.cast_mul]
              have h1 : (D₀ : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast hz_lo
              have h2 : (M₀ : ℝ) ≤ (w.norm : ℝ) := by exact_mod_cast hw_lo
              calc (D₀ : ℝ) * (M₀ : ℝ) = (M₀ : ℝ) * (D₀ : ℝ) := mul_comm _ _
                _ ≤ (w.norm : ℝ) * (z.norm : ℝ) :=
                  mul_le_mul h2 h1 (Nat.cast_nonneg D₀) (le_trans (Nat.cast_nonneg M₀) h2)
            have hDM0_pos : (0 : ℝ) < (D₀ : ℝ) * (M₀ : ℝ) :=
              mul_pos (by exact_mod_cast (by omega : 0 < D₀)) (by exact_mod_cast (by omega : 0 < M₀))
            have hnorm_le := Real.rpow_le_rpow_of_nonpos hDM0_pos hprod_ge (by norm_num : -(1 : ℝ) / 4 ≤ 0)
            have hwz_nn : 0 ≤ ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) :=
              Real.rpow_nonneg (by exact_mod_cast gnorm_nonneg _) _
            rw [abs_mul, abs_mul, abs_of_nonneg h3pi_nn, abs_of_nonneg hwz_nn]
            calc _ ≤ (1 * 1) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) :=
                  mul_le_mul (mul_le_mul (hα.bound _) h3pi h3pi_nn zero_le_one) hnorm_le hwz_nn (by norm_num)
              _ = _ := by ring
        _ = (Sw.card : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (9 * (D₁ : ℝ)) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hSw_card (by positivity)
    calc _ ≤ ∑ w ∈ gBoxPrimary M₀ M₁, |β w.norm.toNat * fiSmoothInnerSum D₀ D₁ α w| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ gBoxPrimary M₀ M₁, (9 * (D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) := by
          refine Finset.sum_le_sum fun w hw => ?_
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hβ _)).trans (hper w hw)
      _ = ((gBoxPrimary M₀ M₁).card : ℝ) * (9 * (D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 * (M₁ : ℝ)) * (9 * (D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hcard_M (by positivity)
      _ = 81 * ((M₁ : ℝ) * (D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) := by ring
      _ ≤ 81 * (2 * x ^ ((3 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hscale_box (by norm_num)
      _ = 162 * x ^ ((3 : ℝ) / 4) := by ring
  have hloc_bd : |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat * fiLocalSmoothInnerSum δ_ang D₀ D₁ α w| ≤
      163 * x ^ ((3 : ℝ) / 4) := by
    have heq : (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat * fiLocalSmoothInnerSum δ_ang D₀ D₁ α w) =
        (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
          (fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w)) +
        (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat * fiSmoothInnerSum D₀ D₁ α w) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => by ring
    have h1 : (1 / 2) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) ≤ x ^ ((3 : ℝ) / 4) := by
      have hL20 : (1 : ℝ) ≤ (Real.log x) ^ 20 := one_le_pow₀ hL1
      have hdiv : x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20 ≤ x ^ ((3 : ℝ) / 4) :=
        div_le_self (by positivity) hL20
      linarith [Real.rpow_nonneg hx_pos.le ((3 : ℝ) / 4)]
    rw [heq]
    linarith [abs_add_le
      (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat * (fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w))
      (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat * fiSmoothInnerSum D₀ D₁ α w), hang, hsm_bd, h1]
  have h2K1_ge : 2 * (Real.log x) ^ 24 ≤ (2 ^ (twoAdicCutoffK x + 1) : ℝ) := by
    rw [pow_succ (2 : ℝ) (twoAdicCutoffK x)]; linarith [hK2_bds.1]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 ^ (twoAdicCutoffK x + 1) : ℝ))]
  have hinv : 1 / (2 ^ (twoAdicCutoffK x + 1) : ℝ) ≤ 1 / (2 * (Real.log x) ^ 24) :=
    one_div_le_one_div_of_le (by positivity) h2K1_ge
  have hcoef : 163 / (2 * (Real.log x) ^ 24) ≤ (1 / 16) / (Real.log x) ^ 20 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hL4 : (163 * 8 : ℝ) ≤ (Real.log x) ^ 4 := by
      calc (163 * 8 : ℝ) ≤ Real.log x := by linarith
        _ = (Real.log x) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log x) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    calc 163 * (Real.log x) ^ 20 = (1 / 16) * (2 * ((163 * 8) * (Real.log x) ^ 20)) := by ring
      _ ≤ (1 / 16) * (2 * ((Real.log x) ^ 4 * (Real.log x) ^ 20)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL4 (by positivity)) (by norm_num))
            (by norm_num)
      _ = 1 / 16 * (2 * (Real.log x) ^ 24) := by ring
  calc (1 / (2 ^ (twoAdicCutoffK x + 1) : ℝ)) *
        |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat * fiLocalSmoothInnerSum δ_ang D₀ D₁ α w|
      ≤ (1 / (2 * (Real.log x) ^ 24)) * (163 * x ^ ((3 : ℝ) / 4)) :=
        mul_le_mul hinv hloc_bd (abs_nonneg _) (by positivity)
    _ = (163 / (2 * (Real.log x) ^ 24)) * x ^ ((3 : ℝ) / 4) := by ring
    _ ≤ ((1 / 16) / (Real.log x) ^ 20) * x ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = (1 / 16) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by ring

/-! ### Section 3: 2-Adic Smooth Comparison Bound and Main Dispersion Reduction -/

/-- **2-Adic Smooth Comparison Bound**: replaces `fiLocalSmoothInnerSum` by the sum over
2-adic layers `k ∈ Finset.range (twoAdicCutoffK x + 1)` of `fiSmoothInnerSumK k` up to
`(1 / 8) * x^(3/4) / (log x)^20`. -/
theorem twoAdic_smooth_comparison_bound_FI :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X_2a : ℝ, 16 ≤ X_2a ∧
        ∀ x : ℝ, X_2a ≤ x →
          ∀ (D₀ D₁ M₀ M₁ : ℕ) (α β : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
            (∀ m, |β m| ≤ 1) →
            |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
                ((∑ k ∈ Finset.range (twoAdicCutoffK x + 1),
                    fiSmoothInnerSumK k (1 / (Real.log x) ^ 44) D₀ D₁ α w) -
                 fiLocalSmoothInnerSum (1 / (Real.log x) ^ 44) D₀ D₁ α w)| ≤
              (1 / 8) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by
  intro δ hδ_pos hδ_le
  obtain ⟨X_ang, _hX_ang16, hang_bd⟩ := angular_comparison_bound_FI δ hδ_pos hδ_le
  obtain ⟨C_gross, hC_gross, hgross⟩ :=
    sum_primeFactored_gBoxPrimary_primitive_mul_grossenM_le 500 600 (by norm_num) (by norm_num)
  let L₀ : ℝ := max 2000 (2000000 * C_gross + 2000)
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      16 ≤ x ∧
      X_ang ≤ x ∧
      L₀ ≤ Real.log x ∧
      (Real.log x) ^ 400 + 1 ≤ x ^ ((1 : ℝ) / 4) := by
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, 16 ≤ x := Filter.eventually_ge_atTop 16
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, X_ang ≤ x := Filter.eventually_ge_atTop X_ang
    have h3 : ∀ᶠ x : ℝ in Filter.atTop, L₀ ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop L₀)
    have h4 : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ 400 + 1 ≤ x ^ ((1 : ℝ) / 4) := by
      have ho := isLittleO_log_rpow_rpow_atTop (400 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)
      filter_upwards [ho.bound (by norm_num : (0 : ℝ) < 1 / 2),
        Filter.eventually_gt_atTop (16 : ℝ)] with x hx hx16
      have hx1 : 1 < x := by linarith
      have hlog_pos : 0 < Real.log x := Real.log_pos hx1
      have hx_pos : 0 < x := by linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hx
      have hx14_ge2 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
        have h16 : (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := by
          have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
          rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [h16]; exact Real.rpow_le_rpow (by norm_num) hx16.le (by norm_num)
      have hrp : (Real.log x) ^ (400 : ℕ) = (Real.log x) ^ (400 : ℝ) := (Real.rpow_natCast _ 400).symm
      rw [hrp]; linarith
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    exact ⟨hx1, hx2, hx3, hx4⟩
  obtain ⟨X_raw, hX_raw⟩ := hev.exists_forall_of_atTop
  refine ⟨max 16 X_raw, le_max_left _ _, fun x hx D₀ D₁ M₀ M₁ α β hD₀_fl hD₀₁ hD₁_2 hD₁_hi
    hM₀ hM₀₁ hM₁_2 hDM hDM_lo hα hβ => ?_⟩
  obtain ⟨hx16, hx_ang, hL_ge, hlog400_le⟩ := hX_raw x (le_trans (le_max_right 16 X_raw) hx)
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hL_ge2000 : (2000 : ℝ) ≤ Real.log x := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < Real.log x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  have hC_bound : 2000000 * C_gross ≤ Real.log x := by
    have : 2000000 * C_gross + 2000 ≤ Real.log x := (le_max_right _ _).trans hL_ge
    linarith
  have hD₀_ge_log400 : (Real.log x) ^ 400 ≤ (D₀ : ℝ) := by
    have hxpow : x ^ ((1 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4 + δ) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    have hfl : x ^ ((1 : ℝ) / 4 + δ) - 1 < (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 4 + δ))]
    have hD0_ge : (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀_fl
    linarith
  have hD₀_ge2 : 2 ≤ D₀ := by
    have h1 : (2 : ℝ) ≤ (Real.log x) ^ 400 := by
      calc (2 : ℝ) ≤ Real.log x := by linarith
        _ = (Real.log x) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log x) ^ 400 := pow_le_pow_right₀ hL1 (by norm_num)
    exact_mod_cast h1.trans hD₀_ge_log400
  have hD₁_ge_log400 : (Real.log x) ^ 400 ≤ (D₁ : ℝ) :=
    hD₀_ge_log400.trans (by exact_mod_cast hD₀₁)
  have hD₁_ge1 : 1 ≤ D₁ := by omega
  have hM₁_ge1 : 1 ≤ M₁ := by omega
  have hD₁_le_x : (D₁ : ℝ) ≤ x := by
    have h1 : D₁ ≤ ⌊x⌋₊ := le_trans (Nat.le_mul_of_pos_right D₁ (by omega : 0 < M₁)) hDM
    exact (by exact_mod_cast h1 : (D₁ : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
  have hM₁_le_x : (M₁ : ℝ) ≤ x := by
    have h1 : M₁ ≤ ⌊x⌋₊ := le_trans (Nat.le_mul_of_pos_left M₁ (by omega : 0 < D₁)) hDM
    exact (by exact_mod_cast h1 : (M₁ : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
  -- Opaque parameters `δ_ang`, `ε`, `η`, `K`, `K₂`
  obtain ⟨δ_ang, hδ_eq⟩ : ∃ d : ℝ, d = 1 / (Real.log x) ^ 44 := ⟨_, rfl⟩
  obtain ⟨ε, hε_eq⟩ : ∃ e : ℝ, e = 1 / (Real.log x) ^ 200 := ⟨_, rfl⟩
  obtain ⟨η, hη_eq⟩ : ∃ e : ℝ, e = 1 / (Real.log x) ^ 330 := ⟨_, rfl⟩
  obtain ⟨K, hK_eq⟩ : ∃ k : ℕ, k = ⌊(Real.log x) ^ 460⌋₊ := ⟨_, rfl⟩
  set K₂ : ℕ := twoAdicCutoffK x
  have hδ0 : 0 < δ_ang := by rw [hδ_eq]; positivity
  have hδ16 : δ_ang ≤ 1 / 16 := by
    rw [hδ_eq]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    calc (16 : ℝ) ≤ Real.log x := by linarith
      _ = (Real.log x) ^ 1 := (pow_one _).symm
      _ ≤ (Real.log x) ^ 44 := pow_le_pow_right₀ hL1 (by norm_num)
  have hsqrt_δ : Real.sqrt δ_ang = 1 / (Real.log x) ^ 22 := by
    rw [hδ_eq, Real.sqrt_div zero_le_one, Real.sqrt_one,
      show (Real.log x) ^ 44 = ((Real.log x) ^ 22) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hδ_neg_half : δ_ang ^ (-(1 : ℝ) / 2) = (Real.log x) ^ 22 := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hδ0.le, ← Real.sqrt_eq_rpow,
      hsqrt_δ, one_div, inv_inv]
  have hε0 : 0 < ε := by rw [hε_eq]; positivity
  have hεδ : ε ≤ δ_ang / 4 := by
    rw [hε_eq, hδ_eq]
    rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
    have h4 : (4 : ℝ) ≤ (Real.log x) ^ 156 := by
      calc (4 : ℝ) ≤ Real.log x := by linarith
        _ = (Real.log x) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log x) ^ 156 := pow_le_pow_right₀ hL1 (by norm_num)
    calc (Real.log x) ^ 44 * 4 ≤ (Real.log x) ^ 44 * (Real.log x) ^ 156 :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (Real.log x) ^ 200 := by ring
  have hη0 : 0 < η := by rw [hη_eq]; positivity
  have hη_le : η ≤ Real.pi / 4 := by
    rw [hη_eq]
    have h1 : 1 / (Real.log x) ^ 330 ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      calc (2 : ℝ) ≤ Real.log x := by linarith
        _ = (Real.log x) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log x) ^ 330 := pow_le_pow_right₀ hL1 (by norm_num)
    linarith [Real.pi_gt_three]
  have hK_le : (K : ℝ) ≤ (Real.log x) ^ 460 := by rw [hK_eq]; exact Nat.floor_le (by positivity)
  have hK1_ge : (Real.log x) ^ 460 ≤ ((K + 1 : ℕ) : ℝ) := by
    rw [hK_eq]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hK2_bds := twoAdicCutoffK_pow_bounds (by linarith : (2 : ℝ) ≤ Real.log x)
  have hscale_box : (M₁ : ℝ) * (D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) ≤ 2 * x ^ ((3 : ℝ) / 4) :=
    dyadic_box_scale_le'' hx_pos.le (by omega) hD₀₁ hD₁_2 hM₀ hM₀₁ hM₁_2 hDM
  have hscale_gross : (M₁ : ℝ) * (M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 * x ^ ((3 : ℝ) / 4) :=
    dyadic_grossen_scale_le'' hx_pos.le hM₀ hM₀₁ hM₁_2 hDM
  -- Split into `∑_{k ≤ K₂} (fiSmoothInnerSumK k - (1/(2*2^k)) fiLocalSmoothInnerSum)` minus `(1/2^(K₂+1)) fiLocalSmoothInnerSum`
  have hdecomp : (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        ((∑ k ∈ Finset.range (K₂ + 1), fiSmoothInnerSumK k δ_ang D₀ D₁ α w) -
         fiLocalSmoothInnerSum δ_ang D₀ D₁ α w)) =
      (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        ∑ k ∈ Finset.range (K₂ + 1),
          (fiSmoothInnerSumK k δ_ang D₀ D₁ α w -
           (1 / (2 * (2 ^ k : ℝ))) * fiLocalSmoothInnerSum δ_ang D₀ D₁ α w)) -
      (1 / (2 ^ (K₂ + 1) : ℝ)) *
        ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat * fiLocalSmoothInnerSum δ_ang D₀ D₁ α w := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, geom_half_sum K₂]; ring
  -- Part A: Truncation term `(1 / 2^(K₂ + 1)) * |∑ w, β(|w|²) * fiLocalSmoothInnerSum|` ≤ `(1 / 16) * x^(3/4) / (log x)^20`
  have hTrunc_bd : |(1 / (2 ^ (K₂ + 1) : ℝ)) *
      ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat * fiLocalSmoothInnerSum δ_ang D₀ D₁ α w| ≤
      (1 / 16) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by
    have hang := hang_bd x hx_ang D₀ D₁ M₀ M₁ α β hD₀_fl hD₀₁ hD₁_2 hD₁_hi hM₀ hM₀₁ hM₁_2 hDM hDM_lo hα hβ
    rw [← hδ_eq] at hang
    exact twoAdic_truncation_bound_le hx_pos hL_ge2000 hD₀_ge2 hD₁_ge1 hM₀ hM₁_ge1 hα hβ hscale_box hang
  -- Part B: Character-orthogonality difference summed over `k ≤ K₂` and `w ∈ gBoxPrimary M₀ M₁`
  have hgnorm_le : ∀ k ∈ Finset.range (K₂ + 1),
      (GaussianChen.gnorm (qTwoAdic k) : ℝ) ≤ (Real.log x) ^ (500 : ℝ) := by
    intro k hk
    have hk_le : k ≤ K₂ := by rw [Finset.mem_range] at hk; omega
    rw [gnorm_qTwoAdic]; push_cast
    have h2k_le : (2 ^ k : ℝ) ≤ 2 * (Real.log x) ^ 24 :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_le).trans hK2_bds.2
    have h4k_eq : (4 ^ k : ℝ) = (2 ^ k : ℝ) ^ 2 := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [h4k_eq]
    have h1024 : (1024 : ℝ) ≤ (Real.log x) ^ 404 := by
      calc (1024 : ℝ) ≤ Real.log x := by linarith
        _ = (Real.log x) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log x) ^ 404 := pow_le_pow_right₀ hL1 (by norm_num)
    calc (8 * (2 ^ k : ℝ) ^ 2) ^ 2 = 64 * ((2 ^ k : ℝ) ^ 4) := by ring
      _ ≤ 64 * ((2 * (Real.log x) ^ 24) ^ 4) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2k_le 4) (by norm_num)
      _ = 1024 * (Real.log x) ^ 96 := by ring
      _ ≤ (Real.log x) ^ 404 * (Real.log x) ^ 96 := mul_le_mul_of_nonneg_right h1024 (by positivity)
      _ = (Real.log x) ^ 500 := by ring
      _ = (Real.log x) ^ (500 : ℝ) := (Real.rpow_natCast _ 500).symm
  have hsum2k : ∑ k ∈ Finset.range (K₂ + 1), (2 ^ k : ℝ) ≤ 4 * (Real.log x) ^ 24 := by
    linarith [sum_two_pow_le K₂, hK2_bds.2]
  have hsum8k : ∑ k ∈ Finset.range (K₂ + 1), (8 ^ k : ℝ) ≤ 16 * (Real.log x) ^ 72 := by
    have h8eq : (8 ^ K₂ : ℝ) = (2 ^ K₂ : ℝ) ^ 3 := by rw [← pow_mul, mul_comm K₂ 3, pow_mul]; norm_num
    have h8le : (8 ^ K₂ : ℝ) ≤ 8 * (Real.log x) ^ 72 := by
      rw [h8eq]
      calc (2 ^ K₂ : ℝ) ^ 3 ≤ (2 * (Real.log x) ^ 24) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hK2_bds.2 3
        _ = 8 * (Real.log x) ^ 72 := by ring
    linarith [sum_eight_pow_le K₂, h8le]
  have hper_w_2a : ∀ w ∈ gBoxPrimary M₀ M₁,
      |∑ k ∈ Finset.range (K₂ + 1),
          (fiSmoothInnerSumK k δ_ang D₀ D₁ α w -
           (1 / (2 * (2 ^ k : ℝ))) * fiLocalSmoothInnerSum δ_ang D₀ D₁ α w)| ≤
        (240 / (Real.log x) ^ 154 + 18432 / (Real.log x) ^ 36) *
          ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
        (3072 * C_gross / (Real.log x) ^ 46) *
          ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) := by
    intro w hw
    rcases mem_gBoxPrimary_iff.mp hw with ⟨_, _, hw_odd, hw_lo, hw_hi⟩
    have hw_pos : 1 ≤ w.norm := le_trans (by exact_mod_cast hM₀) hw_lo
    have hw_le_x : (w.norm : ℝ) ≤ x :=
      (by exact_mod_cast hw_hi : (w.norm : ℝ) ≤ (M₁ : ℝ)).trans hM₁_le_x
    set Sbox := (D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)
    set Sgr := (M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)
    have hSbox_nn : 0 ≤ Sbox := by dsimp only [Sbox]; positivity
    have hSgr_nn : 0 ≤ Sgr := by dsimp only [Sgr]; positivity
    calc _ ≤ ∑ k ∈ Finset.range (K₂ + 1),
            |fiSmoothInnerSumK k δ_ang D₀ D₁ α w -
              (1 / (2 * (2 ^ k : ℝ))) * fiLocalSmoothInnerSum δ_ang D₀ D₁ α w| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (K₂ + 1),
            ((60 * (2 ^ k : ℝ) / (Real.log x) ^ 178 + 1152 * (8 ^ k : ℝ) / (Real.log x) ^ 108) * Sbox +
             (192 * C_gross * (8 ^ k : ℝ) / (Real.log x) ^ 118) * Sgr) := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact per_wk_smooth_diff_le hL_pos hL1 hδ0 hδ16 hsqrt_δ hδ_neg_half hε_eq hε0 hεδ
            hη_eq hη0 hη_le hK_le hK1_ge hC_gross hD₀_ge2 hD₁_ge1 hD₁_ge_log400 hM₀ hα
            hw_odd hw_lo fun χ hχ_ne m hcompat hm_le => by
              have hgr := hgross x hx16 D₀ D₁ α hD₀_ge2 hD₀₁ hD₁_le_x hα w hw_pos hw_le_x
                (qTwoAdic k) (qTwoAdic_ne_zero k) (hgnorm_le k hk) χ m hcompat (Or.inl hχ_ne) hm_le
                (-(1 : ℝ) / 4) (by norm_num) (by norm_num)
              have hexp34 : (1 : ℝ) + -(1 : ℝ) / 4 = (3 : ℝ) / 4 := by ring
              rwa [hexp34] at hgr
      _ = (60 / (Real.log x) ^ 178 * Sbox) * (∑ k ∈ Finset.range (K₂ + 1), (2 ^ k : ℝ)) +
          (1152 / (Real.log x) ^ 108 * Sbox + 192 * C_gross / (Real.log x) ^ 118 * Sgr) *
            (∑ k ∈ Finset.range (K₂ + 1), (8 ^ k : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (60 / (Real.log x) ^ 178 * Sbox) * (4 * (Real.log x) ^ 24) +
          (1152 / (Real.log x) ^ 108 * Sbox + 192 * C_gross / (Real.log x) ^ 118 * Sgr) *
            (16 * (Real.log x) ^ 72) := by
          have h1 := mul_le_mul_of_nonneg_left hsum2k (by positivity : 0 ≤ 60 / (Real.log x) ^ 178 * Sbox)
          have h2 := mul_le_mul_of_nonneg_left hsum8k
            (by positivity : 0 ≤ 1152 / (Real.log x) ^ 108 * Sbox + 192 * C_gross / (Real.log x) ^ 118 * Sgr)
          linarith
      _ = (240 / (Real.log x) ^ 154 + 18432 / (Real.log x) ^ 36) * Sbox +
          (3072 * C_gross / (Real.log x) ^ 46) * Sgr := by
          field_simp [hL_pos.ne']; ring
  have hMain2a_bd : |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        ∑ k ∈ Finset.range (K₂ + 1),
          (fiSmoothInnerSumK k δ_ang D₀ D₁ α w -
           (1 / (2 * (2 ^ k : ℝ))) * fiLocalSmoothInnerSum δ_ang D₀ D₁ α w)| ≤
      (1 / 16) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by
    have hcard_M : ((gBoxPrimary M₀ M₁).card : ℝ) ≤ 9 * (M₁ : ℝ) := by
      exact_mod_cast card_gBoxPrimary_le hM₁_ge1
    have hsum_bd : |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
          ∑ k ∈ Finset.range (K₂ + 1),
            (fiSmoothInnerSumK k δ_ang D₀ D₁ α w -
             (1 / (2 * (2 ^ k : ℝ))) * fiLocalSmoothInnerSum δ_ang D₀ D₁ α w)| ≤
        (4320 / (Real.log x) ^ 154 + 331776 / (Real.log x) ^ 36 +
         55296 * C_gross / (Real.log x) ^ 46) * x ^ ((3 : ℝ) / 4) := by
      calc _ ≤ ∑ w ∈ gBoxPrimary M₀ M₁,
              |β w.norm.toNat * ∑ k ∈ Finset.range (K₂ + 1),
                (fiSmoothInnerSumK k δ_ang D₀ D₁ α w -
                 (1 / (2 * (2 ^ k : ℝ))) * fiLocalSmoothInnerSum δ_ang D₀ D₁ α w)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w ∈ gBoxPrimary M₀ M₁,
              ((240 / (Real.log x) ^ 154 + 18432 / (Real.log x) ^ 36) *
                ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
               (3072 * C_gross / (Real.log x) ^ 46) *
                ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4))) := by
            refine Finset.sum_le_sum fun w hw => ?_
            rw [abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) (hβ _)).trans (hper_w_2a w hw)
        _ = ((gBoxPrimary M₀ M₁).card : ℝ) *
              ((240 / (Real.log x) ^ 154 + 18432 / (Real.log x) ^ 36) *
                ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
               (3072 * C_gross / (Real.log x) ^ 46) *
                ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (9 * (M₁ : ℝ)) *
              ((240 / (Real.log x) ^ 154 + 18432 / (Real.log x) ^ 36) *
                ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
               (3072 * C_gross / (Real.log x) ^ 46) *
                ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4))) :=
            mul_le_mul_of_nonneg_right hcard_M (by positivity)
        _ = (2160 / (Real.log x) ^ 154 + 165888 / (Real.log x) ^ 36) *
              ((M₁ : ℝ) * (D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
            (27648 * C_gross / (Real.log x) ^ 46) *
              ((M₁ : ℝ) * (M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) := by ring
        _ ≤ (2160 / (Real.log x) ^ 154 + 165888 / (Real.log x) ^ 36) * (2 * x ^ ((3 : ℝ) / 4)) +
            (27648 * C_gross / (Real.log x) ^ 46) * (2 * x ^ ((3 : ℝ) / 4)) := by
            have h1 := mul_le_mul_of_nonneg_left hscale_box
              (by positivity : 0 ≤ 2160 / (Real.log x) ^ 154 + 165888 / (Real.log x) ^ 36)
            have h2 := mul_le_mul_of_nonneg_left hscale_gross
              (by positivity : 0 ≤ 27648 * C_gross / (Real.log x) ^ 46)
            linarith
        _ = (4320 / (Real.log x) ^ 154 + 331776 / (Real.log x) ^ 36 +
             55296 * C_gross / (Real.log x) ^ 46) * x ^ ((3 : ℝ) / 4) := by ring
    have hL2_4M : (4000000 : ℝ) ≤ (Real.log x) ^ 2 := by
      calc (4000000 : ℝ) = 2000 * 2000 := by norm_num
        _ ≤ Real.log x * Real.log x := mul_le_mul hL_ge2000 hL_ge2000 (by norm_num) (by linarith)
        _ = (Real.log x) ^ 2 := (sq _).symm
    have hc1 : 4320 / (Real.log x) ^ 154 ≤ (1 / 48) / (Real.log x) ^ 20 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hL134 : (4320 * 48 : ℝ) ≤ (Real.log x) ^ 134 := by
        have h2 := pow_le_pow_right₀ hL1 (by norm_num : 2 ≤ 134)
        linarith
      calc 4320 * (Real.log x) ^ 20 = (1 / 48) * ((4320 * 48) * (Real.log x) ^ 20) := by ring
        _ ≤ (1 / 48) * ((Real.log x) ^ 134 * (Real.log x) ^ 20) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL134 (by positivity)) (by norm_num)
        _ = 1 / 48 * (Real.log x) ^ 154 := by ring
    have hc2 : 331776 / (Real.log x) ^ 36 ≤ (1 / 48) / (Real.log x) ^ 20 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hL16 : (331776 * 48 : ℝ) ≤ (Real.log x) ^ 16 := by
        have hL4 : (4000000 : ℝ) * 2000 ≤ (Real.log x) ^ 3 := by
          calc (4000000 : ℝ) * 2000 ≤ (Real.log x) ^ 2 * Real.log x :=
                mul_le_mul hL2_4M hL_ge2000 (by norm_num) (by positivity)
            _ = (Real.log x) ^ 3 := by ring
        have h3 := pow_le_pow_right₀ hL1 (by norm_num : 3 ≤ 16)
        linarith
      calc 331776 * (Real.log x) ^ 20 = (1 / 48) * ((331776 * 48) * (Real.log x) ^ 20) := by ring
        _ ≤ (1 / 48) * ((Real.log x) ^ 16 * (Real.log x) ^ 20) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL16 (by positivity)) (by norm_num)
        _ = 1 / 48 * (Real.log x) ^ 36 := by ring
    have hc3 : 55296 * C_gross / (Real.log x) ^ 46 ≤ (1 / 48) / (Real.log x) ^ 20 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hL26 : 55296 * 48 * C_gross ≤ (Real.log x) ^ 26 := by
        have h1 : 55296 * 48 * C_gross ≤ 2000000 * C_gross * 2 := by linarith
        have h2 : 2000000 * C_gross * 2 ≤ Real.log x * Real.log x :=
          mul_le_mul hC_bound (by linarith) (by norm_num) hL_pos.le
        have h26 := pow_le_pow_right₀ hL1 (by norm_num : 2 ≤ 26)
        linarith [show Real.log x * Real.log x = (Real.log x) ^ 2 by ring]
      calc 55296 * C_gross * (Real.log x) ^ 20 = (1 / 48) * ((55296 * 48 * C_gross) * (Real.log x) ^ 20) := by ring
        _ ≤ (1 / 48) * ((Real.log x) ^ 26 * (Real.log x) ^ 20) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL26 (by positivity)) (by norm_num)
        _ = 1 / 48 * (Real.log x) ^ 46 := by ring
    have hcsum : 4320 / (Real.log x) ^ 154 + 331776 / (Real.log x) ^ 36 +
        55296 * C_gross / (Real.log x) ^ 46 ≤ (1 / 16) / (Real.log x) ^ 20 := by
      have h16 : (1 / 48) / (Real.log x) ^ 20 + (1 / 48) / (Real.log x) ^ 20 +
          (1 / 48) / (Real.log x) ^ 20 = (1 / 16) / (Real.log x) ^ 20 := by ring
      linarith [hc1, hc2, hc3, h16]
    calc _ ≤ ((1 / 16) / (Real.log x) ^ 20) * x ^ ((3 : ℝ) / 4) :=
          hsum_bd.trans (mul_le_mul_of_nonneg_right hcsum (by positivity))
      _ = (1 / 16) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by ring
  rw [← hδ_eq, hdecomp]
  have htri := abs_sub
    (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
      ∑ k ∈ Finset.range (K₂ + 1),
        (fiSmoothInnerSumK k δ_ang D₀ D₁ α w -
         (1 / (2 * (2 ^ k : ℝ))) * fiLocalSmoothInnerSum δ_ang D₀ D₁ α w))
    ((1 / (2 ^ (K₂ + 1) : ℝ)) *
      ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat * fiLocalSmoothInnerSum δ_ang D₀ D₁ α w)
  have h8 : (1 / 16) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) +
      (1 / 16) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) =
      (1 / 8) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by ring
  linarith [htri, hMain2a_bd, hTrunc_bd, h8]

/-- **2-Adic Dispersion Reduction for Type II Bilinear Sums (FI 1998)**:
reduces the bilinear difference `∑ d ∑ m α(d) β(m) (fiOddRep (d*m) - fiCompWeight (d*m))`
to `(3 / 4) * x^(3/4) / (log x)^20` plus the sum of Cauchy-Schwarz dispersions over
2-adic valuation layers `k ∈ Finset.range (twoAdicCutoffK x + 1)`. -/
theorem bilinear_diff_2adic_dispersion_reduction :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X_split : ℝ, 16 ≤ X_split ∧
        ∀ x : ℝ, X_split ≤ x →
          ∀ (D₀ D₁ M₀ M₁ : ℕ) (α β : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
            (∀ m, |β m| ≤ 1) →
            |∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁,
                α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))| ≤
              (3 / 4) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) +
              ∑ k ∈ Finset.range (twoAdicCutoffK x + 1),
                Real.sqrt (9 * (M₁ : ℝ) *
                  ∑ w ∈ gBoxPrimary M₀ M₁,
                    (fiOddInnerSumK k (1 / (Real.log x) ^ 44) D₀ D₁ α w -
                     fiSmoothInnerSumK k (1 / (Real.log x) ^ 44) D₀ D₁ α w) ^ 2) := by
  intro δ hδ_pos hδ_le
  obtain ⟨X_tail, hXt16, htail_bd⟩ := tail_fiOddInnerSum_bound_FI δ hδ_pos hδ_le
  obtain ⟨X_2a, hX2a16, h2a_bd⟩ := twoAdic_smooth_comparison_bound_FI δ hδ_pos hδ_le
  obtain ⟨X_ang, hXang16, hang_bd⟩ := angular_comparison_bound_FI δ hδ_pos hδ_le
  refine ⟨max (max X_tail X_2a) (max X_ang (16 ^ (4 : ℝ))),
    le_trans hXt16 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx D₀ D₁ M₀ M₁ α β hD₀_fl hD₀₁ hD₁_2 hD₁_hi hM₀ hM₀₁ hM₁_2 hDM hDM_lo hα hβ
  have hx_tail : X_tail ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx_2a : X_2a ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx_ang : X_ang ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx16 : 16 ≤ x := le_trans hXt16 hx_tail
  have hD₀_ge2 : 2 ≤ D₀ := by
    have hx_ge16_4 : (16 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
      have h1 : (16 : ℝ) ^ (4 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)] at h2
      norm_num at h2
      exact h2
    have hpow : x ^ ((1 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4 + δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hfl : 2 ≤ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ := Nat.le_floor (by linarith)
    omega
  have hM₁_ge1 : 1 ≤ M₁ := le_trans hM₀ hM₀₁
  -- Lift bilinear difference to Gaussian primary sum
  have hbilin_eq :
      (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁,
          α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))) =
      ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        (fiOddInnerSum D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w) := by
    have hsub : (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁,
          α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))) =
        (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁, α d * β m * (fiOddRep (d * m) : ℝ)) -
        (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁, α d * β m * fiCompWeight (d * m)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsub, bilinear_fiOddRep_eq_gaussian_sum (by omega) hM₀ α β,
      bilinear_fiCompWeight_eq_gaussian_sum hD₀_ge2 hM₀ α β, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  obtain ⟨δ_ang, hδ_eq⟩ : ∃ d : ℝ, d = 1 / (Real.log x) ^ 44 := ⟨_, rfl⟩
  set K₂ : ℕ := twoAdicCutoffK x
  -- 4-way telescoping split
  have htele :
      (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
          (fiOddInnerSum D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w)) =
      (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
          (fiOddInnerSum D₀ D₁ α w -
           ∑ k ∈ Finset.range (K₂ + 1), fiOddInnerSumK k δ_ang D₀ D₁ α w)) +
      (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
          ((∑ k ∈ Finset.range (K₂ + 1), fiSmoothInnerSumK k δ_ang D₀ D₁ α w) -
           fiLocalSmoothInnerSum δ_ang D₀ D₁ α w)) +
      (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
          (fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w)) +
      (∑ k ∈ Finset.range (K₂ + 1),
        ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
          (fiOddInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ α w)) := by
    rw [Finset.sum_comm (s := Finset.range (K₂ + 1)) (t := gBoxPrimary M₀ M₁)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]; ring
  -- Bound each of the 4 pieces
  have hT1 := htail_bd x hx_tail D₀ D₁ M₀ M₁ α β hD₀_fl hD₀₁ hD₁_2 hD₁_hi hM₀ hM₀₁ hM₁_2 hDM hα hβ
  have hT2 := h2a_bd x hx_2a D₀ D₁ M₀ M₁ α β hD₀_fl hD₀₁ hD₁_2 hD₁_hi hM₀ hM₀₁ hM₁_2 hDM hDM_lo hα hβ
  have hT3 := hang_bd x hx_ang D₀ D₁ M₀ M₁ α β hD₀_fl hD₀₁ hD₁_2 hD₁_hi hM₀ hM₀₁ hM₁_2 hDM hDM_lo hα hβ
  rw [← hδ_eq] at hT1 hT2 hT3
  have hT4 : |∑ k ∈ Finset.range (K₂ + 1),
        ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
          (fiOddInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ α w)| ≤
      ∑ k ∈ Finset.range (K₂ + 1),
        Real.sqrt (9 * (M₁ : ℝ) *
          ∑ w ∈ gBoxPrimary M₀ M₁,
            (fiOddInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ α w) ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (gBoxPrimary M₀ M₁)
      (fun w => β w.norm.toNat)
      (fun w => fiOddInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ α w)
    have hβ2 : ∑ w ∈ gBoxPrimary M₀ M₁, (β w.norm.toNat) ^ 2 ≤ 9 * (M₁ : ℝ) := by
      calc ∑ w ∈ gBoxPrimary M₀ M₁, (β w.norm.toNat) ^ 2
          ≤ ∑ _w ∈ gBoxPrimary M₀ M₁, (1 : ℝ) := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [← sq_abs]
            simpa using pow_le_pow_left₀ (abs_nonneg _) (hβ _) 2
        _ = ((gBoxPrimary M₀ M₁).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ 9 * (M₁ : ℝ) := by exact_mod_cast card_gBoxPrimary_le hM₁_ge1
    exact hcs.trans (mul_le_mul_of_nonneg_right hβ2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [hbilin_eq, htele]
  have htri1 := abs_add_le
    ((∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        (fiOddInnerSum D₀ D₁ α w - ∑ k ∈ Finset.range (K₂ + 1), fiOddInnerSumK k δ_ang D₀ D₁ α w)) +
      (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        ((∑ k ∈ Finset.range (K₂ + 1), fiSmoothInnerSumK k δ_ang D₀ D₁ α w) -
         fiLocalSmoothInnerSum δ_ang D₀ D₁ α w)) +
      (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        (fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w)))
    (∑ k ∈ Finset.range (K₂ + 1),
      ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        (fiOddInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ α w))
  have htri2 := abs_add_le
    ((∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        (fiOddInnerSum D₀ D₁ α w - ∑ k ∈ Finset.range (K₂ + 1), fiOddInnerSumK k δ_ang D₀ D₁ α w)) +
      (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        ((∑ k ∈ Finset.range (K₂ + 1), fiSmoothInnerSumK k δ_ang D₀ D₁ α w) -
         fiLocalSmoothInnerSum δ_ang D₀ D₁ α w)))
    (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
      (fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w))
  have htri3 := abs_add_le
    (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
      (fiOddInnerSum D₀ D₁ α w - ∑ k ∈ Finset.range (K₂ + 1), fiOddInnerSumK k δ_ang D₀ D₁ α w))
    (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
      ((∑ k ∈ Finset.range (K₂ + 1), fiSmoothInnerSumK k δ_ang D₀ D₁ α w) -
       fiLocalSmoothInnerSum δ_ang D₀ D₁ α w))
  have h34 : (1 / 8) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) +
      (1 / 8) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) +
      (1 / 2) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) =
      (3 / 4) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by ring
  rw [← hδ_eq]
  linarith [htri1, htri2, htri3, hT1, hT2, hT3, hT4, h34]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
