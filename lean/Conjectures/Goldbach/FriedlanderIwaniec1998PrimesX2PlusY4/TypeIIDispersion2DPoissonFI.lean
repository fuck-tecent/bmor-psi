import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIPoissonDualFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionRadFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionLocal2FI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersion2DPoissonCoreFI

/-!
# Type II Dispersion 2D Poisson Summation, Anisotropic Fourier Decay, and Dual-Frequency Count

Completes the analytic Poisson and dual-frequency toolkit for the Friedlander-Iwaniec (1998)
Type II dispersion engine (complementing `TypeIIDispersion2DPoissonCoreFI`):

1. **1D & 2D Anisotropic Fourier Decay**:
   - `fourier2d_anisotropic_decay_le`: for sheared `Φ_shear(v, u) = Φ(v, α_r v + u)` supported in
     `[0, B] × [-W, W]` with mixed 4th-order derivative bounds `C_0 / (B^j W^k)` (`j, k ∈ {0, 4}`),
     proves `‖∫ x, ∫ y, Φ(x, y) * exp(-2πi(ξ₁ x + ξ₂ y))‖ ≤ 10000 * C_0 * B * W / ((1 + |ξ₁ + α_r ξ₂| B)^4 * (1 + |ξ₂| W)^4)`.
   - `fourier2d_anisotropic_decay_c4_le`: pure `C⁴` variant (no mixed 8th-order derivative required)
     giving exponent `2` on both anisotropic factors.

2. **2D Poisson Summation on a General Shifted 2D Integer Sublattice**:
   - `poisson_2d_sheared_lattice_bound`: via iterated Mathlib `Real.tsum_eq_tsum_fourier` and
     exact 2D affine change of variables on `Λ = {(u₀ + a₁₁ n₁ + a₁₂ n₂, v₀ + a₂₁ n₁ + a₂₂ n₂)}`
     of determinant `D_lat = |a₁₁ a₂₂ - a₁₂ a₂₁| ≥ 1`, bounds the lattice-sum minus integral error
     by `(1 / D_lat)` times the dual-lattice nonzero Fourier sum.

3. **Anisotropic Dual-Frequency Lattice Count**:
   - `dual_freq_anisotropic_count_bound`: generalizes `TypeIIPoissonDualFI.dual_freq_total_count_bound`
     to an explicit multiplier `c_mul ≥ 1` and explicit dual norm cutoff `R_w ≥ 1`, yielding
     `C_ε * τ(c_mul) * H_u^(2 + ε) * (D₁ * (log (R_w + 2) + 1) + R_w)`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators FourierTransform

/-! ### Section 1: 2D Anisotropic Fourier Decay -/

/-- **Anisotropic 2D Fourier decay bound** (order 4 in both sheared directions):
for `Φ : ℝ × ℝ → ℝ` with sheared profile `Φ_shear(v, u) = Φ(v, α_r v + u)` supported in
`[0, B] × [-W, W]` (`0 < B`, `0 < W`) satisfying `|∂_v^j ∂_u^k Φ_shear| ≤ C_0 / (B^j * W^k)`
for `j, k ∈ {0, 4}`, every frequency `(ξ₁, ξ₂) ∈ ℝ²` satisfies
`‖∫ x, ∫ y, Φ(x, y) * exp(-2πi(ξ₁ x + ξ₂ y))‖ ≤ 10000 * C_0 * B * W / ((1 + |ξ₁ + α_r ξ₂| B)^4 * (1 + |ξ₂| W)^4)`. -/
theorem fourier2d_anisotropic_decay_le
    (Φ : ℝ × ℝ → ℝ) (α_r B W C_0 : ℝ) (hB : 0 < B) (hW : 0 < W) (hC0 : 0 ≤ C_0)
    (hΦ_cont : Continuous Φ)
    (hsupp : ∀ v u : ℝ, (v ∉ Set.Icc 0 B ∨ u ∉ Set.Icc (-W) W) → Φ (v, α_r * v + u) = 0)
    (hreg_u : ∀ v : ℝ, ContDiff ℝ 4 (fun u => Φ (v, α_r * v + u)))
    (hreg_v0 : ∀ u : ℝ, ContDiff ℝ 4 (fun v => Φ (v, α_r * v + u)))
    (hreg_v4 : ∀ u : ℝ, ContDiff ℝ 4 (fun v => iteratedDeriv 4 (fun u' => Φ (v, α_r * v + u')) u))
    (hcont_u4 : Continuous (fun p : ℝ × ℝ => iteratedDeriv 4 (fun u' => Φ (p.1, α_r * p.1 + u')) p.2))
    (hbd00 : ∀ v u : ℝ, |Φ (v, α_r * v + u)| ≤ C_0)
    (hbd40 : ∀ v u : ℝ, |iteratedDeriv 4 (fun v' => Φ (v', α_r * v' + u)) v| ≤ C_0 / B ^ 4)
    (hbd04 : ∀ v u : ℝ, |iteratedDeriv 4 (fun u' => Φ (v, α_r * v + u')) u| ≤ C_0 / W ^ 4)
    (hbd44 : ∀ v u : ℝ,
      |iteratedDeriv 4 (fun v' => iteratedDeriv 4 (fun u' => Φ (v', α_r * v' + u')) u) v| ≤
        C_0 / (B ^ 4 * W ^ 4))
    (ξ₁ ξ₂ : ℝ) :
    ‖∫ x : ℝ, ∫ y : ℝ, (Φ (x, y) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((ξ₁ : ℂ) * (x : ℂ) + (ξ₂ : ℂ) * (y : ℂ))))‖ ≤
      10000 * C_0 * B * W / ((1 + |ξ₁ + α_r * ξ₂| * B) ^ 4 * (1 + |ξ₂| * W) ^ 4) := by
  set ξ_v : ℝ := ξ₁ + α_r * ξ₂
  set ξ_u : ℝ := ξ₂
  set I := ‖∫ x : ℝ, ∫ y : ℝ, (Φ (x, y) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (((ξ₁ : ℂ) * (x : ℂ) + (ξ₂ : ℂ) * (y : ℂ))))‖
  have hshear_cont : Continuous (fun p : ℝ × ℝ => Φ (p.1, α_r * p.1 + p.2)) :=
    hΦ_cont.comp (continuous_fst.prodMk ((continuous_const.mul continuous_fst).add continuous_snd))
  have hI_eq : I = ‖∫ v : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ)))) *
      ∫ u : ℝ, (Φ (v, α_r * v + u) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ))))‖ := by
    dsimp only [I, ξ_v, ξ_u]; rw [fourier2d_shear_eq]
  have h2pi4 : (1 : ℝ) ≤ (2 * Real.pi) ^ 4 :=
    one_le_pow₀ (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi)
  -- Bound 1: `(0, 0)` direct bound: `I ≤ 2 * C_0 * B * W`
  have hI00 : I ≤ 2 * C_0 * B * W := by
    rw [hI_eq]
    have hb := norm_integral_exp_outer_le (a := 0) (b := B) (ξ := ξ_v) hB.le
      (F := fun v => ∫ u : ℝ, (Φ (v, α_r * v + u) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ))))) (M := 2 * W * C_0)
      (fun v hv => MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun u => by
        simp [hsupp v u (Or.inl hv)])))
      (fun v _ => by
        have hd := norm_integral_exp_1d_direct (a := -W) (b := W) (by linarith) hC0
          (fun u hu => hsupp v u (Or.inr hu)) (fun u _ => hbd00 v u) ξ_u
        linarith [show (W - -W) * C_0 = 2 * W * C_0 by ring])
    linarith
  -- Bound 2: `(0, 4)` 4 IBPs in `u`: `I * (|ξ_u| * W)^4 ≤ 2 * C_0 * B * W`
  have hI04 : I * (|ξ_u| * W) ^ 4 ≤ 2 * C_0 * B * W := by
    by_cases hξu : ξ_u = 0
    · rw [hξu, abs_zero, zero_mul, zero_pow (by norm_num), mul_zero]; positivity
    · rw [hI_eq]
      have hb := norm_integral_exp_outer_le (a := 0) (b := B) (ξ := ξ_v) hB.le
        (F := fun v => ∫ u : ℝ, (Φ (v, α_r * v + u) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ)))))
        (M := 2 * W * (C_0 / W ^ 4) / ((2 * Real.pi * |ξ_u|) ^ 4))
        (fun v hv => MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun u => by
          simp [hsupp v u (Or.inl hv)])))
        (fun v _ => by
          have hd := norm_integral_exp_1d_ibp4_le (a := -W) (b := W) (by linarith) (by positivity)
            hξu (hreg_u v) (fun u hu => hsupp v u (Or.inr hu)) (fun u _ => hbd04 v u)
          linarith [show (W - -W) * (C_0 / W ^ 4) / (2 * Real.pi * |ξ_u|) ^ 4 =
            2 * W * (C_0 / W ^ 4) / (2 * Real.pi * |ξ_u|) ^ 4 by ring])
      rw [sub_zero] at hb
      have hmul := mul_le_mul_of_nonneg_right hb (show 0 ≤ (|ξ_u| * W) ^ 4 by positivity)
      have hsimp : B * (2 * W * (C_0 / W ^ 4) / ((2 * Real.pi * |ξ_u|) ^ 4)) * (|ξ_u| * W) ^ 4 =
          2 * C_0 * B * W / (2 * Real.pi) ^ 4 := by
        have h1 : |ξ_u| ≠ 0 := (abs_pos.mpr hξu).ne'
        have h2 : (2 * Real.pi) ^ 4 ≠ 0 := by positivity
        rw [mul_pow, mul_pow]; field_simp [h1, h2, hW.ne']
      rw [hsimp] at hmul
      exact hmul.trans (div_le_self (by positivity) h2pi4)
  -- Bound 3: `(4, 0)` swap + 4 IBPs in `v`: `I * (|ξ_v| * B)^4 ≤ 2 * C_0 * B * W`
  have hI40 : I * (|ξ_v| * B) ^ 4 ≤ 2 * C_0 * B * W := by
    by_cases hξv : ξ_v = 0
    · rw [hξv, abs_zero, zero_mul, zero_pow (by norm_num), mul_zero]; positivity
    · rw [hI_eq, fourier2d_swap_rect (g := fun p => Φ (p.1, α_r * p.1 + p.2)) hshear_cont hsupp ξ_v ξ_u]
      have hb := norm_integral_exp_outer_le (a := -W) (b := W) (ξ := ξ_u) (by linarith)
        (F := fun u => ∫ v : ℝ, (Φ (v, α_r * v + u) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ)))))
        (M := B * (C_0 / B ^ 4) / ((2 * Real.pi * |ξ_v|) ^ 4))
        (fun u hu => MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun v => by
          simp [hsupp v u (Or.inr hu)])))
        (fun u _ => by
          have hd := norm_integral_exp_1d_ibp4_le (a := 0) (b := B) hB (by positivity)
            hξv (hreg_v0 u) (fun v hv => hsupp v u (Or.inl hv)) (fun v _ => hbd40 v u)
          simpa using hd)
      rw [show W - -W = 2 * W by ring] at hb
      have hmul := mul_le_mul_of_nonneg_right hb (show 0 ≤ (|ξ_v| * B) ^ 4 by positivity)
      have hsimp : 2 * W * (B * (C_0 / B ^ 4) / ((2 * Real.pi * |ξ_v|) ^ 4)) * (|ξ_v| * B) ^ 4 =
          2 * C_0 * B * W / (2 * Real.pi) ^ 4 := by
        have h1 : |ξ_v| ≠ 0 := (abs_pos.mpr hξv).ne'
        have h2 : (2 * Real.pi) ^ 4 ≠ 0 := by positivity
        rw [mul_pow, mul_pow]; field_simp [h1, h2, hB.ne']
      rw [hsimp] at hmul
      exact hmul.trans (div_le_self (by positivity) h2pi4)
  -- Bound 4: `(4, 4)` 4 IBPs in `u`, swap, then 4 IBPs in `v`
  have hI44 : I * ((|ξ_v| * B) ^ 4 * (|ξ_u| * W) ^ 4) ≤ 2 * C_0 * B * W := by
    by_cases hξv : ξ_v = 0
    · rw [hξv, abs_zero, zero_mul, zero_pow (by norm_num), zero_mul, mul_zero]; positivity
    · by_cases hξu : ξ_u = 0
      · rw [hξu, abs_zero, zero_mul, zero_pow (by norm_num), mul_zero, mul_zero]; positivity
      · let g4 : ℝ × ℝ → ℝ := fun p => iteratedDeriv 4 (fun u' => Φ (p.1, α_r * p.1 + u')) p.2
        have hg4_supp : ∀ v u : ℝ, (v ∉ Set.Icc 0 B ∨ u ∉ Set.Icc (-W) W) → g4 (v, u) = 0 := by
          intro v u hor; dsimp only [g4]
          rcases hor with hv | hu
          · have h0 : (fun u' => Φ (v, α_r * v + u')) = fun _ => (0 : ℝ) :=
              funext (fun u' => hsupp v u' (Or.inl hv))
            rw [h0, iteratedDeriv_const]; simp
          · have hz := (contDiff_iteratedDeriv_zero_outside (n := 4) (a := -W) (b := W) (by linarith)
              (by exact_mod_cast hreg_u v) (fun u' hu' => hsupp v u' (Or.inr hu')) 4 le_rfl).1
            exact hz u (by by_contra hnot; push Not at hnot; exact hu ⟨hnot.1, hnot.2⟩)
        have hibp_u : ∀ v : ℝ,
            (∫ u : ℝ, (Φ (v, α_r * v + u) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ))))) =
              (1 / (2 * Real.pi * Complex.I * (ξ_u : ℂ))) ^ 4 *
                ∫ u : ℝ, (g4 (v, u) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ)))) :=
          fun v => integral_exp_mul_ibp_four (a := -W) (b := W) (by linarith) hξu (hreg_u v)
            (fun u hu => hsupp v u (Or.inr hu))
        have hstep1 :
            (∫ v : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ)))) *
              ∫ u : ℝ, (Φ (v, α_r * v + u) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ))))) =
            (1 / (2 * Real.pi * Complex.I * (ξ_u : ℂ))) ^ 4 *
              ∫ u : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ)))) *
                ∫ v : ℝ, (g4 (v, u) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ)))) := by
          simp_rw [hibp_u]
          have hpull : (∫ v : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ)))) *
              ((1 / (2 * Real.pi * Complex.I * (ξ_u : ℂ))) ^ 4 *
                ∫ u : ℝ, (g4 (v, u) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ)))))) =
              (1 / (2 * Real.pi * Complex.I * (ξ_u : ℂ))) ^ 4 *
                ∫ v : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ)))) *
                  ∫ u : ℝ, (g4 (v, u) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ)))) := by
            rw [← MeasureTheory.integral_const_mul]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun v => by dsimp only; ring))
          rw [hpull]
          exact congrArg (fun z : ℂ => (1 / (2 * Real.pi * Complex.I * (ξ_u : ℂ))) ^ 4 * z)
            (fourier2d_swap_rect hcont_u4 hg4_supp ξ_v ξ_u)
        rw [hI_eq, hstep1, norm_mul, norm_pow, norm_div, norm_one]
        have hdenu : ‖(2 : ℂ) * Real.pi * Complex.I * (ξ_u : ℂ)‖ = 2 * Real.pi * |ξ_u| := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos]; norm_num
        rw [hdenu]
        have hb := norm_integral_exp_outer_le (a := -W) (b := W) (ξ := ξ_u) (by linarith)
          (F := fun u => ∫ v : ℝ, (g4 (v, u) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ)))))
          (M := B * (C_0 / (B ^ 4 * W ^ 4)) / ((2 * Real.pi * |ξ_v|) ^ 4))
          (fun u hu => MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun v => by
            simp [hg4_supp v u (Or.inr hu)])))
          (fun u _ => by
            have hd := norm_integral_exp_1d_ibp4_le (a := 0) (b := B) hB (by positivity)
              hξv (hreg_v4 u) (fun v hv => hg4_supp v u (Or.inl hv)) (fun v _ => hbd44 v u)
            simpa using hd)
        rw [show W - -W = 2 * W by ring] at hb
        have hcomb := mul_le_mul_of_nonneg_left hb (show 0 ≤ (1 / (2 * Real.pi * |ξ_u|)) ^ 4 by positivity)
        have hmul := mul_le_mul_of_nonneg_right hcomb
          (show 0 ≤ (|ξ_v| * B) ^ 4 * (|ξ_u| * W) ^ 4 by positivity)
        have hsimp : (1 / (2 * Real.pi * |ξ_u|)) ^ 4 *
              (2 * W * (B * (C_0 / (B ^ 4 * W ^ 4)) / ((2 * Real.pi * |ξ_v|) ^ 4))) *
              ((|ξ_v| * B) ^ 4 * (|ξ_u| * W) ^ 4) =
            2 * C_0 * B * W / ((2 * Real.pi) ^ 4 * (2 * Real.pi) ^ 4) := by
          have h1 : |ξ_v| ≠ 0 := (abs_pos.mpr hξv).ne'
          have h2 : |ξ_u| ≠ 0 := (abs_pos.mpr hξu).ne'
          have hp : (2 * Real.pi) ^ 4 ≠ 0 := by positivity
          rw [one_div, inv_pow, mul_pow, mul_pow, mul_pow, mul_pow]
          field_simp [h1, h2, hp, hB.ne', hW.ne']
        rw [hsimp] at hmul
        exact hmul.trans (div_le_self (by positivity) (by nlinarith))
  -- Combine the 4 bounds: `(1 + x)^4 (1 + y)^4 ≤ 64 (1 + x^4)(1 + y^4)`
  rw [le_div_iff₀ (by positivity : 0 < (1 + |ξ_v| * B) ^ 4 * (1 + |ξ_u| * W) ^ 4)]
  have hpow4 : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ 4 ≤ 8 * (1 + t ^ 4) := by
    intro t ht
    have h1 : (1 + t) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (1 - t)]
    have h2 : (1 + t ^ 2) ^ 2 ≤ 2 * (1 + t ^ 4) := by nlinarith [sq_nonneg (1 - t ^ 2)]
    rw [show (1 + t) ^ 4 = ((1 + t) ^ 2) ^ 2 by ring]; nlinarith [sq_nonneg (1 + t)]
  have hprod : (1 + |ξ_v| * B) ^ 4 * (1 + |ξ_u| * W) ^ 4 ≤
      64 * (1 + (|ξ_v| * B) ^ 4 + (|ξ_u| * W) ^ 4 + (|ξ_v| * B) ^ 4 * (|ξ_u| * W) ^ 4) := by
    have hm := mul_le_mul (hpow4 (|ξ_v| * B) (by positivity)) (hpow4 (|ξ_u| * W) (by positivity))
      (by positivity) (by positivity)
    linarith [show 8 * (1 + (|ξ_v| * B) ^ 4) * (8 * (1 + (|ξ_u| * W) ^ 4)) =
      64 * (1 + (|ξ_v| * B) ^ 4 + (|ξ_u| * W) ^ 4 + (|ξ_v| * B) ^ 4 * (|ξ_u| * W) ^ 4) by ring]
  have hnn : 0 ≤ C_0 * B * W := by positivity
  calc I * ((1 + |ξ_v| * B) ^ 4 * (1 + |ξ_u| * W) ^ 4)
      ≤ I * (64 * (1 + (|ξ_v| * B) ^ 4 + (|ξ_u| * W) ^ 4 + (|ξ_v| * B) ^ 4 * (|ξ_u| * W) ^ 4)) :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = 64 * (I + I * (|ξ_v| * B) ^ 4 + I * (|ξ_u| * W) ^ 4 + I * ((|ξ_v| * B) ^ 4 * (|ξ_u| * W) ^ 4)) := by ring
    _ ≤ 64 * (2 * C_0 * B * W + 2 * C_0 * B * W + 2 * C_0 * B * W + 2 * C_0 * B * W) := by linarith
    _ ≤ 10000 * C_0 * B * W := by linarith

/-- Pure `C⁴` variant of `fourier2d_anisotropic_decay_le` requiring ONLY pure 4th derivatives
`|∂_v^4 Φ_shear| ≤ C_0 / B^4` and `|∂_u^4 Φ_shear| ≤ C_0 / W^4` (no mixed derivative needed),
giving exponent `2` on both anisotropic factors (sufficient for absolute 2D summability). -/
theorem fourier2d_anisotropic_decay_c4_le
    (Φ : ℝ × ℝ → ℝ) (α_r B W C_0 : ℝ) (hB : 0 < B) (hW : 0 < W) (hC0 : 0 ≤ C_0)
    (hΦ_cont : Continuous Φ)
    (hsupp : ∀ v u : ℝ, (v ∉ Set.Icc 0 B ∨ u ∉ Set.Icc (-W) W) → Φ (v, α_r * v + u) = 0)
    (hreg_u : ∀ v : ℝ, ContDiff ℝ 4 (fun u => Φ (v, α_r * v + u)))
    (hreg_v0 : ∀ u : ℝ, ContDiff ℝ 4 (fun v => Φ (v, α_r * v + u)))
    (hbd00 : ∀ v u : ℝ, |Φ (v, α_r * v + u)| ≤ C_0)
    (hbd40 : ∀ v u : ℝ, |iteratedDeriv 4 (fun v' => Φ (v', α_r * v' + u)) v| ≤ C_0 / B ^ 4)
    (hbd04 : ∀ v u : ℝ, |iteratedDeriv 4 (fun u' => Φ (v, α_r * v + u')) u| ≤ C_0 / W ^ 4)
    (ξ₁ ξ₂ : ℝ) :
    ‖∫ x : ℝ, ∫ y : ℝ, (Φ (x, y) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((ξ₁ : ℂ) * (x : ℂ) + (ξ₂ : ℂ) * (y : ℂ))))‖ ≤
      10000 * C_0 * B * W / ((1 + |ξ₁ + α_r * ξ₂| * B) ^ 2 * (1 + |ξ₂| * W) ^ 2) := by
  set ξ_v : ℝ := ξ₁ + α_r * ξ₂
  set ξ_u : ℝ := ξ₂
  set I := ‖∫ x : ℝ, ∫ y : ℝ, (Φ (x, y) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (((ξ₁ : ℂ) * (x : ℂ) + (ξ₂ : ℂ) * (y : ℂ))))‖
  have hshear_cont : Continuous (fun p : ℝ × ℝ => Φ (p.1, α_r * p.1 + p.2)) :=
    hΦ_cont.comp (continuous_fst.prodMk ((continuous_const.mul continuous_fst).add continuous_snd))
  have hI_eq : I = ‖∫ v : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ)))) *
      ∫ u : ℝ, (Φ (v, α_r * v + u) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ))))‖ := by
    dsimp only [I, ξ_v, ξ_u]; rw [fourier2d_shear_eq]
  have hIu : I * (1 + |ξ_u| * W) ^ 4 ≤ 272 * C_0 * B * W := by
    rw [hI_eq]
    have hM := norm_integral_exp_outer_le (a := 0) (b := B) (ξ := ξ_v) hB.le
      (F := fun v => ∫ u : ℝ, (Φ (v, α_r * v + u) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ)))))
      (M := 8 * (C_0 + (C_0 / W ^ 4) * (2 * W) ^ 4) * (2 * W) / (1 + |ξ_u| * (2 * W)) ^ 4)
      (fun v hv => MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun u => by
        simp [hsupp v u (Or.inl hv)])))
      (fun v _ => by
        have hd := norm_integral_exp_1d_decay_le (a := -W) (b := W) (by linarith) hC0 (by positivity)
          (hreg_u v) (fun u hu => hsupp v u (Or.inr hu)) (fun u _ => hbd00 v u) (fun u _ => hbd04 v u) ξ_u
        simpa [show W - -W = 2 * W by ring] using hd)
    rw [sub_zero] at hM
    have hle_den : (1 + |ξ_u| * W) ^ 4 ≤ (1 + |ξ_u| * (2 * W)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg ξ_u]) 4
    have hnum_eq : B * (8 * (C_0 + (C_0 / W ^ 4) * (2 * W) ^ 4) * (2 * W)) = 272 * C_0 * B * W := by
      rw [mul_pow]; field_simp [hW.ne']; ring
    calc _ ≤ B * (8 * (C_0 + (C_0 / W ^ 4) * (2 * W) ^ 4) * (2 * W) / (1 + |ξ_u| * (2 * W)) ^ 4) *
            (1 + |ξ_u| * W) ^ 4 := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 272 * C_0 * B * W * ((1 + |ξ_u| * W) ^ 4 / (1 + |ξ_u| * (2 * W)) ^ 4) := by rw [← hnum_eq]; ring
      _ ≤ 272 * C_0 * B * W * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hle_den) (by positivity)
      _ = 272 * C_0 * B * W := mul_one _
  have hIv : I * (1 + |ξ_v| * B) ^ 4 ≤ 272 * C_0 * B * W := by
    rw [hI_eq, fourier2d_swap_rect (g := fun p => Φ (p.1, α_r * p.1 + p.2)) hshear_cont hsupp ξ_v ξ_u]
    have hM := norm_integral_exp_outer_le (a := -W) (b := W) (ξ := ξ_u) (by linarith)
      (F := fun u => ∫ v : ℝ, (Φ (v, α_r * v + u) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ)))))
      (M := 8 * (C_0 + (C_0 / B ^ 4) * B ^ 4) * B / (1 + |ξ_v| * B) ^ 4)
      (fun u hu => MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun v => by
        simp [hsupp v u (Or.inr hu)])))
      (fun u _ => by
        have hd := norm_integral_exp_1d_decay_le (a := 0) (b := B) hB hC0 (by positivity)
          (hreg_v0 u) (fun v hv => hsupp v u (Or.inl hv)) (fun v _ => hbd00 v u) (fun v _ => hbd40 v u) ξ_v
        simpa using hd)
    rw [show W - -W = 2 * W by ring] at hM
    have hnum_eq : 2 * W * (8 * (C_0 + (C_0 / B ^ 4) * B ^ 4) * B) = 32 * C_0 * B * W := by
      field_simp [hB.ne']; ring
    have hpos1 : (1 + |ξ_v| * B) ^ 4 ≠ 0 := by positivity
    have hnn : 0 ≤ C_0 * B * W := by positivity
    calc _ ≤ 2 * W * (8 * (C_0 + (C_0 / B ^ 4) * B ^ 4) * B / (1 + |ξ_v| * B) ^ 4) * (1 + |ξ_v| * B) ^ 4 :=
          mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 32 * C_0 * B * W := by
          rw [show 2 * W * (8 * (C_0 + (C_0 / B ^ 4) * B ^ 4) * B / (1 + |ξ_v| * B) ^ 4) * (1 + |ξ_v| * B) ^ 4 =
            2 * W * (8 * (C_0 + (C_0 / B ^ 4) * B ^ 4) * B) by field_simp [hpos1], hnum_eq]
      _ ≤ 272 * C_0 * B * W := by linarith
  rw [le_div_iff₀ (by positivity : 0 < (1 + |ξ_v| * B) ^ 2 * (1 + |ξ_u| * W) ^ 2)]
  have hsq : (I * ((1 + |ξ_v| * B) ^ 2 * (1 + |ξ_u| * W) ^ 2)) ^ 2 ≤ (272 * C_0 * B * W) ^ 2 := by
    rw [show (I * ((1 + |ξ_v| * B) ^ 2 * (1 + |ξ_u| * W) ^ 2)) ^ 2 =
      (I * (1 + |ξ_v| * B) ^ 4) * (I * (1 + |ξ_u| * W) ^ 4) by ring, sq (272 * C_0 * B * W)]
    exact mul_le_mul hIv hIu (by positivity) (by positivity)
  have hle272 : I * ((1 + |ξ_v| * B) ^ 2 * (1 + |ξ_u| * W) ^ 2) ≤ 272 * C_0 * B * W := by
    nlinarith [sq_nonneg (I * ((1 + |ξ_v| * B) ^ 2 * (1 + |ξ_u| * W) ^ 2) - 272 * C_0 * B * W),
      show (0 : ℝ) ≤ I * ((1 + |ξ_v| * B) ^ 2 * (1 + |ξ_u| * W) ^ 2) by positivity,
      show (0 : ℝ) ≤ 272 * C_0 * B * W by positivity]
  have hnn : 0 ≤ C_0 * B * W := by positivity
  linarith

/-! ### Section 2: 2D Poisson Summation on a General Shifted 2D Integer Sublattice -/

private lemma summable_inv_one_add_abs_sq :
    Summable (fun m : ℤ => (1 : ℝ) / (1 + |(m : ℝ)|) ^ 2) := by
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ)) ^ 2) := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
    have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr hbase
    refine hshift.congr (fun n => ?_)
    push_cast; rw [one_div]; ring_nf
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine hnat.congr (fun n => ?_)
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · refine hnat.congr (fun n => ?_)
    simp [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

private lemma summable_prod_inv_sq :
    Summable (fun m : ℤ × ℤ => (1 : ℝ) / ((1 + |(m.1 : ℝ)|) ^ 2 * (1 + |(m.2 : ℝ)|) ^ 2)) := by
  have h := summable_inv_one_add_abs_sq.mul_of_nonneg summable_inv_one_add_abs_sq
    (fun _ => by positivity) (fun _ => by positivity)
  refine h.congr (fun m => ?_)
  simp only [one_div, mul_inv]

private lemma integral_2d_affine_change {g : ℝ × ℝ → ℂ} (hg_cont : Continuous g)
    (hg_supp : ∃ R : ℝ, 0 < R ∧ ∀ p : ℝ × ℝ, R < |p.1| ∨ R < |p.2| → g p = 0)
    (u₀ v₀ a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (hD : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) :
    ∫ t₁ : ℝ, ∫ t₂ : ℝ, g (u₀ + a₁₁ * t₁ + a₁₂ * t₂, v₀ + a₂₁ * t₁ + a₂₂ * t₂) =
      (|(a₁₁ * a₂₂ - a₁₂ * a₂₁)⁻¹| : ℝ) • ∫ x : ℝ, ∫ y : ℝ, g (x, y) := by
  rcases hg_supp with ⟨R, hR, hsupp⟩
  set D : ℝ := a₁₁ * a₂₂ - a₁₂ * a₂₁
  -- Compact support of the affinely pulled-back integrand
  have hcomp_int : ∀ (c₁ c₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℝ), b₁₁ * b₂₂ - b₁₂ * b₂₁ ≠ 0 →
      MeasureTheory.Integrable
        (Function.uncurry (fun s₁ s₂ : ℝ => g (c₁ + b₁₁ * s₁ + b₁₂ * s₂, c₂ + b₂₁ * s₁ + b₂₂ * s₂)))
        (MeasureTheory.volume.prod MeasureTheory.volume) := by
    intro c₁ c₂ b₁₁ b₁₂ b₂₁ b₂₂ hdet
    have hcont : Continuous (fun p : ℝ × ℝ => g (c₁ + b₁₁ * p.1 + b₁₂ * p.2, c₂ + b₂₁ * p.1 + b₂₂ * p.2)) :=
      hg_cont.comp (((continuous_const.add (continuous_const.mul continuous_fst)).add
        (continuous_const.mul continuous_snd)).prodMk
        ((continuous_const.add (continuous_const.mul continuous_fst)).add
          (continuous_const.mul continuous_snd)))
    let S : ℝ := (|b₂₂| + |b₁₂| + |b₂₁| + |b₁₁| + 1) * (R + |c₁| + |c₂| + 1) / |b₁₁ * b₂₂ - b₁₂ * b₂₁| + 1
    have hcs : HasCompactSupport (fun p : ℝ × ℝ => g (c₁ + b₁₁ * p.1 + b₁₂ * p.2, c₂ + b₂₁ * p.1 + b₂₂ * p.2)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Set.Icc (-S) S ×ˢ Set.Icc (-S) S)) (fun p hp => ?_)
      have hnot_out : ¬ (R < |c₁ + b₁₁ * p.1 + b₁₂ * p.2| ∨ R < |c₂ + b₂₁ * p.1 + b₂₂ * p.2|) := by
        intro hor; exact hp (hsupp _ hor)
      push Not at hnot_out
      set x := c₁ + b₁₁ * p.1 + b₁₂ * p.2
      set y := c₂ + b₂₁ * p.1 + b₂₂ * p.2
      have hdet_pos : 0 < |b₁₁ * b₂₂ - b₁₂ * b₂₁| := abs_pos.mpr hdet
      have hinv1 : (b₁₁ * b₂₂ - b₁₂ * b₂₁) * p.1 = b₂₂ * (x - c₁) - b₁₂ * (y - c₂) := by
        dsimp only [x, y]; ring
      have hinv2 : (b₁₁ * b₂₂ - b₁₂ * b₂₁) * p.2 = -b₂₁ * (x - c₁) + b₁₁ * (y - c₂) := by
        dsimp only [x, y]; ring
      have hx1 : |x - c₁| ≤ R + |c₁| := (abs_sub x c₁).trans (by linarith [hnot_out.1])
      have hy1 : |y - c₂| ≤ R + |c₂| := (abs_sub y c₂).trans (by linarith [hnot_out.2])
      have hp1_le : |p.1| ≤ S := by
        have h1 : |b₁₁ * b₂₂ - b₁₂ * b₂₁| * |p.1| = |b₂₂ * (x - c₁) - b₁₂ * (y - c₂)| := by
          rw [← abs_mul, hinv1]
        have h2 : |b₂₂ * (x - c₁) - b₁₂ * (y - c₂)| ≤ |b₂₂| * |x - c₁| + |b₁₂| * |y - c₂| := by
          calc _ ≤ |b₂₂ * (x - c₁)| + |b₁₂ * (y - c₂)| := abs_sub _ _
            _ = _ := by rw [abs_mul, abs_mul]
        have h3 : |b₂₂| * |x - c₁| + |b₁₂| * |y - c₂| ≤
            (|b₂₂| + |b₁₂| + |b₂₁| + |b₁₁| + 1) * (R + |c₁| + |c₂| + 1) := by
          nlinarith [abs_nonneg b₂₂, abs_nonneg b₁₂, abs_nonneg b₂₁, abs_nonneg b₁₁,
            abs_nonneg c₁, abs_nonneg c₂, abs_nonneg (x - c₁), abs_nonneg (y - c₂)]
        have h4 : |p.1| ≤ (|b₂₂| + |b₁₂| + |b₂₁| + |b₁₁| + 1) * (R + |c₁| + |c₂| + 1) / |b₁₁ * b₂₂ - b₁₂ * b₂₁| := by
          rw [le_div_iff₀ hdet_pos]; linarith
        dsimp only [S]; linarith
      have hp2_le : |p.2| ≤ S := by
        have h1 : |b₁₁ * b₂₂ - b₁₂ * b₂₁| * |p.2| = |-b₂₁ * (x - c₁) + b₁₁ * (y - c₂)| := by
          rw [← abs_mul, hinv2]
        have h2 : |-b₂₁ * (x - c₁) + b₁₁ * (y - c₂)| ≤ |b₂₁| * |x - c₁| + |b₁₁| * |y - c₂| := by
          calc _ ≤ |-b₂₁ * (x - c₁)| + |b₁₁ * (y - c₂)| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_neg, abs_mul]
        have h3 : |b₂₁| * |x - c₁| + |b₁₁| * |y - c₂| ≤
            (|b₂₂| + |b₁₂| + |b₂₁| + |b₁₁| + 1) * (R + |c₁| + |c₂| + 1) := by
          nlinarith [abs_nonneg b₂₂, abs_nonneg b₁₂, abs_nonneg b₂₁, abs_nonneg b₁₁,
            abs_nonneg c₁, abs_nonneg c₂, abs_nonneg (x - c₁), abs_nonneg (y - c₂)]
        have h4 : |p.2| ≤ (|b₂₂| + |b₁₂| + |b₂₁| + |b₁₁| + 1) * (R + |c₁| + |c₂| + 1) / |b₁₁ * b₂₂ - b₁₂ * b₂₁| := by
          rw [le_div_iff₀ hdet_pos]; linarith
        dsimp only [S]; linarith
      exact ⟨abs_le.mp hp1_le, abs_le.mp hp2_le⟩
    exact hcont.integrable_of_hasCompactSupport hcs
  by_cases ha11 : a₁₁ ≠ 0
  · -- Case 1: `a₁₁ ≠ 0`
    rw [MeasureTheory.integral_integral_swap (hcomp_int u₀ v₀ a₁₁ a₁₂ a₂₁ a₂₂ hD)]
    have hinner1 : ∀ t₂ : ℝ,
        (∫ t₁ : ℝ, g (u₀ + a₁₁ * t₁ + a₁₂ * t₂, v₀ + a₂₁ * t₁ + a₂₂ * t₂)) =
        (|a₁₁⁻¹| : ℝ) • ∫ x : ℝ, g (x, v₀ - (a₂₁ / a₁₁) * u₀ + (a₂₁ / a₁₁) * x + (D / a₁₁) * t₂) := by
      intro t₂
      have h1 : ∀ t₁ : ℝ,
          g (u₀ + a₁₁ * t₁ + a₁₂ * t₂, v₀ + a₂₁ * t₁ + a₂₂ * t₂) =
          g (a₁₁ * t₁ + (u₀ + a₁₂ * t₂),
             (a₂₁ / a₁₁) * (a₁₁ * t₁ + (u₀ + a₁₂ * t₂)) + (v₀ - (a₂₁ / a₁₁) * u₀ + (D / a₁₁) * t₂)) := by
        intro t₁; congr 1; ext
        · ring
        · dsimp only [D]; field_simp [ha11]; ring
      simp_rw [h1]
      have hmul := MeasureTheory.Measure.integral_comp_mul_left
        (fun s : ℝ => g (s + (u₀ + a₁₂ * t₂),
          (a₂₁ / a₁₁) * (s + (u₀ + a₁₂ * t₂)) + (v₀ - (a₂₁ / a₁₁) * u₀ + (D / a₁₁) * t₂))) a₁₁
      rw [hmul]
      congr 1
      have hadd := MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume)
        (fun x : ℝ => g (x, (a₂₁ / a₁₁) * x + (v₀ - (a₂₁ / a₁₁) * u₀ + (D / a₁₁) * t₂)))
        (u₀ + a₁₂ * t₂)
      rw [hadd]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => by dsimp only; congr 1; ring))
    simp_rw [hinner1]
    rw [MeasureTheory.integral_smul]
    have hdet2 : (0 : ℝ) * (a₂₁ / a₁₁) - 1 * (D / a₁₁) ≠ 0 := by
      simp only [zero_mul, zero_sub, one_mul, neg_ne_zero]
      exact div_ne_zero hD ha11
    have hswap2 := MeasureTheory.integral_integral_swap
      (hcomp_int 0 (v₀ - (a₂₁ / a₁₁) * u₀) 0 1 (D / a₁₁) (a₂₁ / a₁₁) hdet2)
    have hswap2' : (∫ t₂ : ℝ, ∫ x : ℝ, g (x, v₀ - (a₂₁ / a₁₁) * u₀ + (a₂₁ / a₁₁) * x + (D / a₁₁) * t₂)) =
        ∫ x : ℝ, ∫ t₂ : ℝ, g (x, v₀ - (a₂₁ / a₁₁) * u₀ + (a₂₁ / a₁₁) * x + (D / a₁₁) * t₂) := by
      convert hswap2 using 2
      · ext t₂; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => by dsimp only; congr 1; ext <;> ring))
      · ext x; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t₂ => by dsimp only; congr 1; ext <;> ring))
    rw [hswap2']
    have hinner2 : ∀ x : ℝ,
        (∫ t₂ : ℝ, g (x, v₀ - (a₂₁ / a₁₁) * u₀ + (a₂₁ / a₁₁) * x + (D / a₁₁) * t₂)) =
        (|(D / a₁₁)⁻¹| : ℝ) • ∫ y : ℝ, g (x, y) := by
      intro x
      have hmul := MeasureTheory.Measure.integral_comp_mul_left
        (fun s : ℝ => g (x, v₀ - (a₂₁ / a₁₁) * u₀ + (a₂₁ / a₁₁) * x + s)) (D / a₁₁)
      rw [hmul]; congr 1
      exact MeasureTheory.integral_add_left_eq_self (μ := MeasureTheory.volume) (fun y : ℝ => g (x, y))
        (v₀ - (a₂₁ / a₁₁) * u₀ + (a₂₁ / a₁₁) * x)
    simp_rw [hinner2]
    rw [MeasureTheory.integral_smul, smul_smul]
    congr 1
    rw [← abs_mul, ← mul_inv]
    congr 1; congr 1
    field_simp [ha11]
  · -- Case 2: `a₁₁ = 0`, so `a₁₂ ≠ 0`, `a₂₁ ≠ 0`, `D = -a₁₂ * a₂₁`
    push Not at ha11
    have hD_eq : D = -a₁₂ * a₂₁ := by dsimp only [D]; rw [ha11]; ring
    have ha12 : a₁₂ ≠ 0 := by intro h0; rw [h0] at hD_eq; simp at hD_eq; exact hD hD_eq
    have ha21 : a₂₁ ≠ 0 := by intro h0; rw [h0] at hD_eq; simp at hD_eq; exact hD hD_eq
    have hinner1 : ∀ t₁ : ℝ,
        (∫ t₂ : ℝ, g (u₀ + a₁₁ * t₁ + a₁₂ * t₂, v₀ + a₂₁ * t₁ + a₂₂ * t₂)) =
        (|a₁₂⁻¹| : ℝ) • ∫ x : ℝ, g (x, v₀ - (a₂₂ / a₁₂) * u₀ + (a₂₂ / a₁₂) * x + a₂₁ * t₁) := by
      intro t₁
      have h1 : ∀ t₂ : ℝ,
          g (u₀ + a₁₁ * t₁ + a₁₂ * t₂, v₀ + a₂₁ * t₁ + a₂₂ * t₂) =
          g (a₁₂ * t₂ + u₀, (a₂₂ / a₁₂) * (a₁₂ * t₂ + u₀) + (v₀ - (a₂₂ / a₁₂) * u₀ + a₂₁ * t₁)) := by
        intro t₂; rw [ha11]; congr 1; ext
        · ring
        · field_simp [ha12]; ring
      simp_rw [h1]
      have hmul := MeasureTheory.Measure.integral_comp_mul_left
        (fun s : ℝ => g (s + u₀, (a₂₂ / a₁₂) * (s + u₀) + (v₀ - (a₂₂ / a₁₂) * u₀ + a₂₁ * t₁))) a₁₂
      rw [hmul]; congr 1
      have hadd := MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume)
        (fun x : ℝ => g (x, (a₂₂ / a₁₂) * x + (v₀ - (a₂₂ / a₁₂) * u₀ + a₂₁ * t₁))) u₀
      rw [hadd]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => by dsimp only; congr 1; ring))
    simp_rw [hinner1]
    rw [MeasureTheory.integral_smul]
    have hdet2 : (0 : ℝ) * (a₂₂ / a₁₂) - 1 * a₂₁ ≠ 0 := by simpa using ha21
    have hswap2 := MeasureTheory.integral_integral_swap
      (hcomp_int 0 (v₀ - (a₂₂ / a₁₂) * u₀) 0 1 a₂₁ (a₂₂ / a₁₂) hdet2)
    have hswap2' : (∫ t₁ : ℝ, ∫ x : ℝ, g (x, v₀ - (a₂₂ / a₁₂) * u₀ + (a₂₂ / a₁₂) * x + a₂₁ * t₁)) =
        ∫ x : ℝ, ∫ t₁ : ℝ, g (x, v₀ - (a₂₂ / a₁₂) * u₀ + (a₂₂ / a₁₂) * x + a₂₁ * t₁) := by
      convert hswap2 using 2
      · ext t₁; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => by dsimp only; congr 1; ext <;> ring))
      · ext x; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t₁ => by dsimp only; congr 1; ext <;> ring))
    rw [hswap2']
    have hinner2 : ∀ x : ℝ,
        (∫ t₁ : ℝ, g (x, v₀ - (a₂₂ / a₁₂) * u₀ + (a₂₂ / a₁₂) * x + a₂₁ * t₁)) =
        (|a₂₁⁻¹| : ℝ) • ∫ y : ℝ, g (x, y) := by
      intro x
      have hmul := MeasureTheory.Measure.integral_comp_mul_left
        (fun s : ℝ => g (x, v₀ - (a₂₂ / a₁₂) * u₀ + (a₂₂ / a₁₂) * x + s)) a₂₁
      rw [hmul]; congr 1
      exact MeasureTheory.integral_add_left_eq_self (μ := MeasureTheory.volume) (fun y : ℝ => g (x, y))
        (v₀ - (a₂₂ / a₁₂) * u₀ + (a₂₂ / a₁₂) * x)
    simp_rw [hinner2]
    rw [MeasureTheory.integral_smul, smul_smul]
    congr 1
    rw [← abs_mul, ← mul_inv, hD_eq, abs_inv, abs_inv]
    congr 1
    rw [show -a₁₂ * a₂₁ = -(a₁₂ * a₂₁) by ring, abs_neg]

/-- Helper: 1D compactly supported `C⁴` Poisson summation at `x = 0` via Mathlib's `Real.tsum_eq_tsum_fourier`. -/
private lemma poisson_1d_at_zero (g : ℝ → ℂ) (hg_cont : Continuous g)
    (S : ℝ) (_hS : 0 < S) (hsupp : ∀ t : ℝ, S < |t| → g t = 0)
    (hsum : Summable (fun m : ℤ => ∫ t : ℝ, g t * Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) * (t : ℂ))))) :
    ∑' n : ℤ, g (n : ℝ) =
      ∑' m : ℤ, ∫ t : ℝ, g t * Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) * (t : ℂ))) := by
  let fc : C(ℝ, ℂ) := ⟨g, hg_cont⟩
  have h_norm : ∀ K : TopologicalSpace.Compacts ℝ,
      Summable (fun n : ℤ => ‖(fc.comp (ContinuousMap.addRight (n : ℝ))).restrict K‖) := by
    intro K
    obtain ⟨R, hKR⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let N : ℕ := Nat.ceil (S + |R| + 1)
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun n hn => ?_)
    have hn_gt : S + |R| < |(n : ℝ)| := by
      have hnot := Finset.mem_Icc.not.mp hn
      have hceil : S + |R| + 1 ≤ (N : ℝ) := Nat.le_ceil _
      by_cases hlt : n < -(N : ℤ)
      · have h1 : (n : ℝ) < -(N : ℝ) := by exact_mod_cast hlt
        have hn_neg : (n : ℝ) < 0 := by linarith [abs_nonneg R]
        rw [abs_of_neg hn_neg]; linarith
      · have hgt : (N : ℤ) < n := by omega
        have h1 : (N : ℝ) < (n : ℝ) := by exact_mod_cast hgt
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [abs_nonneg R]
        rw [abs_of_pos hn_pos]; linarith
    have hzero : (fc.comp (ContinuousMap.addRight (n : ℝ))).restrict K = 0 := by
      ext ⟨x, hx⟩
      change g (x + (n : ℝ)) = 0
      apply hsupp
      have hxR : |x| ≤ R := by
        have hmem := hKR hx
        simpa [Metric.mem_closedBall, Real.dist_eq] using hmem
      have htri : |(n : ℝ)| ≤ |x + (n : ℝ)| + |x| := by
        have h1 := abs_add_le (x + (n : ℝ)) (-x)
        simpa using h1
      linarith [le_abs_self R]
    rw [hzero, norm_zero]
  have hf_eq : ∀ m : ℤ, 𝓕 (fc : ℝ → ℂ) (m : ℝ) =
      ∫ t : ℝ, g t * Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) * (t : ℂ))) := by
    intro m
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
    change Complex.exp (((-2 * Real.pi * t * (m : ℝ) : ℝ) : ℂ) * Complex.I) * g t =
      g t * Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) * (t : ℂ)))
    rw [mul_comm]; congr 2; push_cast; ring
  have hsum_f : Summable (fun m : ℤ => 𝓕 (fc : ℝ → ℂ) (m : ℝ)) := by
    simpa [hf_eq] using hsum
  have hpois := Real.tsum_eq_tsum_fourier h_norm hsum_f 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one] at hpois
  simp_rw [hf_eq] at hpois
  exact hpois

/-- 2D Poisson summation on `ℤ × ℤ` for compactly supported `ContDiff ℝ 4` real-valued `F : ℝ × ℝ → ℝ`. -/
private lemma poisson_2d_unit_lattice (F : ℝ × ℝ → ℝ) (hF_c4 : ContDiff ℝ 4 F)
    (S : ℝ) (hS : 0 < S) (hsupp : ∀ p : ℝ × ℝ, S < |p.1| ∨ S < |p.2| → F p = 0) :
    Summable (fun m : ℤ × ℤ =>
      ‖∫ t₁ : ℝ, ∫ t₂ : ℝ, (F (t₁, t₂) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((m.1 : ℂ) * (t₁ : ℂ) + (m.2 : ℂ) * (t₂ : ℂ))))‖) ∧
    (∑' p : ℤ × ℤ, (F ((p.1 : ℝ), (p.2 : ℝ)) : ℂ)) =
      ∑' m : ℤ × ℤ, ∫ t₁ : ℝ, ∫ t₂ : ℝ, (F (t₁, t₂) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((m.1 : ℂ) * (t₁ : ℂ) + (m.2 : ℂ) * (t₂ : ℂ)))) := by
  -- Extract uniform `C⁰` and `C⁴` bounds on `[-S, S] × [-S, S]` via `iteratedFDeriv`
  have hcomp_K : IsCompact (Set.Icc (-S) S ×ˢ Set.Icc (-S) S) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M0, hM0_bd⟩ := hcomp_K.exists_bound_of_continuousOn hF_c4.continuous.continuousOn
  have hM0_nn : 0 ≤ max M0 0 := le_max_right _ _
  set M0' := max M0 0
  have hF_bd : ∀ p : ℝ × ℝ, |F p| ≤ M0' := by
    intro p
    by_cases hp : p ∈ Set.Icc (-S) S ×ˢ Set.Icc (-S) S
    · have h1 : |F p| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0_bd p hp
      exact h1.trans (le_max_left _ _)
    · have hor : S < |p.1| ∨ S < |p.2| := by
        by_contra hnot; push Not at hnot
        exact hp ⟨abs_le.mp hnot.1, abs_le.mp hnot.2⟩
      rw [hsupp p hor, abs_zero]; exact hM0_nn
  have hcont_f4 : Continuous (fun p : ℝ × ℝ => iteratedFDeriv ℝ 4 F p) :=
    hF_c4.continuous_iteratedFDeriv le_rfl
  obtain ⟨M4, hM4_bd⟩ := hcomp_K.exists_bound_of_continuousOn hcont_f4.continuousOn
  have hM4_nn : 0 ≤ max M4 0 := le_max_right _ _
  set M4' := max M4 0
  have hF4_bd1 : ∀ t₁ ∈ Set.Icc (-S) S, ∀ t₂ ∈ Set.Icc (-S) S, |iteratedDeriv 4 (fun s => F (s, t₂)) t₁| ≤ M4' := by
    intro t₁ ht₁ t₂ ht₂
    have hcomp_eq : (fun s : ℝ => F (s, t₂)) = (fun z : ℝ × ℝ => F (z + (0, t₂))) ∘
        (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
      ext s; simp
    rw [hcomp_eq, iteratedDeriv_eq_iteratedFDeriv]
    have hc_add : ContDiff ℝ 4 (fun z : ℝ × ℝ => F (z + (0, t₂))) :=
      hF_c4.comp (contDiff_id.add contDiff_const)
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.inl ℝ ℝ ℝ) hc_add t₁ le_rfl,
      iteratedFDeriv_comp_add_right]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearMap.inl_apply,
      Prod.mk_add_mk, add_zero, zero_add]
    have hle := (iteratedFDeriv ℝ 4 F (t₁, t₂)).le_opNorm (fun _ => ((1 : ℝ), (0 : ℝ)))
    have hprod1 : (∏ _i : Fin 4, ‖((1 : ℝ), (0 : ℝ))‖) = 1 := by
      simp [Prod.norm_def]
    rw [hprod1, mul_one, Real.norm_eq_abs] at hle
    exact hle.trans ((hM4_bd (t₁, t₂) ⟨ht₁, ht₂⟩).trans (le_max_left _ _))
  have hF4_bd2 : ∀ t₁ ∈ Set.Icc (-S) S, ∀ t₂ ∈ Set.Icc (-S) S, |iteratedDeriv 4 (fun s => F (t₁, s)) t₂| ≤ M4' := by
    intro t₁ ht₁ t₂ ht₂
    have hcomp_eq : (fun s : ℝ => F (t₁, s)) = (fun z : ℝ × ℝ => F ((t₁, 0) + z)) ∘
        (ContinuousLinearMap.inr ℝ ℝ ℝ) := by
      ext s; simp
    rw [hcomp_eq, iteratedDeriv_eq_iteratedFDeriv]
    have hc_add : ContDiff ℝ 4 (fun z : ℝ × ℝ => F ((t₁, 0) + z)) :=
      hF_c4.comp (contDiff_const.add contDiff_id)
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.inr ℝ ℝ ℝ) hc_add t₂ le_rfl,
      iteratedFDeriv_comp_add_left]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk, add_zero, zero_add]
    have hle := (iteratedFDeriv ℝ 4 F (t₁, t₂)).le_opNorm (fun _ => ((0 : ℝ), (1 : ℝ)))
    have hprod1 : (∏ _i : Fin 4, ‖((0 : ℝ), (1 : ℝ))‖) = 1 := by
      simp [Prod.norm_def]
    rw [hprod1, mul_one, Real.norm_eq_abs] at hle
    exact hle.trans ((hM4_bd (t₁, t₂) ⟨ht₁, ht₂⟩).trans (le_max_left _ _))
  -- Pointwise 1D Fourier decay in `t₂` (for fixed `t₁`) and in `t₁` (for fixed `t₂`)
  have hslice_c4_2 : ∀ t₁ : ℝ, ContDiff ℝ 4 (fun t₂ => F (t₁, t₂)) := fun t₁ =>
    hF_c4.comp (contDiff_const.prodMk contDiff_id)
  have hslice_c4_1 : ∀ t₂ : ℝ, ContDiff ℝ 4 (fun t₁ => F (t₁, t₂)) := fun t₂ =>
    hF_c4.comp (contDiff_id.prodMk contDiff_const)
  let K_dec : ℝ := 8 * (M0' + M4' * (2 * S) ^ 4) * (2 * S) / (min 1 (2 * S)) ^ 4
  have hK_nn : 0 ≤ K_dec := by positivity
  have hmin_pos : 0 < min 1 (2 * S) := lt_min zero_lt_one (by positivity)
  have h1d_decay2 : ∀ (t₁ : ℝ) (m₂ : ℤ),
      ‖∫ t₂ : ℝ, (F (t₁, t₂) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((m₂ : ℂ) * (t₂ : ℂ)))‖ ≤
        K_dec / (1 + |(m₂ : ℝ)|) ^ 4 := by
    intro t₁ m₂
    by_cases ht₁ : t₁ ∈ Set.Icc (-S) S
    · have hsupp2 : ∀ t₂ : ℝ, t₂ ∉ Set.Icc (-S) S → F (t₁, t₂) = 0 := fun t₂ ht =>
        hsupp (t₁, t₂) (Or.inr (by by_contra hle; push Not at hle; exact ht (abs_le.mp hle)))
      have hd := norm_integral_exp_1d_decay_le (a := -S) (b := S) (by linarith) hM0_nn hM4_nn
        (hslice_c4_2 t₁) hsupp2 (fun t₂ _ => hF_bd (t₁, t₂)) (fun t₂ ht₂ => hF4_bd2 t₁ ht₁ t₂ ht₂) (m₂ : ℝ)
      rw [show S - -S = 2 * S by ring] at hd
      have hden_ge : min 1 (2 * S) * (1 + |(m₂ : ℝ)|) ≤ 1 + |(m₂ : ℝ)| * (2 * S) := by
        have h1 : min 1 (2 * S) ≤ 1 := min_le_left _ _
        have h2 : min 1 (2 * S) ≤ 2 * S := min_le_right _ _
        nlinarith [abs_nonneg (m₂ : ℝ)]
      have hden4 : (min 1 (2 * S)) ^ 4 * (1 + |(m₂ : ℝ)|) ^ 4 ≤ (1 + |(m₂ : ℝ)| * (2 * S)) ^ 4 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hden_ge 4
      have hstep := hd.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden4)
      dsimp only [K_dec]; rwa [div_div]
    · have hgt : S < |t₁| := by by_contra hle; push Not at hle; exact ht₁ (abs_le.mp hle)
      rw [MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun t₂ => by
        simp [hsupp (t₁, t₂) (Or.inl hgt)])), norm_zero]
      positivity
  have h1d_decay1 : ∀ (t₂ : ℝ) (m₁ : ℤ),
      ‖∫ t₁ : ℝ, (F (t₁, t₂) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((m₁ : ℂ) * (t₁ : ℂ)))‖ ≤
        K_dec / (1 + |(m₁ : ℝ)|) ^ 4 := by
    intro t₂ m₁
    by_cases ht₂ : t₂ ∈ Set.Icc (-S) S
    · have hsupp1 : ∀ t₁ : ℝ, t₁ ∉ Set.Icc (-S) S → F (t₁, t₂) = 0 := fun t₁ ht =>
        hsupp (t₁, t₂) (Or.inl (by by_contra hle; push Not at hle; exact ht (abs_le.mp hle)))
      have hd := norm_integral_exp_1d_decay_le (a := -S) (b := S) (by linarith) hM0_nn hM4_nn
        (hslice_c4_1 t₂) hsupp1 (fun t₁ _ => hF_bd (t₁, t₂)) (fun t₁ ht₁ => hF4_bd1 t₁ ht₁ t₂ ht₂) (m₁ : ℝ)
      rw [show S - -S = 2 * S by ring] at hd
      have hden_ge : min 1 (2 * S) * (1 + |(m₁ : ℝ)|) ≤ 1 + |(m₁ : ℝ)| * (2 * S) := by
        have h1 : min 1 (2 * S) ≤ 1 := min_le_left _ _
        have h2 : min 1 (2 * S) ≤ 2 * S := min_le_right _ _
        nlinarith [abs_nonneg (m₁ : ℝ)]
      have hden4 : (min 1 (2 * S)) ^ 4 * (1 + |(m₁ : ℝ)|) ^ 4 ≤ (1 + |(m₁ : ℝ)| * (2 * S)) ^ 4 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hden_ge 4
      have hstep := hd.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden4)
      dsimp only [K_dec]; rwa [div_div]
    · have hgt : S < |t₂| := by by_contra hle; push Not at hle; exact ht₂ (abs_le.mp hle)
      rw [MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun t₁ => by
        simp [hsupp (t₁, t₂) (Or.inr hgt)])), norm_zero]
      positivity
  -- Define 2D Fourier transform `Fhat m`
  let Fhat : ℤ × ℤ → ℂ := fun m =>
    ∫ t₁ : ℝ, ∫ t₂ : ℝ, (F (t₁, t₂) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (((m.1 : ℂ) * (t₁ : ℂ) + (m.2 : ℂ) * (t₂ : ℂ))))
  have hF_int : ∀ m : ℤ × ℤ, MeasureTheory.Integrable
      (Function.uncurry (fun t₁ t₂ : ℝ => (F (t₁, t₂) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((m.1 : ℂ) * (t₁ : ℂ) + (m.2 : ℂ) * (t₂ : ℂ))))))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    intro m
    have hcont : Continuous (fun p : ℝ × ℝ => (F p : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((m.1 : ℂ) * (p.1 : ℂ) + (m.2 : ℂ) * (p.2 : ℂ))))) := by
      refine (Complex.continuous_ofReal.comp hF_c4.continuous).mul ?_
      exact Complex.continuous_exp.comp (continuous_const.mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))))
    have hcs : HasCompactSupport (fun p : ℝ × ℝ => (F p : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((m.1 : ℂ) * (p.1 : ℂ) + (m.2 : ℂ) * (p.2 : ℂ))))) := by
      refine HasCompactSupport.of_support_subset_isCompact hcomp_K (fun p hp => ?_)
      by_contra hnot
      have hor : S < |p.1| ∨ S < |p.2| := by
        by_contra hle; push Not at hle; exact hnot ⟨abs_le.mp hle.1, abs_le.mp hle.2⟩
      simp [Function.mem_support, hsupp p hor] at hp
    exact hcont.integrable_of_hasCompactSupport hcs
  -- Bound `‖Fhat m‖ ≤ 2 * S * K_dec / (1 + |m.2|)^4` and `≤ 2 * S * K_dec / (1 + |m.1|)^4`
  have hFhat_bd2 : ∀ m : ℤ × ℤ, ‖Fhat m‖ ≤ (2 * S * K_dec) / (1 + |(m.2 : ℝ)|) ^ 4 := by
    intro m
    have hsplit : Fhat m = ∫ t₁ in (-S)..S,
        Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℂ) * (t₁ : ℂ))) *
          ∫ t₂ : ℝ, (F (t₁, t₂) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((m.2 : ℂ) * (t₂ : ℂ))) := by
      dsimp only [Fhat]
      have h1 : ∀ t₁ : ℝ,
          (∫ t₂ : ℝ, (F (t₁, t₂) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (((m.1 : ℂ) * (t₁ : ℂ) + (m.2 : ℂ) * (t₂ : ℂ))))) =
          Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℂ) * (t₁ : ℂ))) *
            ∫ t₂ : ℝ, (F (t₁, t₂) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((m.2 : ℂ) * (t₂ : ℂ))) := by
        intro t₁
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t₂ => ?_))
        dsimp only
        have he : Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℂ) * (t₁ : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * ((m.2 : ℂ) * (t₂ : ℂ))) =
            Complex.exp (-2 * Real.pi * Complex.I * (((m.1 : ℂ) * (t₁ : ℂ) + (m.2 : ℂ) * (t₂ : ℂ)))) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [← he]; ring
      simp_rw [h1]
      rw [intervalIntegral.integral_of_le (by linarith : -S ≤ S), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      symm
      exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun t₁ ht₁ => by
        have hgt : S < |t₁| := by by_contra hle; push Not at hle; exact ht₁ (abs_le.mp hle)
        rw [MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun t₂ => by
          simp [hsupp (t₁, t₂) (Or.inl hgt)])), mul_zero])
    rw [hsplit]
    calc ‖∫ t₁ in (-S)..S, Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℂ) * (t₁ : ℂ))) *
            ∫ t₂ : ℝ, (F (t₁, t₂) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((m.2 : ℂ) * (t₂ : ℂ)))‖
        ≤ (K_dec / (1 + |(m.2 : ℝ)|) ^ 4) * |S - (-S)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (fun t₁ _ => by
            rw [norm_mul]
            have he : ‖Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℂ) * (t₁ : ℂ)))‖ = 1 := by
              have harg : -2 * Real.pi * Complex.I * ((m.1 : ℂ) * (t₁ : ℂ)) =
                  ((-2 * Real.pi * (m.1 : ℝ) * t₁ : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            rw [he, one_mul]; exact h1d_decay2 t₁ m.2)
      _ = (2 * S * K_dec) / (1 + |(m.2 : ℝ)|) ^ 4 := by
          have habs : |S - (-S)| = 2 * S := by
            rw [show S - (-S) = 2 * S by ring, abs_of_pos (by positivity)]
          rw [habs]; ring
  have hFhat_bd1 : ∀ m : ℤ × ℤ, ‖Fhat m‖ ≤ (2 * S * K_dec) / (1 + |(m.1 : ℝ)|) ^ 4 := by
    intro m
    have hsplit : Fhat m = ∫ t₂ in (-S)..S,
        Complex.exp (-2 * Real.pi * Complex.I * ((m.2 : ℂ) * (t₂ : ℂ))) *
          ∫ t₁ : ℝ, (F (t₁, t₂) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℂ) * (t₁ : ℂ))) := by
      dsimp only [Fhat]
      rw [MeasureTheory.integral_integral_swap (hF_int m)]
      have h1 : ∀ t₂ : ℝ,
          (∫ t₁ : ℝ, (F (t₁, t₂) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (((m.1 : ℂ) * (t₁ : ℂ) + (m.2 : ℂ) * (t₂ : ℂ))))) =
          Complex.exp (-2 * Real.pi * Complex.I * ((m.2 : ℂ) * (t₂ : ℂ))) *
            ∫ t₁ : ℝ, (F (t₁, t₂) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℂ) * (t₁ : ℂ))) := by
        intro t₂
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t₁ => ?_))
        dsimp only
        have he : Complex.exp (-2 * Real.pi * Complex.I * ((m.2 : ℂ) * (t₂ : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℂ) * (t₁ : ℂ))) =
            Complex.exp (-2 * Real.pi * Complex.I * (((m.1 : ℂ) * (t₁ : ℂ) + (m.2 : ℂ) * (t₂ : ℂ)))) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [← he]; ring
      simp_rw [h1]
      rw [intervalIntegral.integral_of_le (by linarith : -S ≤ S), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      symm
      exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun t₂ ht₂ => by
        have hgt : S < |t₂| := by by_contra hle; push Not at hle; exact ht₂ (abs_le.mp hle)
        rw [MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun t₁ => by
          simp [hsupp (t₁, t₂) (Or.inr hgt)])), mul_zero])
    rw [hsplit]
    calc ‖∫ t₂ in (-S)..S, Complex.exp (-2 * Real.pi * Complex.I * ((m.2 : ℂ) * (t₂ : ℂ))) *
            ∫ t₁ : ℝ, (F (t₁, t₂) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℂ) * (t₁ : ℂ)))‖
        ≤ (K_dec / (1 + |(m.1 : ℝ)|) ^ 4) * |S - (-S)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (fun t₂ _ => by
            rw [norm_mul]
            have he : ‖Complex.exp (-2 * Real.pi * Complex.I * ((m.2 : ℂ) * (t₂ : ℂ)))‖ = 1 := by
              have harg : -2 * Real.pi * Complex.I * ((m.2 : ℂ) * (t₂ : ℂ)) =
                  ((-2 * Real.pi * (m.2 : ℝ) * t₂ : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            rw [he, one_mul]; exact h1d_decay1 t₂ m.1)
      _ = (2 * S * K_dec) / (1 + |(m.1 : ℝ)|) ^ 4 := by
          have habs : |S - (-S)| = 2 * S := by
            rw [show S - (-S) = 2 * S by ring, abs_of_pos (by positivity)]
          rw [habs]; ring
  -- Geometric mean gives `‖Fhat m‖ ≤ 2 * S * K_dec / ((1 + |m.1|)^2 * (1 + |m.2|)^2)`, hence Summable!
  have hFhat_norm_sum : Summable (fun m : ℤ × ℤ => ‖Fhat m‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (summable_prod_inv_sq.mul_left (2 * S * K_dec))
    have h1 := hFhat_bd1 m
    have h2 := hFhat_bd2 m
    have hden_pos : 0 < (1 + |(m.1 : ℝ)|) ^ 2 * (1 + |(m.2 : ℝ)|) ^ 2 := by positivity
    have hmul_le : (‖Fhat m‖ * ((1 + |(m.1 : ℝ)|) ^ 2 * (1 + |(m.2 : ℝ)|) ^ 2)) ^ 2 ≤
        (2 * S * K_dec) ^ 2 := by
      have heq : (‖Fhat m‖ * ((1 + |(m.1 : ℝ)|) ^ 2 * (1 + |(m.2 : ℝ)|) ^ 2)) ^ 2 =
          (‖Fhat m‖ * (1 + |(m.1 : ℝ)|) ^ 4) * (‖Fhat m‖ * (1 + |(m.2 : ℝ)|) ^ 4) := by ring
      rw [heq, sq (2 * S * K_dec)]
      have h1' : ‖Fhat m‖ * (1 + |(m.1 : ℝ)|) ^ 4 ≤ 2 * S * K_dec :=
        (le_div_iff₀ (by positivity)).mp h1
      have h2' : ‖Fhat m‖ * (1 + |(m.2 : ℝ)|) ^ 4 ≤ 2 * S * K_dec :=
        (le_div_iff₀ (by positivity)).mp h2
      exact mul_le_mul h1' h2' (by positivity) (by positivity)
    have hle : ‖Fhat m‖ * ((1 + |(m.1 : ℝ)|) ^ 2 * (1 + |(m.2 : ℝ)|) ^ 2) ≤ 2 * S * K_dec := by
      nlinarith [sq_nonneg (‖Fhat m‖ * ((1 + |(m.1 : ℝ)|) ^ 2 * (1 + |(m.2 : ℝ)|) ^ 2) - 2 * S * K_dec),
        show (0 : ℝ) ≤ ‖Fhat m‖ * ((1 + |(m.1 : ℝ)|) ^ 2 * (1 + |(m.2 : ℝ)|) ^ 2) by positivity,
        show (0 : ℝ) ≤ 2 * S * K_dec by positivity]
    have hdiv := (le_div_iff₀ hden_pos).mpr hle
    exact hdiv.trans_eq (by ring)
  refine ⟨hFhat_norm_sum, ?_⟩
  have hFhat_sum : Summable Fhat := hFhat_norm_sum.of_norm
  -- Finite support of `p ↦ (F (p.1, p.2) : ℂ)`
  let N : ℕ := Nat.ceil S
  have hN_ge : S ≤ (N : ℝ) := Nat.le_ceil S
  have hF_fin : Summable (fun p : ℤ × ℤ => (F ((p.1 : ℝ), (p.2 : ℝ)) : ℂ)) := by
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun p hp => ?_)
    have hor : S < |(p.1 : ℝ)| ∨ S < |(p.2 : ℝ)| := by
      by_contra hnot; push Not at hnot
      have h1 : -(N : ℤ) ≤ p.1 ∧ p.1 ≤ (N : ℤ) := by
        have ha := abs_le.mp hnot.1
        constructor
        · have : -(N : ℝ) ≤ (p.1 : ℝ) := by linarith
          exact_mod_cast this
        · have : (p.1 : ℝ) ≤ (N : ℝ) := by linarith
          exact_mod_cast this
      have h2 : -(N : ℤ) ≤ p.2 ∧ p.2 ≤ (N : ℤ) := by
        have ha := abs_le.mp hnot.2
        constructor
        · have : -(N : ℝ) ≤ (p.2 : ℝ) := by linarith
          exact_mod_cast this
        · have : (p.2 : ℝ) ≤ (N : ℝ) := by linarith
          exact_mod_cast this
      exact hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h1, Finset.mem_Icc.mpr h2⟩)
    simp [hsupp ((p.1 : ℝ), (p.2 : ℝ)) hor]
  -- Step 1: `∑' p, F p = ∑ n₁ ∈ [-N, N], ∑' n₂, F (n₁, n₂)`
  rw [hF_fin.tsum_prod]
  have houter_fin : (∑' n₁ : ℤ, ∑' n₂ : ℤ, (F ((n₁ : ℝ), (n₂ : ℝ)) : ℂ)) =
      ∑ n₁ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑' n₂ : ℤ, (F ((n₁ : ℝ), (n₂ : ℝ)) : ℂ) := by
    refine tsum_eq_sum (fun n₁ hn₁ => ?_)
    have hgt : S < |(n₁ : ℝ)| := by
      by_contra hle; push Not at hle
      have ha := abs_le.mp hle
      have h1 : -(N : ℤ) ≤ n₁ := by exact_mod_cast (by linarith : -(N : ℝ) ≤ (n₁ : ℝ))
      have h2 : n₁ ≤ (N : ℤ) := by exact_mod_cast (by linarith : (n₁ : ℝ) ≤ (N : ℝ))
      exact hn₁ (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    have h0 : ∀ n₂ : ℤ, (F ((n₁ : ℝ), (n₂ : ℝ)) : ℂ) = 0 := fun n₂ => by
      simp [hsupp ((n₁ : ℝ), (n₂ : ℝ)) (Or.inl hgt)]
    simp [h0]
  rw [houter_fin]
  -- Step 2: Apply 1D Poisson summation in `n₂` for each `n₁`
  have h1d_n2 : ∀ n₁ : ℤ,
      (∑' n₂ : ℤ, (F ((n₁ : ℝ), (n₂ : ℝ)) : ℂ)) =
      ∑' m₂ : ℤ, ∫ t₂ : ℝ, (F ((n₁ : ℝ), t₂) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((m₂ : ℂ) * (t₂ : ℂ))) := by
    intro n₁
    refine poisson_1d_at_zero (fun t₂ => (F ((n₁ : ℝ), t₂) : ℂ))
      (Complex.continuous_ofReal.comp (hslice_c4_2 (n₁ : ℝ)).continuous) S hS
      (fun t₂ ht₂ => by simp [hsupp ((n₁ : ℝ), t₂) (Or.inr ht₂)]) ?_
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m₂ => ?_)
      (summable_inv_one_add_abs_sq.mul_left K_dec)
    have h1 := h1d_decay2 (n₁ : ℝ) m₂
    have hsq : (1 + |(m₂ : ℝ)|) ^ 2 ≤ (1 + |(m₂ : ℝ)|) ^ 4 := by
      have hge1 : (1 : ℝ) ≤ 1 + |(m₂ : ℝ)| := by linarith [abs_nonneg (m₂ : ℝ)]
      have : (1 + |(m₂ : ℝ)|) ^ 4 = (1 + |(m₂ : ℝ)|) ^ 2 * (1 + |(m₂ : ℝ)|) ^ 2 := by ring
      nlinarith [sq_nonneg (1 + |(m₂ : ℝ)|), one_le_pow₀ hge1 (n := 2)]
    exact h1.trans (by
      have := div_le_div_of_nonneg_left hK_nn (by positivity) hsq
      exact this.trans_eq (by ring))
  have hsum_m2 : ∀ n₁ : ℤ,
      Summable (fun m₂ : ℤ => ∫ t₂ : ℝ, (F ((n₁ : ℝ), t₂) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((m₂ : ℂ) * (t₂ : ℂ)))) := by
    intro n₁
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m₂ => ?_)
      (summable_inv_one_add_abs_sq.mul_left K_dec)
    have h1 := h1d_decay2 (n₁ : ℝ) m₂
    have hsq : (1 + |(m₂ : ℝ)|) ^ 2 ≤ (1 + |(m₂ : ℝ)|) ^ 4 := by
      have hge1 : (1 : ℝ) ≤ 1 + |(m₂ : ℝ)| := by linarith [abs_nonneg (m₂ : ℝ)]
      have : (1 + |(m₂ : ℝ)|) ^ 4 = (1 + |(m₂ : ℝ)|) ^ 2 * (1 + |(m₂ : ℝ)|) ^ 2 := by ring
      nlinarith [sq_nonneg (1 + |(m₂ : ℝ)|), one_le_pow₀ hge1 (n := 2)]
    exact h1.trans (by
      have := div_le_div_of_nonneg_left hK_nn (by positivity) hsq
      exact this.trans_eq (by ring))
  simp_rw [h1d_n2]
  rw [← Summable.tsum_finsetSum (fun n₁ _ => hsum_m2 n₁)]
  -- Step 3: For each `m₂`, extend finite sum over `n₁` back to `∑' n₁ : ℤ` and apply 1D Poisson in `n₁`
  have hstep3 : ∀ m₂ : ℤ,
      (∑ n₁ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∫ t₂ : ℝ, (F ((n₁ : ℝ), t₂) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((m₂ : ℂ) * (t₂ : ℂ)))) =
      ∑' m₁ : ℤ, Fhat (m₁, m₂) := by
    intro m₂
    let g : ℝ → ℂ := fun t₁ =>
      ∫ t₂ : ℝ, (F (t₁, t₂) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((m₂ : ℂ) * (t₂ : ℂ)))
    have hg_supp : ∀ t₁ : ℝ, S < |t₁| → g t₁ = 0 := by
      intro t₁ ht₁; dsimp only [g]
      exact MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun t₂ => by
        simp [hsupp (t₁, t₂) (Or.inl ht₁)]))
    have hfin_eq : (∑ n₁ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g (n₁ : ℝ)) = ∑' n₁ : ℤ, g (n₁ : ℝ) := by
      symm
      refine tsum_eq_sum (fun n₁ hn₁ => hg_supp (n₁ : ℝ) ?_)
      by_contra hle; push Not at hle
      have ha := abs_le.mp hle
      have h1 : -(N : ℤ) ≤ n₁ := by exact_mod_cast (by linarith : -(N : ℝ) ≤ (n₁ : ℝ))
      have h2 : n₁ ≤ (N : ℤ) := by exact_mod_cast (by linarith : (n₁ : ℝ) ≤ (N : ℝ))
      exact hn₁ (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    change (∑ n₁ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g (n₁ : ℝ)) = _
    rw [hfin_eq]
    have hg_eq_int : ∀ t₁ : ℝ, g t₁ = ∫ t₂ in (-S)..S,
        (F (t₁, t₂) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((m₂ : ℂ) * (t₂ : ℂ))) := by
      intro t₁; dsimp only [g]
      rw [intervalIntegral.integral_of_le (by linarith : -S ≤ S), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      symm
      exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun t₂ ht₂ => by
        have hgt : S < |t₂| := by by_contra hle; push Not at hle; exact ht₂ (abs_le.mp hle)
        simp [hsupp (t₁, t₂) (Or.inr hgt)])
    have hg_cont : Continuous g := by
      have hfun : g = fun t₁ => ∫ t₂ in (-S)..S,
          (F (t₁, t₂) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((m₂ : ℂ) * (t₂ : ℂ))) :=
        funext hg_eq_int
      rw [hfun]
      have hjoint : Continuous (fun p : ℝ × ℝ =>
          (F p : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((m₂ : ℂ) * (p.2 : ℂ)))) :=
        (Complex.continuous_ofReal.comp hF_c4.continuous).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun t₁ t₂ => (F (t₁, t₂) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((m₂ : ℂ) * (t₂ : ℂ))))
        hjoint (-S) S
    have hfourier_eq : ∀ m₁ : ℤ,
        (∫ t₁ : ℝ, g t₁ * Complex.exp (-2 * Real.pi * Complex.I * ((m₁ : ℂ) * (t₁ : ℂ)))) =
        Fhat (m₁, m₂) := by
      intro m₁; dsimp only [g, Fhat]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t₁ => ?_))
      dsimp only
      rw [← MeasureTheory.integral_mul_const]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t₂ => ?_))
      dsimp only
      have he : Complex.exp (-2 * Real.pi * Complex.I * ((m₂ : ℂ) * (t₂ : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * ((m₁ : ℂ) * (t₁ : ℂ))) =
          Complex.exp (-2 * Real.pi * Complex.I * (((m₁ : ℂ) * (t₁ : ℂ) + (m₂ : ℂ) * (t₂ : ℂ)))) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [mul_assoc, he]
    have hsum_m1 : Summable (fun m₁ : ℤ =>
        ∫ t₁ : ℝ, g t₁ * Complex.exp (-2 * Real.pi * Complex.I * ((m₁ : ℂ) * (t₁ : ℂ)))) := by
      simp_rw [hfourier_eq]
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m₁ => ?_)
        (summable_inv_one_add_abs_sq.mul_left (2 * S * K_dec))
      have h1 := hFhat_bd1 (m₁, m₂)
      have hsq : (1 + |(m₁ : ℝ)|) ^ 2 ≤ (1 + |(m₁ : ℝ)|) ^ 4 := by
        have hge1 : (1 : ℝ) ≤ 1 + |(m₁ : ℝ)| := by linarith [abs_nonneg (m₁ : ℝ)]
        have : (1 + |(m₁ : ℝ)|) ^ 4 = (1 + |(m₁ : ℝ)|) ^ 2 * (1 + |(m₁ : ℝ)|) ^ 2 := by ring
        nlinarith [sq_nonneg (1 + |(m₁ : ℝ)|), one_le_pow₀ hge1 (n := 2)]
      exact h1.trans (by
        have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * S * K_dec) (by positivity) hsq
        exact this.trans_eq (by ring))
    rw [poisson_1d_at_zero g hg_cont S hS hg_supp hsum_m1]
    simp_rw [hfourier_eq]
  simp_rw [hstep3]
  -- Swap `∑' m₂, ∑' m₁, Fhat (m₁, m₂)` back to `∑' m : ℤ × ℤ, Fhat m`
  have hswap_sum : (∑' m : ℤ × ℤ, Fhat m) = ∑' m₂ : ℤ, ∑' m₁ : ℤ, Fhat (m₁, m₂) := by
    have hperm := Equiv.tsum_eq (Equiv.prodComm ℤ ℤ) Fhat
    rw [← hperm]
    have hsum_comm : Summable (fun p : ℤ × ℤ => Fhat (Equiv.prodComm ℤ ℤ p)) :=
      (Equiv.prodComm ℤ ℤ).summable_iff.mpr hFhat_sum
    exact hsum_comm.tsum_prod
  exact hswap_sum.symm

/-- **2D Poisson summation bound on a general shifted 2D integer lattice**:
for any shifted 2D integer sublattice `Λ = {(u₀ + a₁₁ n₁ + a₁₂ n₂, v₀ + a₂₁ n₁ + a₂₂ n₂) : n₁, n₂ ∈ ℤ}`
of determinant `D_lat = |a₁₁ a₂₂ - a₁₂ a₂₁| ≥ 1` and any compactly supported `C⁴` function
`Φ : ℝ × ℝ → ℝ`, the lattice sum differs from `(1 / D_lat) * ∬ Φ` by at most `(1 / D_lat)` times
the dual-lattice nonzero Fourier sum. -/
theorem poisson_2d_sheared_lattice_bound
    (u₀ v₀ : ℝ) (a₁₁ a₁₂ a₂₁ a₂₂ : ℤ) (D_lat : ℕ)
    (hD_lat : (D_lat : ℤ) = |a₁₁ * a₂₂ - a₁₂ * a₂₁|) (hD_pos : 1 ≤ D_lat)
    (Φ : ℝ × ℝ → ℝ) (hΦ_c4 : ContDiff ℝ 4 Φ)
    (hΦ_supp : ∃ R : ℝ, 0 < R ∧ ∀ p : ℝ × ℝ, R < |p.1| ∨ R < |p.2| → Φ p = 0) :
    |∑' p : ℤ × ℤ, Φ (u₀ + (a₁₁ : ℝ) * (p.1 : ℝ) + (a₁₂ : ℝ) * (p.2 : ℝ),
                       v₀ + (a₂₁ : ℝ) * (p.1 : ℝ) + (a₂₂ : ℝ) * (p.2 : ℝ)) -
      (1 / (D_lat : ℝ)) * ∫ x : ℝ, ∫ y : ℝ, Φ (x, y)| ≤
    (1 / (D_lat : ℝ)) *
      ∑' m : ℤ × ℤ, if m = (0, 0) then 0 else
        ‖∫ x : ℝ, ∫ y : ℝ, (Φ (x, y) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((((a₂₂ : ℝ) * (m.1 : ℝ) - (a₂₁ : ℝ) * (m.2 : ℝ)) * x +
              (-(a₁₂ : ℝ) * (m.1 : ℝ) + (a₁₁ : ℝ) * (m.2 : ℝ)) * y) / (D_lat : ℝ) : ℝ) : ℂ))‖ := by
  rcases hΦ_supp with ⟨R, hR, hsupp⟩
  set D : ℝ := (a₁₁ : ℝ) * (a₂₂ : ℝ) - (a₁₂ : ℝ) * (a₂₁ : ℝ)
  have hD_abs : |D| = (D_lat : ℝ) := by
    have hZ : (D_lat : ℤ) = |a₁₁ * a₂₂ - a₁₂ * a₂₁| := hD_lat
    have hR' : (D_lat : ℝ) = |((a₁₁ * a₂₂ - a₁₂ * a₂₁ : ℤ) : ℝ)| := by exact_mod_cast hZ
    rw [hR']; dsimp only [D]; push_cast; rfl
  have hD_posR : (0 : ℝ) < (D_lat : ℝ) := by exact_mod_cast hD_pos
  have hD_ne : D ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hD_abs; linarith
  -- Define pulled-back `F (t₁, t₂) = Φ (u₀ + a₁₁ t₁ + a₁₂ t₂, v₀ + a₂₁ t₁ + a₂₂ t₂)`
  let F : ℝ × ℝ → ℝ := fun p =>
    Φ (u₀ + (a₁₁ : ℝ) * p.1 + (a₁₂ : ℝ) * p.2, v₀ + (a₂₁ : ℝ) * p.1 + (a₂₂ : ℝ) * p.2)
  have hF_c4 : ContDiff ℝ 4 F := by
    refine hΦ_c4.comp ?_
    refine ((contDiff_const.add (contDiff_const.mul contDiff_fst)).add
      (contDiff_const.mul contDiff_snd)).prodMk
      ((contDiff_const.add (contDiff_const.mul contDiff_fst)).add
        (contDiff_const.mul contDiff_snd))
  let S : ℝ := (|(a₂₂ : ℝ)| + |(a₁₂ : ℝ)| + |(a₂₁ : ℝ)| + |(a₁₁ : ℝ)| + 1) * (R + |u₀| + |v₀| + 1) / (D_lat : ℝ) + 1
  have hS_pos : 0 < S := by positivity
  have hF_supp : ∀ p : ℝ × ℝ, S < |p.1| ∨ S < |p.2| → F p = 0 := by
    intro p hp
    by_contra hne
    have hnot : ¬ (R < |u₀ + (a₁₁ : ℝ) * p.1 + (a₁₂ : ℝ) * p.2| ∨
                   R < |v₀ + (a₂₁ : ℝ) * p.1 + (a₂₂ : ℝ) * p.2|) := fun hor => hne (hsupp _ hor)
    push Not at hnot
    set x := u₀ + (a₁₁ : ℝ) * p.1 + (a₁₂ : ℝ) * p.2
    set y := v₀ + (a₂₁ : ℝ) * p.1 + (a₂₂ : ℝ) * p.2
    have hinv1 : D * p.1 = (a₂₂ : ℝ) * (x - u₀) - (a₁₂ : ℝ) * (y - v₀) := by
      dsimp only [D, x, y]; ring
    have hinv2 : D * p.2 = -(a₂₁ : ℝ) * (x - u₀) + (a₁₁ : ℝ) * (y - v₀) := by
      dsimp only [D, x, y]; ring
    have hx1 : |x - u₀| ≤ R + |u₀| := (abs_sub x u₀).trans (by linarith [hnot.1])
    have hy1 : |y - v₀| ≤ R + |v₀| := (abs_sub y v₀).trans (by linarith [hnot.2])
    rcases hp with hp1 | hp2
    · have h1 : (D_lat : ℝ) * |p.1| = |(a₂₂ : ℝ) * (x - u₀) - (a₁₂ : ℝ) * (y - v₀)| := by
        rw [← hD_abs, ← abs_mul, hinv1]
      have h2 : |(a₂₂ : ℝ) * (x - u₀) - (a₁₂ : ℝ) * (y - v₀)| ≤
          |(a₂₂ : ℝ)| * |x - u₀| + |(a₁₂ : ℝ)| * |y - v₀| := by
        calc _ ≤ |(a₂₂ : ℝ) * (x - u₀)| + |(a₁₂ : ℝ) * (y - v₀)| := abs_sub _ _
          _ = _ := by rw [abs_mul, abs_mul]
      have h3 : |(a₂₂ : ℝ)| * |x - u₀| + |(a₁₂ : ℝ)| * |y - v₀| ≤
          (|(a₂₂ : ℝ)| + |(a₁₂ : ℝ)| + |(a₂₁ : ℝ)| + |(a₁₁ : ℝ)| + 1) * (R + |u₀| + |v₀| + 1) := by
        nlinarith [abs_nonneg (a₂₂ : ℝ), abs_nonneg (a₁₂ : ℝ), abs_nonneg (a₂₁ : ℝ),
          abs_nonneg (a₁₁ : ℝ), abs_nonneg u₀, abs_nonneg v₀, abs_nonneg (x - u₀), abs_nonneg (y - v₀)]
      have h4 : |p.1| ≤ (|(a₂₂ : ℝ)| + |(a₁₂ : ℝ)| + |(a₂₁ : ℝ)| + |(a₁₁ : ℝ)| + 1) * (R + |u₀| + |v₀| + 1) / (D_lat : ℝ) := by
        rw [le_div_iff₀ hD_posR]; linarith
      dsimp only [S] at hp1; linarith
    · have h1 : (D_lat : ℝ) * |p.2| = |-(a₂₁ : ℝ) * (x - u₀) + (a₁₁ : ℝ) * (y - v₀)| := by
        rw [← hD_abs, ← abs_mul, hinv2]
      have h2 : |-(a₂₁ : ℝ) * (x - u₀) + (a₁₁ : ℝ) * (y - v₀)| ≤
          |(a₂₁ : ℝ)| * |x - u₀| + |(a₁₁ : ℝ)| * |y - v₀| := by
        calc _ ≤ |-(a₂₁ : ℝ) * (x - u₀)| + |(a₁₁ : ℝ) * (y - v₀)| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_neg, abs_mul]
      have h3 : |(a₂₁ : ℝ)| * |x - u₀| + |(a₁₁ : ℝ)| * |y - v₀| ≤
          (|(a₂₂ : ℝ)| + |(a₁₂ : ℝ)| + |(a₂₁ : ℝ)| + |(a₁₁ : ℝ)| + 1) * (R + |u₀| + |v₀| + 1) := by
        nlinarith [abs_nonneg (a₂₂ : ℝ), abs_nonneg (a₁₂ : ℝ), abs_nonneg (a₂₁ : ℝ),
          abs_nonneg (a₁₁ : ℝ), abs_nonneg u₀, abs_nonneg v₀, abs_nonneg (x - u₀), abs_nonneg (y - v₀)]
      have h4 : |p.2| ≤ (|(a₂₂ : ℝ)| + |(a₁₂ : ℝ)| + |(a₂₁ : ℝ)| + |(a₁₁ : ℝ)| + 1) * (R + |u₀| + |v₀| + 1) / (D_lat : ℝ) := by
        rw [le_div_iff₀ hD_posR]; linarith
      dsimp only [S] at hp2; linarith
  -- Apply 2D Poisson summation to `F`
  obtain ⟨hFhat_norm_sum, hpois⟩ := poisson_2d_unit_lattice F hF_c4 S hS_pos hF_supp
  let Fhat : ℤ × ℤ → ℂ := fun m =>
    ∫ t₁ : ℝ, ∫ t₂ : ℝ, (F (t₁, t₂) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (((m.1 : ℂ) * (t₁ : ℂ) + (m.2 : ℂ) * (t₂ : ℂ))))
  have hFhat_sum : Summable Fhat := hFhat_norm_sum.of_norm
  -- Identify `Fhat (0, 0)` with `(1 / D_lat) * ∬ Φ`
  have hzero_mode : Fhat (0, 0) = (((1 / (D_lat : ℝ)) * ∫ x : ℝ, ∫ y : ℝ, Φ (x, y) : ℝ) : ℂ) := by
    dsimp only [Fhat]
    simp only [Int.cast_zero, zero_mul, add_zero, mul_zero, Complex.exp_zero, mul_one]
    have hch := integral_2d_affine_change (g := fun p : ℝ × ℝ => (Φ p : ℂ))
      (Complex.continuous_ofReal.comp hΦ_c4.continuous)
      ⟨R, hR, fun p hp => by simp [hsupp p hp]⟩ u₀ v₀ (a₁₁ : ℝ) (a₁₂ : ℝ) (a₂₁ : ℝ) (a₂₂ : ℝ) hD_ne
    change (∫ t₁ : ℝ, ∫ t₂ : ℝ, (Φ (u₀ + (a₁₁ : ℝ) * t₁ + (a₁₂ : ℝ) * t₂,
        v₀ + (a₂₁ : ℝ) * t₁ + (a₂₂ : ℝ) * t₂) : ℂ)) = _
    rw [hch, abs_inv, hD_abs, Complex.real_smul, one_div]
    have hof : (∫ x : ℝ, ∫ y : ℝ, (Φ (x, y) : ℂ)) = ((∫ x : ℝ, ∫ y : ℝ, Φ (x, y) : ℝ) : ℂ) := by
      have h1 : ∀ x : ℝ, (∫ y : ℝ, (Φ (x, y) : ℂ)) = ((∫ y : ℝ, Φ (x, y) : ℝ) : ℂ) := fun _ => integral_ofReal
      simp_rw [h1]
      exact integral_ofReal
    rw [hof]; push_cast; ring
  -- Identify `‖Fhat m‖` for every `m : ℤ × ℤ` via affine change of variables + conjugation if `D < 0`
  have hnorm_mode : ∀ m : ℤ × ℤ, ‖Fhat m‖ =
      (1 / (D_lat : ℝ)) *
        ‖∫ x : ℝ, ∫ y : ℝ, (Φ (x, y) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((((a₂₂ : ℝ) * (m.1 : ℝ) - (a₂₁ : ℝ) * (m.2 : ℝ)) * x +
              (-(a₁₂ : ℝ) * (m.1 : ℝ) + (a₁₁ : ℝ) * (m.2 : ℝ)) * y) / (D_lat : ℝ) : ℝ) : ℂ))‖ := by
    intro m
    let k₁ : ℝ := (a₂₂ : ℝ) * (m.1 : ℝ) - (a₂₁ : ℝ) * (m.2 : ℝ)
    let k₂ : ℝ := -(a₁₂ : ℝ) * (m.1 : ℝ) + (a₁₁ : ℝ) * (m.2 : ℝ)
    let φ₀ : ℝ := -(k₁ * u₀ + k₂ * v₀) / D
    have hphase_eq : ∀ t₁ t₂ : ℝ,
        (m.1 : ℝ) * t₁ + (m.2 : ℝ) * t₂ =
        φ₀ + (k₁ * (u₀ + (a₁₁ : ℝ) * t₁ + (a₁₂ : ℝ) * t₂) +
              k₂ * (v₀ + (a₂₁ : ℝ) * t₁ + (a₂₂ : ℝ) * t₂)) / D := by
      intro t₁ t₂
      dsimp only [φ₀]
      field_simp [hD_ne]
      dsimp only [k₁, k₂, D]; ring
    have hFhat_rw : Fhat m =
        Complex.exp (-2 * Real.pi * Complex.I * (φ₀ : ℂ)) *
          ∫ t₁ : ℝ, ∫ t₂ : ℝ, (F (t₁, t₂) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I *
              (((k₁ * (u₀ + (a₁₁ : ℝ) * t₁ + (a₁₂ : ℝ) * t₂) +
                 k₂ * (v₀ + (a₂₁ : ℝ) * t₁ + (a₂₂ : ℝ) * t₂)) / D : ℝ) : ℂ)) := by
      dsimp only [Fhat]
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t₁ => ?_))
      dsimp only
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t₂ => ?_))
      dsimp only
      have harg : ((m.1 : ℂ) * (t₁ : ℂ) + (m.2 : ℂ) * (t₂ : ℂ)) =
          (φ₀ : ℂ) + (((k₁ * (u₀ + (a₁₁ : ℝ) * t₁ + (a₁₂ : ℝ) * t₂) +
            k₂ * (v₀ + (a₂₁ : ℝ) * t₁ + (a₂₂ : ℝ) * t₂)) / D : ℝ) : ℂ) := by
        have hR' := hphase_eq t₁ t₂
        exact_mod_cast hR'
      rw [harg, mul_add, Complex.exp_add]; ring
    rw [hFhat_rw, norm_mul]
    have hφ_norm : ‖Complex.exp (-2 * Real.pi * Complex.I * (φ₀ : ℂ))‖ = 1 := by
      have harg : -2 * Real.pi * Complex.I * (φ₀ : ℂ) = ((-2 * Real.pi * φ₀ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hφ_norm, one_mul]
    let g_m : ℝ × ℝ → ℂ := fun p =>
      (Φ p : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (((k₁ * p.1 + k₂ * p.2) / D : ℝ) : ℂ))
    have hg_cont : Continuous g_m := by
      refine (Complex.continuous_ofReal.comp hΦ_c4.continuous).mul ?_
      refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
      exact (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).div_const D)
    have hch := integral_2d_affine_change hg_cont
      ⟨R, hR, fun p hp => by dsimp only [g_m]; simp [hsupp p hp]⟩
      u₀ v₀ (a₁₁ : ℝ) (a₁₂ : ℝ) (a₂₁ : ℝ) (a₂₂ : ℝ) hD_ne
    have hgm_eq : (∫ t₁ : ℝ, ∫ t₂ : ℝ, (F (t₁, t₂) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((k₁ * (u₀ + (a₁₁ : ℝ) * t₁ + (a₁₂ : ℝ) * t₂) +
             k₂ * (v₀ + (a₂₁ : ℝ) * t₁ + (a₂₂ : ℝ) * t₂)) / D : ℝ) : ℂ))) =
        ∫ t₁ : ℝ, ∫ t₂ : ℝ, g_m (u₀ + (a₁₁ : ℝ) * t₁ + (a₁₂ : ℝ) * t₂,
          v₀ + (a₂₁ : ℝ) * t₁ + (a₂₂ : ℝ) * t₂) := rfl
    rw [hgm_eq, hch, norm_smul, abs_inv, hD_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD_posR), one_div]
    refine congrArg (fun z : ℝ => (D_lat : ℝ)⁻¹ * z) ?_
    rcases lt_or_gt_of_ne hD_ne with hD_neg | hD_gt
    · -- `D < 0`: `D = -D_lat`, take complex conjugate!
      have hD_eq : D = -(D_lat : ℝ) := by rw [← hD_abs, abs_of_neg hD_neg]; ring
      have hconj : (∫ x : ℝ, ∫ y : ℝ, g_m (x, y)) =
          starRingEnd ℂ (∫ x : ℝ, ∫ y : ℝ, (Φ (x, y) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (((k₁ * x + k₂ * y) / (D_lat : ℝ) : ℝ) : ℂ))) := by
        rw [← integral_conj]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
        dsimp only
        rw [← integral_conj]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
        dsimp only [g_m]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        congr 2
        rw [hD_eq, div_neg]
        simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, map_ofNat]
        ring
      rw [hconj, RCLike.norm_conj]
    · -- `D > 0`: `D = D_lat`
      have hD_eq : D = (D_lat : ℝ) := by rw [← hD_abs, abs_of_pos hD_gt]
      simp only [g_m, k₁, k₂, hD_eq]
  -- Subtract `(0, 0)` mode and apply triangle inequality (`norm_tsum_le_tsum_norm`)
  have hdiff : (((∑' p : ℤ × ℤ, F ((p.1 : ℝ), (p.2 : ℝ))) -
      (1 / (D_lat : ℝ)) * ∫ x : ℝ, ∫ y : ℝ, Φ (x, y) : ℝ) : ℂ) =
      ∑' m : ℤ × ℤ, if m = (0, 0) then 0 else Fhat m := by
    push_cast
    rw [hpois, hFhat_sum.tsum_eq_add_tsum_ite (0, 0), hzero_mode]
    push_cast; ring
  have hnorm_lhs : |∑' p : ℤ × ℤ, F ((p.1 : ℝ), (p.2 : ℝ)) -
      (1 / (D_lat : ℝ)) * ∫ x : ℝ, ∫ y : ℝ, Φ (x, y)| =
      ‖∑' m : ℤ × ℤ, if m = (0, 0) then 0 else Fhat m‖ := by
    rw [← hdiff, Complex.norm_real, Real.norm_eq_abs]
  have hite_norm_sum : Summable (fun m : ℤ × ℤ => ‖if m = (0, 0) then (0 : ℂ) else Fhat m‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hFhat_norm_sum
    split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl
  have htri : ‖∑' m : ℤ × ℤ, if m = (0, 0) then 0 else Fhat m‖ ≤
      ∑' m : ℤ × ℤ, ‖if m = (0, 0) then (0 : ℂ) else Fhat m‖ :=
    norm_tsum_le_tsum_norm hite_norm_sum
  have hrhs_eq : (∑' m : ℤ × ℤ, ‖if m = (0, 0) then (0 : ℂ) else Fhat m‖) =
      (1 / (D_lat : ℝ)) *
        ∑' m : ℤ × ℤ, if m = (0, 0) then 0 else
          ‖∫ x : ℝ, ∫ y : ℝ, (Φ (x, y) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I *
              (((((a₂₂ : ℝ) * (m.1 : ℝ) - (a₂₁ : ℝ) * (m.2 : ℝ)) * x +
                (-(a₁₂ : ℝ) * (m.1 : ℝ) + (a₁₁ : ℝ) * (m.2 : ℝ)) * y) / (D_lat : ℝ) : ℝ) : ℂ))‖ := by
    have hpt : (fun m : ℤ × ℤ => ‖if m = (0, 0) then (0 : ℂ) else Fhat m‖) =
        fun m : ℤ × ℤ => (1 / (D_lat : ℝ)) *
          (if m = (0, 0) then 0 else
            ‖∫ x : ℝ, ∫ y : ℝ, (Φ (x, y) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I *
                (((((a₂₂ : ℝ) * (m.1 : ℝ) - (a₂₁ : ℝ) * (m.2 : ℝ)) * x +
                  (-(a₁₂ : ℝ) * (m.1 : ℝ) + (a₁₁ : ℝ) * (m.2 : ℝ)) * y) / (D_lat : ℝ) : ℝ) : ℂ))‖) := by
      ext m; split_ifs with hm
      · simp
      · exact hnorm_mode m
    rw [hpt, tsum_mul_left]
  change |∑' p : ℤ × ℤ, F ((p.1 : ℝ), (p.2 : ℝ)) - (1 / (D_lat : ℝ)) * ∫ x : ℝ, ∫ y : ℝ, Φ (x, y)| ≤ _
  rw [hnorm_lhs, ← hrhs_eq]
  exact htri

/-! ### Section 3: Anisotropic Dual-Frequency Lattice Count -/

private lemma card_divisors_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  let φ : ℕ → ℕ × ℕ := fun d => (Nat.gcd d a, d / Nat.gcd d a)
  have hmaps : ∀ d ∈ (a * b).divisors, φ d ∈ a.divisors ×ˢ b.divisors := by
    intro d hd
    rcases Nat.mem_divisors.mp hd with ⟨hdvd, _⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (Nat.mul_pos (by omega) (by omega))
    set g := Nat.gcd d a
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left a hd_pos
    have hga : g ∣ a := Nat.gcd_dvd_right d a
    have hgd : g ∣ d := Nat.gcd_dvd_left d a
    refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hga, by omega⟩, Nat.mem_divisors.mpr ⟨?_, by omega⟩⟩
    have hcop : Nat.Coprime (d / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hmul_dvd : d / g ∣ (a / g) * b := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 : g * (d / g) = d := Nat.mul_div_cancel' hgd
      have h2 : g * (a / g) = a := Nat.mul_div_cancel' hga
      have h3 : g * ((a / g) * b) = g * ((d / g) * k) := by
        calc g * ((a / g) * b) = (g * (a / g)) * b := by ring
          _ = a * b := by rw [h2]
          _ = d * k := hk
          _ = (g * (d / g)) * k := by rw [h1]
          _ = g * ((d / g) * k) := by ring
      exact Nat.mul_left_cancel hg_pos h3
    exact hcop.dvd_of_dvd_mul_left hmul_dvd
  have hinj : Set.InjOn φ (↑(a * b).divisors : Set ℕ) := by
    intro d₁ _ d₂ _ heq
    have h1 : Nat.gcd d₁ a = Nat.gcd d₂ a := congrArg Prod.fst heq
    have h2 : d₁ / Nat.gcd d₁ a = d₂ / Nat.gcd d₂ a := congrArg Prod.snd heq
    calc d₁ = Nat.gcd d₁ a * (d₁ / Nat.gcd d₁ a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ a)).symm
      _ = Nat.gcd d₂ a * (d₂ / Nat.gcd d₂ a) := by rw [h2, h1]
      _ = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ a)
  calc (a * b).divisors.card = ((a * b).divisors.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

/-- **Anisotropic dual-frequency lattice count bound**:
for any `ε > 0`, there exists `C_ε > 0` such that for all `1 ≤ D₁`, `1 ≤ H_u`, `1 ≤ R_w`, `1 ≤ c_mul`,
the number of quadruples `(z₁, z₂, h₁, h₂)` with `z₁, z₂ ∈ gDisk D₁`, `gCross z₁ z₂ ≠ 0`,
`z₁.re * z₂.re + z₁.im * z₂.im > 0`, `|h₁| ≤ H_u`, `|h₂| ≤ H_u`, `h₁ ≠ 0 ∨ h₂ ≠ 0`, and
`∃ w' ∈ gDisk R_w, w' ≠ 0 ∧ (w' * star z₂).im = -(c_mul : ℤ) * h₁^2 ∧ (w' * star z₁).im = -(c_mul : ℤ) * h₂^2`
is at most
`C_ε * (c_mul.divisors.card : ℝ) * (H_u : ℝ)^(2 + ε) * ((D₁ : ℝ) * (Real.log ((R_w : ℝ) + 2) + 1) + (R_w : ℝ))`. -/
theorem dual_freq_anisotropic_count_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ (D₁ H_u R_w c_mul : ℕ), 1 ≤ D₁ → 1 ≤ H_u → 1 ≤ R_w → 1 ≤ c_mul →
        letI := Classical.propDecidable
        ((((gDisk D₁ ×ˢ gDisk D₁).filter
            (fun zz => gCross zz.1 zz.2 ≠ 0 ∧ 0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im)) ×ˢ
          ((Finset.Icc (-(H_u : ℤ)) (H_u : ℤ) ×ˢ Finset.Icc (-(H_u : ℤ)) (H_u : ℤ)).filter
            (fun hh => hh.1 ≠ 0 ∨ hh.2 ≠ 0))).filter
          (fun q => ∃ w' ∈ gDisk R_w, w' ≠ 0 ∧
            (w' * star q.1.2).im = -(c_mul : ℤ) * q.2.1 ^ 2 ∧
            (w' * star q.1.1).im = -(c_mul : ℤ) * q.2.2 ^ 2)).card ≤
        C_ε * (c_mul.divisors.card : ℝ) * (H_u : ℝ) ^ (2 + ε) *
          ((D₁ : ℝ) * (Real.log ((R_w : ℝ) + 2) + 1) + (R_w : ℝ)) := by
  classical
  obtain ⟨Cd, hCd_pos, hdiv⟩ := divisor_card_le_rpow (ε := ε / 2) (by positivity)
  refine ⟨15000 * Cd, by positivity, fun D₁ H_u R_w c_mul hD₁ hHu hRw hc_mul => ?_⟩
  set QSet :=
    (((gDisk D₁ ×ˢ gDisk D₁).filter
        (fun zz => gCross zz.1 zz.2 ≠ 0 ∧ 0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im)) ×ˢ
      ((Finset.Icc (-(H_u : ℤ)) (H_u : ℤ) ×ˢ Finset.Icc (-(H_u : ℤ)) (H_u : ℤ)).filter
        (fun hh => hh.1 ≠ 0 ∨ hh.2 ≠ 0))).filter
      (fun q => ∃ w' ∈ gDisk R_w, w' ≠ 0 ∧
        (w' * star q.1.2).im = -(c_mul : ℤ) * q.2.1 ^ 2 ∧
        (w' * star q.1.1).im = -(c_mul : ℤ) * q.2.2 ^ 2)
  set HBox := (Finset.Icc (-(H_u : ℤ)) (H_u : ℤ) ×ˢ Finset.Icc (-(H_u : ℤ)) (H_u : ℤ)).filter
    (fun hh => hh.1 ≠ 0 ∨ hh.2 ≠ 0)
  -- Step 1: Inject `QSet` into fibered sigma set over `(hh, w', z₁, z₂)`
  have hcard_le_sum :
      (QSet.card : ℝ) ≤
      ∑ hh ∈ HBox, ∑ w' ∈ (gDisk R_w).filter (fun w' => w' ≠ 0 ∧
        (Int.gcd w'.re w'.im : ℤ) ∣ (-(c_mul : ℤ) * hh.1 ^ 2) ∧
        (Int.gcd w'.re w'.im : ℤ) ∣ (-(c_mul : ℤ) * hh.2 ^ 2)),
        (((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.2 ^ 2)).card : ℝ) *
        (((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.1 ^ 2)).card : ℝ) := by
    let TSet := HBox.sigma (fun hh =>
      ((gDisk R_w).filter (fun w' => w' ≠ 0 ∧
          (Int.gcd w'.re w'.im : ℤ) ∣ (-(c_mul : ℤ) * hh.1 ^ 2) ∧
          (Int.gcd w'.re w'.im : ℤ) ∣ (-(c_mul : ℤ) * hh.2 ^ 2))).sigma
        (fun w' =>
          ((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.2 ^ 2)) ×ˢ
          ((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.1 ^ 2))))
    have hT_card : (TSet.card : ℝ) =
        ∑ hh ∈ HBox, ∑ w' ∈ (gDisk R_w).filter (fun w' => w' ≠ 0 ∧
          (Int.gcd w'.re w'.im : ℤ) ∣ (-(c_mul : ℤ) * hh.1 ^ 2) ∧
          (Int.gcd w'.re w'.im : ℤ) ∣ (-(c_mul : ℤ) * hh.2 ^ 2)),
          (((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.2 ^ 2)).card : ℝ) *
          (((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.1 ^ 2)).card : ℝ) := by
      dsimp only [TSet]
      rw [Finset.card_sigma, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro hh _
      rw [Finset.card_sigma, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro w' _
      rw [Finset.card_product, Nat.cast_mul]
    rw [← hT_card]
    have hnat : QSet.card ≤ TSet.card := by
      have hex : ∀ q ∈ QSet, ∃ w' : GaussianInt, w' ∈ gDisk R_w ∧ w' ≠ 0 ∧
          (w' * star q.1.2).im = -(c_mul : ℤ) * q.2.1 ^ 2 ∧
          (w' * star q.1.1).im = -(c_mul : ℤ) * q.2.2 ^ 2 :=
        fun q hq => (Finset.mem_filter.mp hq).2
      let f : ((GaussianInt × GaussianInt) × (ℤ × ℤ)) →
          Σ hh : ℤ × ℤ, Σ _ : GaussianInt, GaussianInt × GaussianInt :=
        fun q =>
          if hq : q ∈ QSet then ⟨q.2, ⟨(hex q hq).choose, q.1⟩⟩
          else ⟨q.2, ⟨0, q.1⟩⟩
      have hmaps : ∀ q ∈ QSet, f q ∈ TSet := by
        intro q hq
        dsimp only [f]
        simp only [hq, ↓reduceDIte]
        have hw' := (hex q hq).choose_spec
        set w' := (hex q hq).choose
        rcases Finset.mem_filter.mp hq with ⟨hprod, _⟩
        rcases Finset.mem_product.mp hprod with ⟨hzz, hhh⟩
        rcases Finset.mem_filter.mp hzz with ⟨hz12, _⟩
        rcases Finset.mem_product.mp hz12 with ⟨hz1, hz2⟩
        have hw'_dvd1 : (Int.gcd w'.re w'.im : ℤ) ∣ (-(c_mul : ℤ) * q.2.1 ^ 2) := by
          rw [← hw'.2.2.1, gmul_im]
          have h1 : (Int.gcd w'.re w'.im : ℤ) ∣ w'.re :=
            Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
          have h2 : (Int.gcd w'.re w'.im : ℤ) ∣ w'.im :=
            Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
          exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
        have hw'_dvd2 : (Int.gcd w'.re w'.im : ℤ) ∣ (-(c_mul : ℤ) * q.2.2 ^ 2) := by
          rw [← hw'.2.2.2, gmul_im]
          have h1 : (Int.gcd w'.re w'.im : ℤ) ∣ w'.re :=
            Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
          have h2 : (Int.gcd w'.re w'.im : ℤ) ∣ w'.im :=
            Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
          exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
        exact Finset.mem_sigma.mpr ⟨hhh, Finset.mem_sigma.mpr ⟨
          Finset.mem_filter.mpr ⟨hw'.1, hw'.2.1, hw'_dvd1, hw'_dvd2⟩,
          Finset.mem_product.mpr ⟨
            Finset.mem_filter.mpr ⟨hz1, hw'.2.2.2⟩,
            Finset.mem_filter.mpr ⟨hz2, hw'.2.2.1⟩⟩⟩⟩
      have hinj : Set.InjOn f (↑QSet : Set _) := by
        intro q₁ hq₁ q₂ hq₂ heq
        dsimp only [f] at heq
        simp only [Finset.mem_coe.mp hq₁, Finset.mem_coe.mp hq₂, ↓reduceDIte] at heq
        have h2 : q₁.2 = q₂.2 := congrArg Sigma.fst heq
        have h1 : q₁.1 = q₂.1 := by
          have hsnd := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          exact eq_of_heq (Sigma.mk.inj_iff.mp hsnd).2
        exact Prod.ext h1 h2
      calc QSet.card = (QSet.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ TSet.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    exact_mod_cast hnat
  -- Step 2: Bound each `hh ∈ HBox` fiberwise over `g = Int.gcd w'.re w'.im ∣ c_mul * k_nz`
  have hper_hh : ∀ hh ∈ HBox,
      (∑ w' ∈ (gDisk R_w).filter (fun w' => w' ≠ 0 ∧
        (Int.gcd w'.re w'.im : ℤ) ∣ (-(c_mul : ℤ) * hh.1 ^ 2) ∧
        (Int.gcd w'.re w'.im : ℤ) ∣ (-(c_mul : ℤ) * hh.2 ^ 2)),
        (((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.2 ^ 2)).card : ℝ) *
        (((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.1 ^ 2)).card : ℝ)) ≤
      ((c_mul.divisors.card : ℝ) * Cd * (H_u : ℝ) ^ ε) *
        (1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ)) := by
    intro hh hhh
    rcases Finset.mem_filter.mp hhh with ⟨hhh_prod, hne0⟩
    rcases Finset.mem_product.mp hhh_prod with ⟨hh1_icc, hh2_icc⟩
    let k_nz : ℕ := if hh.1 ≠ 0 then hh.1.natAbs ^ 2 else hh.2.natAbs ^ 2
    have hknz_pos : 1 ≤ k_nz := by
      dsimp only [k_nz]
      split_ifs with h1
      · have : 1 ≤ hh.1.natAbs := Int.natAbs_pos.mpr h1; nlinarith
      · have h2 : hh.2 ≠ 0 := hne0.resolve_left h1
        have : 1 ≤ hh.2.natAbs := Int.natAbs_pos.mpr h2; nlinarith
    have hknz_le : k_nz ≤ H_u ^ 2 := by
      dsimp only [k_nz]
      split_ifs
      · have h1 : hh.1.natAbs ≤ H_u := by have := Finset.mem_Icc.mp hh1_icc; omega
        exact Nat.pow_le_pow_left h1 2
      · have h2 : hh.2.natAbs ≤ H_u := by have := Finset.mem_Icc.mp hh2_icc; omega
        exact Nat.pow_le_pow_left h2 2
    set W_hh := (gDisk R_w).filter (fun w' => w' ≠ 0 ∧
      (Int.gcd w'.re w'.im : ℤ) ∣ (-(c_mul : ℤ) * hh.1 ^ 2) ∧
      (Int.gcd w'.re w'.im : ℤ) ∣ (-(c_mul : ℤ) * hh.2 ^ 2))
    have hmaps_g : ∀ w' ∈ W_hh, Int.gcd w'.re w'.im ∈ (c_mul * k_nz).divisors := by
      intro w' hw'
      rcases (Finset.mem_filter.mp hw').2 with ⟨_, hd1, hd2⟩
      rw [Nat.mem_divisors]
      refine ⟨?_, Nat.mul_ne_zero (by omega) (by omega)⟩
      dsimp only [k_nz]
      split_ifs
      · have hd1' : (Int.gcd w'.re w'.im : ℤ) ∣ (c_mul : ℤ) * hh.1 ^ 2 := by
          have : -(c_mul : ℤ) * hh.1 ^ 2 = -((c_mul : ℤ) * hh.1 ^ 2) := by ring
          rw [this] at hd1; exact dvd_neg.mp hd1
        have hnat : Int.gcd w'.re w'.im ∣ ((c_mul : ℤ) * hh.1 ^ 2).natAbs :=
          Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd1')
        rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at hnat
      · have hd2' : (Int.gcd w'.re w'.im : ℤ) ∣ (c_mul : ℤ) * hh.2 ^ 2 := by
          have : -(c_mul : ℤ) * hh.2 ^ 2 = -((c_mul : ℤ) * hh.2 ^ 2) := by ring
          rw [this] at hd2; exact dvd_neg.mp hd2
        have hnat : Int.gcd w'.re w'.im ∣ ((c_mul : ℤ) * hh.2 ^ 2).natAbs :=
          Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd2')
        rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at hnat
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_g]
    have hper_g : ∀ g ∈ (c_mul * k_nz).divisors,
        (∑ w' ∈ W_hh.filter (fun w' => Int.gcd w'.re w'.im = g),
          (((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.2 ^ 2)).card : ℝ) *
          (((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.1 ^ 2)).card : ℝ)) ≤
        1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ) := by
      intro g hg
      have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
      have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
      set W_g := W_hh.filter (fun w' => Int.gcd w'.re w'.im = g)
      have hpt : ∀ w' ∈ W_g,
          (((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.2 ^ 2)).card : ℝ) *
          (((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.1 ^ 2)).card : ℝ) ≤
          72 * (D₁ : ℝ) / ((⟨w'.re / (g : ℤ), w'.im / (g : ℤ)⟩ : GaussianInt).norm : ℝ) + 2 := by
        intro w' hw'
        rcases Finset.mem_filter.mp hw' with ⟨hw'hh, hgcd_eq⟩
        have hw'_ne0 : w' ≠ 0 := (Finset.mem_filter.mp hw'hh).2.1
        have hb1 := (card_line_solutions_in_gDisk_le hw'_ne0 (-(c_mul : ℤ) * hh.2 ^ 2) hD₁).2
        have hb2 := (card_line_solutions_in_gDisk_le hw'_ne0 (-(c_mul : ℤ) * hh.1 ^ 2) hD₁).2
        rw [hgcd_eq] at hb1 hb2
        have hmul_le :
            (((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.2 ^ 2)).card : ℝ) *
            (((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.1 ^ 2)).card : ℝ) ≤
            (6 * (g : ℝ) * Real.sqrt (D₁ : ℝ) / Real.sqrt (w'.norm : ℝ) + 1) ^ 2 := by
          rw [sq (6 * (g : ℝ) * Real.sqrt (D₁ : ℝ) / Real.sqrt (w'.norm : ℝ) + 1)]
          exact mul_le_mul hb1 hb2 (Nat.cast_nonneg _)
            (add_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _)) (by norm_num))
        have hsq_le : (6 * (g : ℝ) * Real.sqrt (D₁ : ℝ) / Real.sqrt (w'.norm : ℝ) + 1) ^ 2 ≤
            72 * (D₁ : ℝ) * (g : ℝ) ^ 2 / (w'.norm : ℝ) + 2 := by
          have h1 : (6 * (g : ℝ) * Real.sqrt (D₁ : ℝ) / Real.sqrt (w'.norm : ℝ) + 1) ^ 2 ≤
              2 * (6 * (g : ℝ) * Real.sqrt (D₁ : ℝ) / Real.sqrt (w'.norm : ℝ)) ^ 2 + 2 := by
            nlinarith [sq_nonneg (6 * (g : ℝ) * Real.sqrt (D₁ : ℝ) / Real.sqrt (w'.norm : ℝ) - 1)]
          have hw_nn : (0 : ℝ) ≤ (w'.norm : ℝ) := by exact_mod_cast gnorm_nonneg w'
          have h2 : 2 * (6 * (g : ℝ) * Real.sqrt (D₁ : ℝ) / Real.sqrt (w'.norm : ℝ)) ^ 2 =
              72 * (D₁ : ℝ) * (g : ℝ) ^ 2 / (w'.norm : ℝ) := by
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg D₁), Real.sq_sqrt hw_nn]; ring
          linarith
        have hre_dvd : (g : ℤ) ∣ w'.re := by
          rw [← hgcd_eq]; exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
        have him_dvd : (g : ℤ) ∣ w'.im := by
          rw [← hgcd_eq]; exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
        have hwnorm_eq : (w'.norm : ℝ) =
            (g : ℝ) ^ 2 * ((⟨w'.re / (g : ℤ), w'.im / (g : ℤ)⟩ : GaussianInt).norm : ℝ) := by
          have hZ : w'.norm = (g : ℤ) ^ 2 * (⟨w'.re / (g : ℤ), w'.im / (g : ℤ)⟩ : GaussianInt).norm := by
            rw [gnorm_eq, gnorm_eq]; dsimp only
            have h1 := Int.mul_ediv_cancel' hre_dvd
            have h2 := Int.mul_ediv_cancel' him_dvd
            linear_combination (w'.re + (g : ℤ) * (w'.re / (g : ℤ))) * h1.symm +
                               (w'.im + (g : ℤ) * (w'.im / (g : ℤ))) * h2.symm
          exact_mod_cast hZ
        rw [hwnorm_eq] at hmul_le hsq_le
        have hsimp : 72 * (D₁ : ℝ) * (g : ℝ) ^ 2 /
              ((g : ℝ) ^ 2 * ((⟨w'.re / (g : ℤ), w'.im / (g : ℤ)⟩ : GaussianInt).norm : ℝ)) =
            72 * (D₁ : ℝ) / ((⟨w'.re / (g : ℤ), w'.im / (g : ℤ)⟩ : GaussianInt).norm : ℝ) := by
          have hg2_ne : (g : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hg_posR.ne'
          field_simp [hg2_ne]
        linarith
      let divg : GaussianInt → GaussianInt := fun w' => ⟨w'.re / (g : ℤ), w'.im / (g : ℤ)⟩
      have hmaps_divg : ∀ w' ∈ W_g, divg w' ∈ (gDisk R_w).filter (fun w => w ≠ 0) := by
        intro w' hw'
        rcases Finset.mem_filter.mp hw' with ⟨hw'hh, hgcd_eq⟩
        rcases Finset.mem_filter.mp hw'hh with ⟨hw'D, hw'_ne0, _, _⟩
        have hre_dvd : (g : ℤ) ∣ w'.re := by
          rw [← hgcd_eq]; exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
        have him_dvd : (g : ℤ) ∣ w'.im := by
          rw [← hgcd_eq]; exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
        have h1 := Int.mul_ediv_cancel' hre_dvd
        have h2 := Int.mul_ediv_cancel' him_dvd
        rw [Finset.mem_filter]
        refine ⟨?_, fun h0 => ?_⟩
        · unfold gDisk at hw'D ⊢
          rcases Finset.mem_image.mp hw'D with ⟨⟨a, b⟩, hab, hzw⟩
          rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
          rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
          rcases Finset.mem_Icc.mp hb with ⟨hb1, hb2⟩
          have hre : w'.re = a := by rw [← hzw]
          have him : w'.im = b := by rw [← hzw]
          refine Finset.mem_image.mpr ⟨(w'.re / (g : ℤ), w'.im / (g : ℤ)), ?_, rfl⟩
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
          have hdiv_bound : ∀ u : ℤ, -(Nat.sqrt R_w : ℤ) ≤ u → u ≤ (Nat.sqrt R_w : ℤ) →
              (g : ℤ) ∣ u → -(Nat.sqrt R_w : ℤ) ≤ u / (g : ℤ) ∧ u / (g : ℤ) ≤ (Nat.sqrt R_w : ℤ) := by
            intro u hu1 hu2 hd
            have hu_eq := Int.mul_ediv_cancel' hd
            constructor <;> nlinarith
          exact ⟨hdiv_bound w'.re (hre ▸ ha1) (hre ▸ ha2) hre_dvd,
                 hdiv_bound w'.im (him ▸ hb1) (him ▸ hb2) him_dvd⟩
        · have hr0 : w'.re / (g : ℤ) = 0 := congrArg Zsqrtd.re h0
          have hi0 : w'.im / (g : ℤ) = 0 := congrArg Zsqrtd.im h0
          rw [hr0, mul_zero] at h1
          rw [hi0, mul_zero] at h2
          exact hw'_ne0 (by ext; exact h1.symm; exact h2.symm)
      have hinj_divg : Set.InjOn divg (↑W_g : Set GaussianInt) := by
        intro w₁ hw₁ w₂ hw₂ heq
        have hgcd₁ : Int.gcd w₁.re w₁.im = g := (Finset.mem_filter.mp hw₁).2
        have hgcd₂ : Int.gcd w₂.re w₂.im = g := (Finset.mem_filter.mp hw₂).2
        have hre1 : (g : ℤ) ∣ w₁.re := by rw [← hgcd₁]; exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
        have him1 : (g : ℤ) ∣ w₁.im := by rw [← hgcd₁]; exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
        have hre2 : (g : ℤ) ∣ w₂.re := by rw [← hgcd₂]; exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
        have him2 : (g : ℤ) ∣ w₂.im := by rw [← hgcd₂]; exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
        have hr1 := Int.mul_ediv_cancel' hre1
        have hi1 := Int.mul_ediv_cancel' him1
        have hr2 := Int.mul_ediv_cancel' hre2
        have hi2 := Int.mul_ediv_cancel' him2
        have hre_q : w₁.re / (g : ℤ) = w₂.re / (g : ℤ) := congrArg Zsqrtd.re heq
        have him_q : w₁.im / (g : ℤ) = w₂.im / (g : ℤ) := congrArg Zsqrtd.im heq
        ext; · rw [← hr1, ← hr2, hre_q]
        · rw [← hi1, ← hi2, him_q]
      calc (∑ w' ∈ W_g,
              (((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.2 ^ 2)).card : ℝ) *
              (((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.1 ^ 2)).card : ℝ))
          ≤ ∑ w' ∈ W_g, (72 * (D₁ : ℝ) / ((divg w').norm : ℝ) + 2) := Finset.sum_le_sum hpt
        _ = ∑ w'' ∈ W_g.image divg, (72 * (D₁ : ℝ) / (w''.norm : ℝ) + 2) :=
            (Finset.sum_image (f := fun w'' : GaussianInt => 72 * (D₁ : ℝ) / (w''.norm : ℝ) + 2)
              (fun a ha b hb h => hinj_divg (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h)).symm
        _ ≤ ∑ w'' ∈ (gDisk R_w).filter (fun w => w ≠ 0), (72 * (D₁ : ℝ) / (w''.norm : ℝ) + 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps_divg)
              (fun w'' _ _ => by
                have : (0 : ℝ) ≤ (w''.norm : ℝ) := by exact_mod_cast gnorm_nonneg w''
                positivity)
        _ = 72 * (D₁ : ℝ) * (∑ w'' ∈ (gDisk R_w).filter (fun w => w ≠ 0), (1 : ℝ) / (w''.norm : ℝ)) +
            2 * (((gDisk R_w).filter (fun w => w ≠ 0)).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            congr 1
            · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w'' _; ring
            · ring
        _ ≤ 72 * (D₁ : ℝ) * (16 * (Real.log (R_w : ℝ) + 1)) + 2 * (9 * (R_w : ℝ)) := by
            have h1 := sum_inv_norm_gDisk_le R_w hRw
            have h2 : (((gDisk R_w).filter (fun w => w ≠ 0)).card : ℝ) ≤ 9 * (R_w : ℝ) := by
              exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_gDisk_le R_w hRw)
            have hmul1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 72 * (D₁ : ℝ) by positivity)
            have hmul2 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
            linarith
        _ = 1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ) := by ring
    have hdiv_prod : ((c_mul * k_nz).divisors.card : ℝ) ≤
        (c_mul.divisors.card : ℝ) * Cd * (H_u : ℝ) ^ ε := by
      have hmul_div : ((c_mul * k_nz).divisors.card : ℝ) ≤
          (c_mul.divisors.card : ℝ) * (k_nz.divisors.card : ℝ) := by
        exact_mod_cast card_divisors_mul_le hc_mul hknz_pos
      have hknz_div : (k_nz.divisors.card : ℝ) ≤ Cd * (H_u : ℝ) ^ ε := by
        have h1 := hdiv k_nz hknz_pos
        have h2 : (k_nz : ℝ) ^ (ε / 2) ≤ (H_u : ℝ) ^ ε := by
          have hkR : (k_nz : ℝ) ≤ (H_u : ℝ) ^ (2 : ℕ) := by exact_mod_cast hknz_le
          calc (k_nz : ℝ) ^ (ε / 2)
              ≤ ((H_u : ℝ) ^ (2 : ℕ)) ^ (ε / 2) := Real.rpow_le_rpow (Nat.cast_nonneg _) hkR (by positivity)
            _ = (H_u : ℝ) ^ ε := by
                rw [← Real.rpow_natCast (H_u : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg H_u)]; congr 1; ring
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hCd_pos.le)
      calc ((c_mul * k_nz).divisors.card : ℝ)
          ≤ (c_mul.divisors.card : ℝ) * (k_nz.divisors.card : ℝ) := hmul_div
        _ ≤ (c_mul.divisors.card : ℝ) * (Cd * (H_u : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left hknz_div (Nat.cast_nonneg _)
        _ = (c_mul.divisors.card : ℝ) * Cd * (H_u : ℝ) ^ ε := by ring
    calc (∑ g ∈ (c_mul * k_nz).divisors, ∑ w' ∈ W_hh.filter (fun w' => Int.gcd w'.re w'.im = g),
            (((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.2 ^ 2)).card : ℝ) *
            (((gDisk D₁).filter (fun z => (w' * star z).im = -(c_mul : ℤ) * hh.1 ^ 2)).card : ℝ))
        ≤ ∑ _g ∈ (c_mul * k_nz).divisors, (1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ)) :=
          Finset.sum_le_sum hper_g
      _ = ((c_mul * k_nz).divisors.card : ℝ) * (1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((c_mul.divisors.card : ℝ) * Cd * (H_u : ℝ) ^ ε) *
            (1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiv_prod (by
            have : 0 ≤ Real.log (R_w : ℝ) := Real.log_nonneg (by exact_mod_cast hRw)
            positivity)
  -- Step 3: Sum over `HBox` (`card ≤ 9 * H_u^2`)
  have hHBox_card : (HBox.card : ℝ) ≤ 9 * (H_u : ℝ) ^ 2 := by
    have h1 : HBox.card ≤ (2 * H_u + 1) * (2 * H_u + 1) := by
      calc HBox.card ≤ (Finset.Icc (-(H_u : ℤ)) (H_u : ℤ) ×ˢ Finset.Icc (-(H_u : ℤ)) (H_u : ℤ)).card :=
            Finset.card_filter_le _ _
        _ = (2 * H_u + 1) * (2 * H_u + 1) := by
            rw [Finset.card_product, Int.card_Icc]
            have hcard : ((H_u : ℤ) + 1 - -(H_u : ℤ)).toNat = 2 * H_u + 1 := by omega
            rw [hcard]
    have h2 : (2 * H_u + 1) * (2 * H_u + 1) ≤ 9 * H_u ^ 2 := by nlinarith
    exact_mod_cast h1.trans h2
  have hlog_le : Real.log (R_w : ℝ) ≤ Real.log ((R_w : ℝ) + 2) :=
    Real.log_le_log (by exact_mod_cast hRw) (by linarith)
  have hlog_nn : 0 ≤ Real.log ((R_w : ℝ) + 2) := by
    have hRw1 : (1 : ℝ) ≤ (R_w : ℝ) := by exact_mod_cast hRw
    exact Real.log_nonneg (by linarith)
  have hH_pow : (H_u : ℝ) ^ (2 : ℕ) * (H_u : ℝ) ^ ε = (H_u : ℝ) ^ (2 + ε) := by
    rw [← Real.rpow_natCast (H_u : ℝ) 2, ← Real.rpow_add (by exact_mod_cast hHu)]
    norm_cast
  have hinner_le :
      1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ) ≤
      1152 * ((D₁ : ℝ) * (Real.log ((R_w : ℝ) + 2) + 1) + (R_w : ℝ)) := by
    nlinarith [show (0 : ℝ) ≤ (D₁ : ℝ) by positivity, show (0 : ℝ) ≤ (R_w : ℝ) by positivity]
  have hfinal : (QSet.card : ℝ) ≤
      15000 * Cd * (c_mul.divisors.card : ℝ) * (H_u : ℝ) ^ (2 + ε) *
        ((D₁ : ℝ) * (Real.log ((R_w : ℝ) + 2) + 1) + (R_w : ℝ)) := by
    calc (QSet.card : ℝ)
        ≤ ∑ _hh ∈ HBox, (((c_mul.divisors.card : ℝ) * Cd * (H_u : ℝ) ^ ε) *
            (1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ))) :=
          hcard_le_sum.trans (Finset.sum_le_sum hper_hh)
      _ = (HBox.card : ℝ) * (((c_mul.divisors.card : ℝ) * Cd * (H_u : ℝ) ^ ε) *
            (1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 * (H_u : ℝ) ^ 2) * (((c_mul.divisors.card : ℝ) * Cd * (H_u : ℝ) ^ ε) *
            (1152 * ((D₁ : ℝ) * (Real.log ((R_w : ℝ) + 2) + 1) + (R_w : ℝ)))) := by
          have hnn_in : 0 ≤ 1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ) := by
            have : 0 ≤ Real.log (R_w : ℝ) := Real.log_nonneg (by exact_mod_cast hRw)
            positivity
          exact mul_le_mul hHBox_card (mul_le_mul_of_nonneg_left hinner_le (by positivity))
            (by positivity) (by positivity)
      _ = 10368 * Cd * (c_mul.divisors.card : ℝ) * ((H_u : ℝ) ^ (2 : ℕ) * (H_u : ℝ) ^ ε) *
            ((D₁ : ℝ) * (Real.log ((R_w : ℝ) + 2) + 1) + (R_w : ℝ)) := by ring
      _ ≤ 15000 * Cd * (c_mul.divisors.card : ℝ) * (H_u : ℝ) ^ (2 + ε) *
            ((D₁ : ℝ) * (Real.log ((R_w : ℝ) + 2) + 1) + (R_w : ℝ)) := by
          rw [hH_pow]
          have hnn_tot : 0 ≤ Cd * (c_mul.divisors.card : ℝ) * (H_u : ℝ) ^ (2 + ε) *
              ((D₁ : ℝ) * (Real.log ((R_w : ℝ) + 2) + 1) + (R_w : ℝ)) := by positivity
          linarith
  convert hfinal using 2
  congr 1; ext q; simp only [QSet, Finset.mem_filter, Finset.mem_product]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
