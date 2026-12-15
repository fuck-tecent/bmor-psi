import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsDiSpectral
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsDiGram

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`):
Closed-class `w`-IBP and exact 3-step 1D substitution for `scsDiPhi` (`ScsDiAtom`).

Proves:
1. `scs_di_w_fourier_decay`: arbitrary-order `k`-fold Fourier decay for
   `w ↦ scsDiBump (A₁ √(1 - w^2)) * scsDiBump (A₂ √(1 - w^2))` via the 4-term closed atom class
   `scsDiWAtom A₁ A₂ m p φ₁ φ₂` (ZERO Faà di Bruno!).
2. `scs_di_phi_decay`: exact 3-step 1D change of variables (`x = y s`, `y = r / √(1 + s^2)`,
   `s = w / √(1 - w^2)`) on the off-diagonal Kuznetsov integral `scsDiPhi T a b ε q m n`,
   cancelling `(1 - w^2)^(3/2)` identically and yielding
   `‖scsDiPhi T a b ε q m n‖ ≤ C_k * q⁻¹ * (M / (q * T))^2 * (M / (q * T^2))^k`!
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate ContDiff FourierTransform Topology
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson

/-! ### 1. Closed atom class `scsDiWAtom` and `k`-fold Fourier decay -/

/-- Closed class of smooth compactly supported atoms on `(-1, 1)` under differentiation in `w`. -/
def scsDiWAtom (A₁ A₂ : ℝ) (m p : ℕ) (φ₁ φ₂ : ℝ → ℝ) (w : ℝ) : ℝ :=
  if |w| < 1 then
    w ^ m * (1 - w ^ 2) ^ (-(p : ℝ) / 2) *
      φ₁ (A₁ * Real.sqrt (1 - w ^ 2)) * φ₂ (A₂ * Real.sqrt (1 - w ^ 2))
  else 0

theorem scsDiWAtom_eq_zero_of_sq_lt {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 4, φ₁ t = 0)
    (hφ₂ : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 4, φ₂ t = 0)
    (m p : ℕ) {w : ℝ} (hw : 1 - w ^ 2 < (1 / (2 * max A₁ A₂)) ^ 2) :
    scsDiWAtom A₁ A₂ m p φ₁ φ₂ w = 0 := by
  unfold scsDiWAtom
  by_cases hlt : |w| < 1
  · rw [if_pos hlt]
    have hmax_pos : 0 < max A₁ A₂ := lt_max_of_lt_left hA₁
    have h1w_pos : 0 < 1 - w ^ 2 := by
      have : w ^ 2 < 1 := by nlinarith [sq_abs w, abs_nonneg w]
      linarith
    have hsqrt_lt : Real.sqrt (1 - w ^ 2) < 1 / (2 * max A₁ A₂) := by
      have h1 : Real.sqrt (1 - w ^ 2) < Real.sqrt ((1 / (2 * max A₁ A₂)) ^ 2) :=
        Real.sqrt_lt_sqrt h1w_pos.le hw
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hprod_lt : max A₁ A₂ * Real.sqrt (1 - w ^ 2) < 1 / 2 := by
      have h1 := mul_lt_mul_of_pos_left hsqrt_lt hmax_pos
      have h2 : max A₁ A₂ * (1 / (2 * max A₁ A₂)) = 1 / 2 := by field_simp [hmax_pos.ne']
      linarith
    rcases le_total A₂ A₁ with hle | hle
    · rw [max_eq_left hle] at hprod_lt
      have hnot : A₁ * Real.sqrt (1 - w ^ 2) ∉ Set.Icc (1 / 2 : ℝ) 4 := fun h => by linarith [h.1]
      rw [hφ₁ _ hnot, mul_zero, zero_mul]
    · rw [max_eq_right hle] at hprod_lt
      have hnot : A₂ * Real.sqrt (1 - w ^ 2) ∉ Set.Icc (1 / 2 : ℝ) 4 := fun h => by linarith [h.1]
      rw [hφ₂ _ hnot, mul_zero]
  · rw [if_neg hlt]

private theorem scsDiWAtom_continuous {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    {φ₁ φ₂ : ℝ → ℝ} (hc₁ : Continuous φ₁) (hc₂ : Continuous φ₂)
    (hφ₁ : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 4, φ₁ t = 0)
    (hφ₂ : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 4, φ₂ t = 0)
    (m p : ℕ) : Continuous (scsDiWAtom A₁ A₂ m p φ₁ φ₂) := by
  set s₀ : ℝ := 1 / (2 * max A₁ A₂)
  have hs₀_pos : 0 < s₀ := by
    have : 0 < max A₁ A₂ := lt_max_of_lt_left hA₁; positivity
  rw [continuous_iff_continuousAt]
  intro w
  by_cases h1w : s₀ ^ 2 / 2 < 1 - w ^ 2
  · have hopen : IsOpen {x : ℝ | s₀ ^ 2 / 2 < 1 - x ^ 2} :=
      isOpen_lt continuous_const (continuous_const.sub (continuous_pow 2))
    have hev : scsDiWAtom A₁ A₂ m p φ₁ φ₂ =ᶠ[𝓝 w]
        fun x => x ^ m * (1 - x ^ 2) ^ (-(p : ℝ) / 2) *
          φ₁ (A₁ * Real.sqrt (1 - x ^ 2)) * φ₂ (A₂ * Real.sqrt (1 - x ^ 2)) := by
      filter_upwards [hopen.mem_nhds h1w] with x hx
      have hx_lt : |x| < 1 := by
        have hsq : x ^ 2 < 1 := by nlinarith [sq_pos_of_pos hs₀_pos, Set.mem_ofPred_eq.mp hx]
        nlinarith [sq_abs x, abs_nonneg x]
      simp [scsDiWAtom, hx_lt]
    refine ContinuousAt.congr ?_ hev.symm
    have h1w_ne : 1 - w ^ 2 ≠ 0 := by nlinarith [sq_pos_of_pos hs₀_pos]
    have hpow : ContinuousAt (fun x : ℝ => (1 - x ^ 2) ^ (-(p : ℝ) / 2)) w :=
      ContinuousAt.rpow_const (by fun_prop) (Or.inl h1w_ne)
    have hf1 : ContinuousAt (fun x : ℝ => φ₁ (A₁ * Real.sqrt (1 - x ^ 2))) w :=
      hc₁.continuousAt.comp (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp (by fun_prop)))
    have hf2 : ContinuousAt (fun x : ℝ => φ₂ (A₂ * Real.sqrt (1 - x ^ 2))) w :=
      hc₂.continuousAt.comp (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp (by fun_prop)))
    exact (((continuous_pow m).continuousAt.mul hpow).mul hf1).mul hf2
  · have hlt : 1 - w ^ 2 < s₀ ^ 2 := by nlinarith [sq_pos_of_pos hs₀_pos]
    have hopen : IsOpen {x : ℝ | 1 - x ^ 2 < s₀ ^ 2} :=
      isOpen_lt (continuous_const.sub (continuous_pow 2)) continuous_const
    have hev : scsDiWAtom A₁ A₂ m p φ₁ φ₂ =ᶠ[𝓝 w] 0 := by
      filter_upwards [hopen.mem_nhds hlt] with x hx
      exact scsDiWAtom_eq_zero_of_sq_lt hA₁ hA₂ hφ₁ hφ₂ m p hx
    exact continuousAt_const.congr hev.symm

set_option maxHeartbeats 800000 in
private theorem scsDiWAtom_hasDerivAt {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    {φ₁ φ₂ : ℝ → ℝ} (hd₁ : Differentiable ℝ φ₁) (hd₂ : Differentiable ℝ φ₂)
    (hφ₁ : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 4, φ₁ t = 0)
    (hφ₂ : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 4, φ₂ t = 0)
    (m p : ℕ) (w : ℝ) :
    HasDerivAt (scsDiWAtom A₁ A₂ m p φ₁ φ₂)
      ((if m = 0 then 0 else (m : ℝ) * scsDiWAtom A₁ A₂ (m - 1) p φ₁ φ₂ w) +
       (p : ℝ) * scsDiWAtom A₁ A₂ (m + 1) (p + 2) φ₁ φ₂ w -
       A₁ * scsDiWAtom A₁ A₂ (m + 1) (p + 1) (deriv φ₁) φ₂ w -
       A₂ * scsDiWAtom A₁ A₂ (m + 1) (p + 1) φ₁ (deriv φ₂) w) w := by
  set s₀ : ℝ := 1 / (2 * max A₁ A₂)
  have hs₀_pos : 0 < s₀ := by
    have : 0 < max A₁ A₂ := lt_max_of_lt_left hA₁; positivity
  have hdφ₁_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 4, deriv φ₁ t = 0 := fun t ht => by
    have hev : φ₁ =ᶠ[𝓝 t] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with y hy; exact hφ₁ y hy
    rw [hev.deriv_eq]; simp
  have hdφ₂_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 4, deriv φ₂ t = 0 := fun t ht => by
    have hev : φ₂ =ᶠ[𝓝 t] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with y hy; exact hφ₂ y hy
    rw [hev.deriv_eq]; simp
  by_cases h1w : s₀ ^ 2 / 2 < 1 - w ^ 2
  · have h1w_pos : 0 < 1 - w ^ 2 := by nlinarith [sq_pos_of_pos hs₀_pos]
    have hw_lt : |w| < 1 := by nlinarith [sq_abs w, abs_nonneg w]
    have hopen : IsOpen {x : ℝ | s₀ ^ 2 / 2 < 1 - x ^ 2} :=
      isOpen_lt continuous_const (continuous_const.sub (continuous_pow 2))
    have hev : scsDiWAtom A₁ A₂ m p φ₁ φ₂ =ᶠ[𝓝 w]
        fun x => x ^ m * (1 - x ^ 2) ^ (-(p : ℝ) / 2) *
          φ₁ (A₁ * Real.sqrt (1 - x ^ 2)) * φ₂ (A₂ * Real.sqrt (1 - x ^ 2)) := by
      filter_upwards [hopen.mem_nhds h1w] with x hx
      have hx_lt : |x| < 1 := by
        have hsq : x ^ 2 < 1 := by nlinarith [sq_pos_of_pos hs₀_pos, Set.mem_ofPred_eq.mp hx]
        nlinarith [sq_abs x, abs_nonneg x]
      simp [scsDiWAtom, hx_lt]
    -- Derivatives of the 4 factors at `w`:
    have hd_1w : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * w)) w :=
      ((hasDerivAt_pow 2 w).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hd_wm : HasDerivAt (fun x : ℝ => x ^ m) (if m = 0 then 0 else (m : ℝ) * w ^ (m - 1)) w := by
      rcases m with _ | m'
      · simp only [pow_zero, ↓reduceIte]; exact hasDerivAt_const w 1
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact hasDerivAt_pow (m' + 1) w
    have hd_rpow : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ (-(p : ℝ) / 2))
        ((p : ℝ) * w * (1 - w ^ 2) ^ (-((p + 2 : ℕ) : ℝ) / 2)) w := by
      have h0 := (Real.hasDerivAt_rpow_const (p := -(p : ℝ) / 2) (Or.inl h1w_pos.ne')).comp w hd_1w
      have hexp : -(p : ℝ) / 2 - 1 = -((p + 2 : ℕ) : ℝ) / 2 := by push_cast; ring
      rw [hexp] at h0
      refine h0.congr_deriv ?_; ring
    have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
        (-w * (1 - w ^ 2) ^ (-(1 : ℝ) / 2)) w := by
      have h0 := (Real.hasDerivAt_sqrt h1w_pos.ne').comp w hd_1w
      refine h0.congr_deriv ?_
      rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1w_pos.le, ← Real.sqrt_eq_rpow]
      have hsq_ne : Real.sqrt (1 - w ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1w_pos).ne'
      field_simp [hsq_ne]
    have hd_f1 : HasDerivAt (fun x : ℝ => φ₁ (A₁ * Real.sqrt (1 - x ^ 2)))
        (-A₁ * w * (1 - w ^ 2) ^ (-(1 : ℝ) / 2) * deriv φ₁ (A₁ * Real.sqrt (1 - w ^ 2))) w := by
      have harg : HasDerivAt (fun x : ℝ => A₁ * Real.sqrt (1 - x ^ 2))
          (A₁ * (-w * (1 - w ^ 2) ^ (-(1 : ℝ) / 2))) w :=
        hd_sqrt.const_mul A₁
      have h0 := (hd₁ (A₁ * Real.sqrt (1 - w ^ 2))).hasDerivAt.comp w harg
      refine h0.congr_deriv ?_; ring
    have hd_f2 : HasDerivAt (fun x : ℝ => φ₂ (A₂ * Real.sqrt (1 - x ^ 2)))
        (-A₂ * w * (1 - w ^ 2) ^ (-(1 : ℝ) / 2) * deriv φ₂ (A₂ * Real.sqrt (1 - w ^ 2))) w := by
      have harg : HasDerivAt (fun x : ℝ => A₂ * Real.sqrt (1 - x ^ 2))
          (A₂ * (-w * (1 - w ^ 2) ^ (-(1 : ℝ) / 2))) w :=
        hd_sqrt.const_mul A₂
      have h0 := (hd₂ (A₂ * Real.sqrt (1 - w ^ 2))).hasDerivAt.comp w harg
      refine h0.congr_deriv ?_; ring
    have hd_all := ((hd_wm.mul hd_rpow).mul hd_f1).mul hd_f2
    refine (hd_all.congr_of_eventuallyEq hev).congr_deriv ?_
    have hrpow_p1 : (1 - w ^ 2) ^ (-(p : ℝ) / 2) * (1 - w ^ 2) ^ (-(1 : ℝ) / 2) =
        (1 - w ^ 2) ^ (-((p + 1 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add h1w_pos]; congr 1; push_cast; ring
    have hwm1 : w ^ m * w = w ^ (m + 1) := by rw [pow_succ]
    simp only [scsDiWAtom, ite_eq_left hw_lt, Pi.mul_apply]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte, pow_zero, pow_one, zero_mul, zero_add]
      calc _ = ↑p * (w * (1 - w ^ 2) ^ (-((p + 2 : ℕ) : ℝ) / 2) * φ₁ (A₁ * Real.sqrt (1 - w ^ 2)) * φ₂ (A₂ * Real.sqrt (1 - w ^ 2))) -
            A₁ * (w * ((1 - w ^ 2) ^ (-(p : ℝ) / 2) * (1 - w ^ 2) ^ (-(1 : ℝ) / 2)) *
              deriv φ₁ (A₁ * Real.sqrt (1 - w ^ 2)) * φ₂ (A₂ * Real.sqrt (1 - w ^ 2))) -
            A₂ * (w * ((1 - w ^ 2) ^ (-(p : ℝ) / 2) * (1 - w ^ 2) ^ (-(1 : ℝ) / 2)) *
              φ₁ (A₁ * Real.sqrt (1 - w ^ 2)) * deriv φ₂ (A₂ * Real.sqrt (1 - w ^ 2))) := by ring
        _ = _ := by rw [hrpow_p1]
    · simp only [ite_eq_right hm0]
      calc ((↑m * w ^ (m - 1) * (1 - w ^ 2) ^ (-(p : ℝ) / 2) +
              w ^ m * (↑p * w * (1 - w ^ 2) ^ (-((p + 2 : ℕ) : ℝ) / 2))) *
              φ₁ (A₁ * Real.sqrt (1 - w ^ 2)) +
            w ^ m * (1 - w ^ 2) ^ (-(p : ℝ) / 2) *
              (-A₁ * w * (1 - w ^ 2) ^ (-(1 : ℝ) / 2) * deriv φ₁ (A₁ * Real.sqrt (1 - w ^ 2)))) *
              φ₂ (A₂ * Real.sqrt (1 - w ^ 2)) +
            w ^ m * (1 - w ^ 2) ^ (-(p : ℝ) / 2) * φ₁ (A₁ * Real.sqrt (1 - w ^ 2)) *
              (-A₂ * w * (1 - w ^ 2) ^ (-(1 : ℝ) / 2) * deriv φ₂ (A₂ * Real.sqrt (1 - w ^ 2)))
          = ↑m * (w ^ (m - 1) * (1 - w ^ 2) ^ (-(p : ℝ) / 2) * φ₁ (A₁ * Real.sqrt (1 - w ^ 2)) * φ₂ (A₂ * Real.sqrt (1 - w ^ 2))) +
            ↑p * ((w ^ m * w) * (1 - w ^ 2) ^ (-((p + 2 : ℕ) : ℝ) / 2) * φ₁ (A₁ * Real.sqrt (1 - w ^ 2)) * φ₂ (A₂ * Real.sqrt (1 - w ^ 2))) -
            A₁ * ((w ^ m * w) * ((1 - w ^ 2) ^ (-(p : ℝ) / 2) * (1 - w ^ 2) ^ (-(1 : ℝ) / 2)) *
              deriv φ₁ (A₁ * Real.sqrt (1 - w ^ 2)) * φ₂ (A₂ * Real.sqrt (1 - w ^ 2))) -
            A₂ * ((w ^ m * w) * ((1 - w ^ 2) ^ (-(p : ℝ) / 2) * (1 - w ^ 2) ^ (-(1 : ℝ) / 2)) *
              φ₁ (A₁ * Real.sqrt (1 - w ^ 2)) * deriv φ₂ (A₂ * Real.sqrt (1 - w ^ 2))) := by ring
        _ = _ := by rw [hrpow_p1, hwm1]
  · have hlt : 1 - w ^ 2 < s₀ ^ 2 := by nlinarith [sq_pos_of_pos hs₀_pos]
    have hopen : IsOpen {x : ℝ | 1 - x ^ 2 < s₀ ^ 2} :=
      isOpen_lt (continuous_const.sub (continuous_pow 2)) continuous_const
    have hev : scsDiWAtom A₁ A₂ m p φ₁ φ₂ =ᶠ[𝓝 w] 0 := by
      filter_upwards [hopen.mem_nhds hlt] with x hx
      exact scsDiWAtom_eq_zero_of_sq_lt hA₁ hA₂ hφ₁ hφ₂ m p hx
    have hz1 := scsDiWAtom_eq_zero_of_sq_lt hA₁ hA₂ hφ₁ hφ₂ (m - 1) p hlt
    have hz2 := scsDiWAtom_eq_zero_of_sq_lt hA₁ hA₂ hφ₁ hφ₂ (m + 1) (p + 2) hlt
    have hz3 := scsDiWAtom_eq_zero_of_sq_lt hA₁ hA₂ hdφ₁_supp hφ₂ (m + 1) (p + 1) hlt
    have hz4 := scsDiWAtom_eq_zero_of_sq_lt hA₁ hA₂ hφ₁ hdφ₂_supp (m + 1) (p + 1) hlt
    refine (hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [hz1, hz2, hz3, hz4]; split_ifs <;> ring

private theorem scsDiWAtom_contDiff_and_bound {A₁ A₂ B : ℝ}
    (hA₁ : 1 / 2 ≤ A₁) (hA₂ : 1 / 2 ≤ A₂) (hB : 0 ≤ B) :
    ∀ j : ℕ, ∀ (m p : ℕ) (φ₁ φ₂ : ℝ → ℝ),
      ContDiff ℝ j φ₁ → ContDiff ℝ j φ₂ →
      (∀ t ∉ Set.Icc (1 / 2 : ℝ) 4, φ₁ t = 0) →
      (∀ t ∉ Set.Icc (1 / 2 : ℝ) 4, φ₂ t = 0) →
      (∀ r ≤ j, ∀ t : ℝ, |iteratedDeriv r φ₁ t| ≤ B ∧ |iteratedDeriv r φ₂ t| ≤ B) →
      ContDiff ℝ j (scsDiWAtom A₁ A₂ m p φ₁ φ₂) ∧
      ∀ w : ℝ, |iteratedDeriv j (scsDiWAtom A₁ A₂ m p φ₁ φ₂) w| ≤
        ((m + p + 3 * j + 2 : ℝ) ^ j * B ^ 2) * (1 / (2 * max A₁ A₂)) ^ (-(p + 2 * j : ℤ)) := by
  have hA₁_pos : 0 < A₁ := by linarith
  have hA₂_pos : 0 < A₂ := by linarith
  set s₀ : ℝ := 1 / (2 * max A₁ A₂)
  have hmax_ge : (1 / 2 : ℝ) ≤ max A₁ A₂ := le_trans hA₁ (le_max_left A₁ A₂)
  have hs₀_pos : 0 < s₀ := by positivity
  have hs₀_le1 : s₀ ≤ 1 := by
    dsimp only [s₀]; rw [div_le_one (by positivity)]; linarith
  have hA₁_le : A₁ ≤ s₀⁻¹ := by
    dsimp only [s₀]; rw [one_div, inv_inv]
    linarith [le_max_left A₁ A₂]
  have hA₂_le : A₂ ≤ s₀⁻¹ := by
    dsimp only [s₀]; rw [one_div, inv_inv]
    linarith [le_max_right A₁ A₂]
  intro j
  induction j with
  | zero =>
    intro m p φ₁ φ₂ hcd₁ hcd₂ hφ₁ hφ₂ hbd
    refine ⟨contDiff_zero.mpr (scsDiWAtom_continuous hA₁_pos hA₂_pos hcd₁.continuous hcd₂.continuous hφ₁ hφ₂ m p), fun w => ?_⟩
    rw [iteratedDeriv_zero, pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero]
    by_cases h1w : 1 - w ^ 2 < s₀ ^ 2
    · rw [scsDiWAtom_eq_zero_of_sq_lt hA₁_pos hA₂_pos hφ₁ hφ₂ m p h1w, abs_zero]; positivity
    · push Not at h1w
      have hw_lt : |w| < 1 := by
        have : w ^ 2 < 1 := by nlinarith [sq_pos_of_pos hs₀_pos]
        nlinarith [sq_abs w, abs_nonneg w]
      unfold scsDiWAtom; rw [ite_eq_left hw_lt, abs_mul, abs_mul, abs_mul]
      have hwm : |w ^ m| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg w) hw_lt.le
      have h1w_pos : 0 < 1 - w ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hs₀_pos) h1w
      have hrp : |(1 - w ^ 2) ^ (-(p : ℝ) / 2)| ≤ s₀ ^ (-(p : ℤ)) := by
        rw [abs_of_nonneg (Real.rpow_nonneg h1w_pos.le _)]
        have h1 : (1 - w ^ 2) ^ (-(p : ℝ) / 2) ≤ (s₀ ^ 2) ^ (-(p : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hs₀_pos) h1w
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg p)) (by norm_num))
        refine h1.trans_eq ?_
        rw [← Real.rpow_natCast s₀ 2, ← Real.rpow_mul hs₀_pos.le, zpow_neg, zpow_natCast,
          ← Real.rpow_natCast s₀ p, ← Real.rpow_neg hs₀_pos.le]
        congr 1; push_cast; ring
      have hf1 : |φ₁ (A₁ * Real.sqrt (1 - w ^ 2))| ≤ B := by
        simpa [iteratedDeriv_zero] using (hbd 0 le_rfl (A₁ * Real.sqrt (1 - w ^ 2))).1
      have hf2 : |φ₂ (A₂ * Real.sqrt (1 - w ^ 2))| ≤ B := by
        simpa [iteratedDeriv_zero] using (hbd 0 le_rfl (A₂ * Real.sqrt (1 - w ^ 2))).2
      calc |w ^ m| * |(1 - w ^ 2) ^ (-(p : ℝ) / 2)| * |φ₁ _| * |φ₂ _|
          ≤ 1 * s₀ ^ (-(p : ℤ)) * B * B := by gcongr
        _ = B ^ 2 * s₀ ^ (-(p : ℤ)) := by ring
  | succ j ih =>
    intro m p φ₁ φ₂ hcd₁ hcd₂ hφ₁ hφ₂ hbd
    have hcd₁_d : ContDiff ℝ j (deriv φ₁) := (contDiff_succ_iff_deriv.mp hcd₁).2.2
    have hcd₂_d : ContDiff ℝ j (deriv φ₂) := (contDiff_succ_iff_deriv.mp hcd₂).2.2
    have hcd₁_j : ContDiff ℝ j φ₁ := hcd₁.of_le (by exact_mod_cast Nat.le_succ j)
    have hcd₂_j : ContDiff ℝ j φ₂ := hcd₂.of_le (by exact_mod_cast Nat.le_succ j)
    have hdφ₁_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 4, deriv φ₁ t = 0 := fun t ht => by
      have hev : φ₁ =ᶠ[𝓝 t] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with y hy; exact hφ₁ y hy
      rw [hev.deriv_eq]; simp
    have hdφ₂_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 4, deriv φ₂ t = 0 := fun t ht => by
      have hev : φ₂ =ᶠ[𝓝 t] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with y hy; exact hφ₂ y hy
      rw [hev.deriv_eq]; simp
    have hbd_j : ∀ r ≤ j, ∀ t : ℝ, |iteratedDeriv r φ₁ t| ≤ B ∧ |iteratedDeriv r φ₂ t| ≤ B :=
      fun r hr t => hbd r (hr.trans (Nat.le_succ j)) t
    have hbd_d1 : ∀ r ≤ j, ∀ t : ℝ, |iteratedDeriv r (deriv φ₁) t| ≤ B ∧ |iteratedDeriv r φ₂ t| ≤ B :=
      fun r hr t => ⟨by rw [← iteratedDeriv_succ']; exact (hbd (r + 1) (Nat.succ_le_succ hr) t).1,
        (hbd r (hr.trans (Nat.le_succ j)) t).2⟩
    have hbd_d2 : ∀ r ≤ j, ∀ t : ℝ, |iteratedDeriv r φ₁ t| ≤ B ∧ |iteratedDeriv r (deriv φ₂) t| ≤ B :=
      fun r hr t => ⟨(hbd r (hr.trans (Nat.le_succ j)) t).1,
        by rw [← iteratedDeriv_succ']; exact (hbd (r + 1) (Nat.succ_le_succ hr) t).2⟩
    have h1 := ih (m - 1) p φ₁ φ₂ hcd₁_j hcd₂_j hφ₁ hφ₂ hbd_j
    have h2 := ih (m + 1) (p + 2) φ₁ φ₂ hcd₁_j hcd₂_j hφ₁ hφ₂ hbd_j
    have h3 := ih (m + 1) (p + 1) (deriv φ₁) φ₂ hcd₁_d hcd₂_j hdφ₁_supp hφ₂ hbd_d1
    have h4 := ih (m + 1) (p + 1) φ₁ (deriv φ₂) hcd₁_j hcd₂_d hφ₁ hdφ₂_supp hbd_d2
    have hdiff_all : Differentiable ℝ (scsDiWAtom A₁ A₂ m p φ₁ φ₂) := fun w =>
      (scsDiWAtom_hasDerivAt hA₁_pos hA₂_pos (hcd₁.differentiable (by simp))
        (hcd₂.differentiable (by simp)) hφ₁ hφ₂ m p w).differentiableAt
    have hderiv_eq : deriv (scsDiWAtom A₁ A₂ m p φ₁ φ₂) =
        (fun w => (if m = 0 then 0 else (m : ℝ) * scsDiWAtom A₁ A₂ (m - 1) p φ₁ φ₂ w) +
          (p : ℝ) * scsDiWAtom A₁ A₂ (m + 1) (p + 2) φ₁ φ₂ w -
          A₁ * scsDiWAtom A₁ A₂ (m + 1) (p + 1) (deriv φ₁) φ₂ w -
          A₂ * scsDiWAtom A₁ A₂ (m + 1) (p + 1) φ₁ (deriv φ₂) w) :=
      funext fun w => (scsDiWAtom_hasDerivAt hA₁_pos hA₂_pos (hcd₁.differentiable (by simp))
        (hcd₂.differentiable (by simp)) hφ₁ hφ₂ m p w).deriv
    let T₁ : ℝ → ℝ := fun w => if m = 0 then 0 else (m : ℝ) * scsDiWAtom A₁ A₂ (m - 1) p φ₁ φ₂ w
    let T₂ : ℝ → ℝ := fun w => (p : ℝ) * scsDiWAtom A₁ A₂ (m + 1) (p + 2) φ₁ φ₂ w
    let T₃ : ℝ → ℝ := fun w => A₁ * scsDiWAtom A₁ A₂ (m + 1) (p + 1) (deriv φ₁) φ₂ w
    let T₄ : ℝ → ℝ := fun w => A₂ * scsDiWAtom A₁ A₂ (m + 1) (p + 1) φ₁ (deriv φ₂) w
    have hcT₁ : ContDiff ℝ j T₁ := by
      dsimp only [T₁]; split_ifs
      · exact contDiff_const
      · exact contDiff_const.mul h1.1
    have hcT₂ : ContDiff ℝ j T₂ := contDiff_const.mul h2.1
    have hcT₃ : ContDiff ℝ j T₃ := contDiff_const.mul h3.1
    have hcT₄ : ContDiff ℝ j T₄ := contDiff_const.mul h4.1
    let T₁₂ : ℝ → ℝ := fun w => T₁ w + T₂ w
    let T₁₂₃ : ℝ → ℝ := fun w => T₁₂ w - T₃ w
    have hcT₁₂ : ContDiff ℝ j T₁₂ := hcT₁.add hcT₂
    have hcT₁₂₃ : ContDiff ℝ j T₁₂₃ := hcT₁₂.sub hcT₃
    have hcd_deriv : ContDiff ℝ j (deriv (scsDiWAtom A₁ A₂ m p φ₁ φ₂)) := by
      rw [hderiv_eq]; exact hcT₁₂₃.sub hcT₄
    refine ⟨contDiff_succ_iff_deriv.mpr ⟨hdiff_all, by simp, hcd_deriv⟩, fun w => ?_⟩
    rw [iteratedDeriv_succ', hderiv_eq]
    change |iteratedDeriv j (T₁₂₃ - T₄) w| ≤ _
    rw [iteratedDeriv_sub hcT₁₂₃.contDiffAt hcT₄.contDiffAt]
    change |iteratedDeriv j (T₁₂ - T₃) w - iteratedDeriv j T₄ w| ≤ _
    rw [iteratedDeriv_sub hcT₁₂.contDiffAt hcT₃.contDiffAt]
    change |iteratedDeriv j (T₁ + T₂) w - iteratedDeriv j T₃ w - iteratedDeriv j T₄ w| ≤ _
    rw [iteratedDeriv_add hcT₁.contDiffAt hcT₂.contDiffAt]
    have htri : |iteratedDeriv j T₁ w + iteratedDeriv j T₂ w - iteratedDeriv j T₃ w - iteratedDeriv j T₄ w| ≤
        |iteratedDeriv j T₁ w| + |iteratedDeriv j T₂ w| + |iteratedDeriv j T₃ w| + |iteratedDeriv j T₄ w| := by
      calc _ ≤ |iteratedDeriv j T₁ w + iteratedDeriv j T₂ w - iteratedDeriv j T₃ w| + |iteratedDeriv j T₄ w| := abs_sub _ _
        _ ≤ (|iteratedDeriv j T₁ w + iteratedDeriv j T₂ w| + |iteratedDeriv j T₃ w|) + |iteratedDeriv j T₄ w| := by gcongr; exact abs_sub _ _
        _ ≤ |iteratedDeriv j T₁ w| + |iteratedDeriv j T₂ w| + |iteratedDeriv j T₃ w| + |iteratedDeriv j T₄ w| := by gcongr; exact abs_add_le _ _
    set Mbase : ℝ := (m : ℝ) + (p : ℝ) + 3 * ((j + 1 : ℕ) : ℝ) + 2
    have hMbase_pos : 0 < Mbase := by positivity
    have hs_pow_mono : ∀ {a b : ℤ}, a ≤ b → s₀ ^ (-a) ≤ s₀ ^ (-b) := fun {a b} hab => by
      rw [zpow_neg, zpow_neg]
      exact inv_anti₀ (zpow_pos hs₀_pos _) (zpow_le_zpow_right_of_le_one₀ hs₀_pos hs₀_le1 hab)
    have hbT₁ : |iteratedDeriv j T₁ w| ≤ (m : ℝ) * (Mbase ^ j * B ^ 2) * s₀ ^ (-((p + 2 * (j + 1) : ℕ) : ℤ)) := by
      dsimp only [T₁]; split_ifs with hm0
      · change |iteratedDeriv j (0 : ℝ → ℝ) w| ≤ _
        rw [iteratedDeriv_const_zero, abs_zero]; positivity
      · rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        have hstep1 := h1.2 w
        have hcoef : ((m - 1 : ℕ) : ℝ) + (p : ℝ) + 3 * (j : ℝ) + 2 ≤ Mbase := by
          dsimp only [Mbase]; have : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
          push_cast; linarith
        have hs1 : s₀ ^ (-((p + 2 * j : ℕ) : ℤ)) ≤ s₀ ^ (-((p + 2 * (j + 1) : ℕ) : ℤ)) :=
          hs_pow_mono (by omega)
        calc (m : ℝ) * |iteratedDeriv j (scsDiWAtom A₁ A₂ (m - 1) p φ₁ φ₂) w|
            ≤ (m : ℝ) * (((((m - 1 : ℕ) : ℝ) + (p : ℝ) + 3 * (j : ℝ) + 2) ^ j * B ^ 2) * s₀ ^ (-((p + 2 * j : ℕ) : ℤ))) :=
              mul_le_mul_of_nonneg_left hstep1 (Nat.cast_nonneg m)
          _ ≤ (m : ℝ) * ((Mbase ^ j * B ^ 2) * s₀ ^ (-((p + 2 * (j + 1) : ℕ) : ℤ))) := by gcongr
          _ = _ := by ring
    have hbT₂ : |iteratedDeriv j T₂ w| ≤ (p : ℝ) * (Mbase ^ j * B ^ 2) * s₀ ^ (-((p + 2 * (j + 1) : ℕ) : ℤ)) := by
      dsimp only [T₂]
      rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
      have hstep2 := h2.2 w
      have hcoef : ((m + 1 : ℕ) : ℝ) + ((p + 2 : ℕ) : ℝ) + 3 * (j : ℝ) + 2 = Mbase := by
        dsimp only [Mbase]; push_cast; ring
      have hexp : -(((p + 2 : ℕ) : ℤ) + 2 * (j : ℤ)) = -((p + 2 * (j + 1) : ℕ) : ℤ) := by omega
      rw [hcoef, hexp] at hstep2
      exact (mul_le_mul_of_nonneg_left hstep2 (Nat.cast_nonneg p)).trans_eq (by ring)
    have hbT₃ : |iteratedDeriv j T₃ w| ≤ (Mbase ^ j * B ^ 2) * s₀ ^ (-((p + 2 * (j + 1) : ℕ) : ℤ)) := by
      dsimp only [T₃]
      rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hA₁_pos]
      have hstep3 := h3.2 w
      have hcoef : ((m + 1 : ℕ) : ℝ) + ((p + 1 : ℕ) : ℝ) + 3 * (j : ℝ) + 2 ≤ Mbase := by
        dsimp only [Mbase]; push_cast; linarith
      have hexp : s₀⁻¹ * s₀ ^ (-((p + 1 + 2 * j : ℕ) : ℤ)) = s₀ ^ (-((p + 2 * (j + 1) : ℕ) : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hs₀_pos.ne']; congr 1; omega
      calc A₁ * |iteratedDeriv j (scsDiWAtom A₁ A₂ (m + 1) (p + 1) (deriv φ₁) φ₂) w|
          ≤ s₀⁻¹ * (((((m + 1 : ℕ) : ℝ) + ((p + 1 : ℕ) : ℝ) + 3 * (j : ℝ) + 2) ^ j * B ^ 2) *
              s₀ ^ (-((p + 1 + 2 * j : ℕ) : ℤ))) :=
            mul_le_mul hA₁_le hstep3 (abs_nonneg _) (by positivity)
        _ ≤ s₀⁻¹ * ((Mbase ^ j * B ^ 2) * s₀ ^ (-((p + 1 + 2 * j : ℕ) : ℤ))) := by gcongr
        _ = (Mbase ^ j * B ^ 2) * (s₀⁻¹ * s₀ ^ (-((p + 1 + 2 * j : ℕ) : ℤ))) := by ring
        _ = _ := by rw [hexp]
    have hbT₄ : |iteratedDeriv j T₄ w| ≤ (Mbase ^ j * B ^ 2) * s₀ ^ (-((p + 2 * (j + 1) : ℕ) : ℤ)) := by
      dsimp only [T₄]
      rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hA₂_pos]
      have hstep4 := h4.2 w
      have hcoef : ((m + 1 : ℕ) : ℝ) + ((p + 1 : ℕ) : ℝ) + 3 * (j : ℝ) + 2 ≤ Mbase := by
        dsimp only [Mbase]; push_cast; linarith
      have hexp : s₀⁻¹ * s₀ ^ (-((p + 1 + 2 * j : ℕ) : ℤ)) = s₀ ^ (-((p + 2 * (j + 1) : ℕ) : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hs₀_pos.ne']; congr 1; omega
      calc A₂ * |iteratedDeriv j (scsDiWAtom A₁ A₂ (m + 1) (p + 1) φ₁ (deriv φ₂)) w|
          ≤ s₀⁻¹ * (((((m + 1 : ℕ) : ℝ) + ((p + 1 : ℕ) : ℝ) + 3 * (j : ℝ) + 2) ^ j * B ^ 2) *
              s₀ ^ (-((p + 1 + 2 * j : ℕ) : ℤ))) :=
            mul_le_mul hA₂_le hstep4 (abs_nonneg _) (by positivity)
        _ ≤ s₀⁻¹ * ((Mbase ^ j * B ^ 2) * s₀ ^ (-((p + 1 + 2 * j : ℕ) : ℤ))) := by gcongr
        _ = (Mbase ^ j * B ^ 2) * (s₀⁻¹ * s₀ ^ (-((p + 1 + 2 * j : ℕ) : ℤ))) := by ring
        _ = _ := by rw [hexp]
    have hsum_le : (m : ℝ) + (p : ℝ) + 1 + 1 ≤ Mbase := by dsimp only [Mbase]; push_cast; linarith
    refine htri.trans ?_
    calc _ ≤ ((m : ℝ) + (p : ℝ) + 1 + 1) * (Mbase ^ j * B ^ 2) * s₀ ^ (-((p + 2 * (j + 1) : ℕ) : ℤ)) := by
          linarith only [hbT₁, hbT₂, hbT₃, hbT₄]
      _ ≤ Mbase * (Mbase ^ j * B ^ 2) * s₀ ^ (-((p + 2 * (j + 1) : ℕ) : ℤ)) := by gcongr
      _ = (Mbase ^ (j + 1) * B ^ 2) * s₀ ^ (-((p + 2 * (j + 1) : ℕ) : ℤ)) := by rw [pow_succ]; ring

private theorem iteratedDeriv_ofReal :
    ∀ (r : ℕ) {f : ℝ → ℝ}, ContDiff ℝ r f → ∀ x : ℝ,
      iteratedDeriv r (fun t : ℝ => (f t : ℂ)) x = ((iteratedDeriv r f x : ℝ) : ℂ)
  | 0, _, _, _ => by simp [iteratedDeriv_zero]
  | r + 1, f, hf, x => by
    have hderiv : deriv (fun t : ℝ => (f t : ℂ)) = fun t : ℝ => ((deriv f t : ℝ) : ℂ) := by
      funext t
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hf.differentiable (by simp) t).hasDerivAt).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv]
    exact iteratedDeriv_ofReal r (contDiff_succ_iff_deriv.mp hf).2.2 x

/-- Arbitrary-order `k`-fold Fourier decay for the `w`-atom `scsDiWAtom A₁ A₂ 0 0 scsDiBump scsDiBump`. -/
theorem scs_di_w_fourier_decay (k : ℕ) :
    ∃ C_w : ℝ, 0 < C_w ∧ ∀ {A₁ A₂ ξ : ℝ}, 1 / 2 ≤ A₁ → 1 / 2 ≤ A₂ → ξ ≠ 0 →
      ‖𝓕 (fun w : ℝ => (scsDiWAtom A₁ A₂ 0 0 scsDiBump scsDiBump w : ℂ)) ξ‖ ≤
        C_w * (max A₁ A₂) ^ (2 * k) / (2 * Real.pi * |ξ|) ^ k := by
  obtain ⟨B, hB_pos, hB⟩ := scsDiBump_deriv_bounds k
  refine ⟨2 * ((3 * (k : ℝ) + 2) ^ k * B ^ 2 * (4 : ℝ) ^ k), by positivity, fun {A₁ A₂ ξ} hA₁ hA₂ hξ => ?_⟩
  have hB_real : ∀ r ≤ k, ∀ t : ℝ, |iteratedDeriv r (fun x => (scsDiBump x : ℝ)) t| ≤ B ∧
      |iteratedDeriv r (fun x => (scsDiBump x : ℝ)) t| ≤ B := fun r hr t => by
    have h1 := hB r hr t
    have hid : iteratedDeriv r (fun x : ℝ => (scsDiBump x : ℂ)) t =
        ((iteratedDeriv r (fun x : ℝ => (scsDiBump x : ℝ)) t : ℝ) : ℂ) :=
      iteratedDeriv_ofReal r scsDiBump.contDiff t
    rw [hid, Complex.norm_real, Real.norm_eq_abs] at h1
    exact ⟨h1, h1⟩
  have hcd_b : ContDiff ℝ k (fun x : ℝ => (scsDiBump x : ℝ)) := scsDiBump.contDiff
  obtain ⟨hcd_atom, hbd_atom⟩ := scsDiWAtom_contDiff_and_bound hA₁ hA₂ hB_pos.le k 0 0
    (fun x => scsDiBump x) (fun x => scsDiBump x) hcd_b hcd_b (fun _ hv => scsDiBump_eq_zero hv)
    (fun _ hv => scsDiBump_eq_zero hv) hB_real
  have hcd_C : ContDiff ℝ k (fun w : ℝ => (scsDiWAtom A₁ A₂ 0 0 scsDiBump scsDiBump w : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hcd_atom
  have hsupp_C : ∀ w ∉ Set.Icc (-1 : ℝ) 1, (scsDiWAtom A₁ A₂ 0 0 scsDiBump scsDiBump w : ℂ) = 0 := fun w hw => by
    have hge : ¬ |w| < 1 := by
      intro hlt; exact hw (abs_le.mp hlt.le)
    simp [scsDiWAtom, hge]
  have hmax_pos : 0 < max A₁ A₂ := lt_of_lt_of_le (by norm_num) (le_trans hA₁ (le_max_left A₁ A₂))
  have hs₀_pow : (1 / (2 * max A₁ A₂)) ^ (-(((0 : ℕ) : ℤ) + 2 * (k : ℤ))) = (4 : ℝ) ^ k * (max A₁ A₂) ^ (2 * k) := by
    rw [Nat.cast_zero, zero_add, show -(2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv, mul_pow, pow_mul]
    norm_num
  have hbd_k : ∀ w : ℝ, ‖iteratedDeriv k (fun x : ℝ => (scsDiWAtom A₁ A₂ 0 0 scsDiBump scsDiBump x : ℂ)) w‖ ≤
      ((3 * (k : ℝ) + 2) ^ k * B ^ 2 * (4 : ℝ) ^ k) * (max A₁ A₂) ^ (2 * k) := fun w => by
    have hid : iteratedDeriv k (fun x : ℝ => (scsDiWAtom A₁ A₂ 0 0 scsDiBump scsDiBump x : ℂ)) w =
        ((iteratedDeriv k (scsDiWAtom A₁ A₂ 0 0 scsDiBump scsDiBump) w : ℝ) : ℂ) :=
      iteratedDeriv_ofReal k hcd_atom w
    rw [hid, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hbd_atom w
    rw [Nat.cast_zero, zero_add, zero_add, hs₀_pow] at h1
    exact h1.trans_eq (by ring)
  have hbd_0 : ∀ w : ℝ, ‖(scsDiWAtom A₁ A₂ 0 0 scsDiBump scsDiBump w : ℂ)‖ ≤ 1 := fun w => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold scsDiWAtom; split_ifs
    · simp only [pow_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul]
      rw [abs_mul, abs_of_nonneg (scsDiBump_nonneg _), abs_of_nonneg (scsDiBump_nonneg _)]
      exact (mul_le_mul (scsDiBump_le_one _) (scsDiBump_le_one _) (scsDiBump_nonneg _) zero_le_one).trans_eq (mul_one 1)
    · rw [abs_zero]; exact zero_le_one
  have hdec := (Bfi47Spec.Watt.fourier_ck_decay (k := k) (a := (-1 : ℝ)) (b := 1)
    (M₀ := 1) (Mk := ((3 * (k : ℝ) + 2) ^ k * B ^ 2 * (4 : ℝ) ^ k) * (max A₁ A₂) ^ (2 * k))
    (by norm_num) zero_le_one (by positivity) hcd_C hsupp_C hbd_0 hbd_k ξ).2
  rw [le_div_iff₀ (pow_pos (mul_pos (by positivity) (abs_pos.mpr hξ)) k), mul_comm]
  exact hdec.trans_eq (by ring)

/-! ### 2. Exact 3-step 1D change of variables and decay for `scsDiPhi` -/

/-- Exact `(x, y)` off-diagonal Kuznetsov integral for a pair `(m, n)` with bump `scsDiProfile T`. -/
def scsDiPhi (T a b : ℝ) (ε : ℤ) (q m n : ℕ) : ℂ :=
  ∫ y in Set.Icc a b, (((y ^ 2)⁻¹ : ℝ) : ℂ) *
    ∫ x : ℝ,
      let D := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
      ((Real.sqrt y * Real.sqrt (y / D) : ℝ) : ℂ) *
      scsDiProfile T (2 * Real.pi * (m : ℝ) * y) *
      scsDiProfile T (2 * Real.pi * (n : ℝ) * (y / D)) *
      Complex.exp (2 * Real.pi * Complex.I * ((ε : ℤ) : ℂ) * (((m : ℝ) * x + (n : ℝ) * (x / D) : ℝ) : ℂ))

private theorem scs_di_s_to_w_integral {A₁ A₂ ξ : ℝ} (hA₁ : 1 / 2 ≤ A₁) (hA₂ : 1 / 2 ≤ A₂) :
    (∫ s : ℝ,
      ((1 / (1 + s ^ 2) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
      ((scsDiBump (A₁ / Real.sqrt (1 + s ^ 2)) * scsDiBump (A₂ / Real.sqrt (1 + s ^ 2)) : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((s / Real.sqrt (1 + s ^ 2) : ℝ) : ℂ))) =
    𝓕 (fun w : ℝ => (scsDiWAtom A₁ A₂ 0 0 scsDiBump scsDiBump w : ℂ)) ξ := by
  set s₀ : ℝ := 1 / (2 * max A₁ A₂)
  have hmax_ge : (1 / 2 : ℝ) ≤ max A₁ A₂ := le_trans hA₁ (le_max_left A₁ A₂)
  have hs₀_pos : 0 < s₀ := by positivity
  have hs₀_le1 : s₀ ≤ 1 := by dsimp only [s₀]; rw [div_le_one (by positivity)]; linarith
  set W : ℝ := Real.sqrt (1 - (s₀ / 2) ^ 2)
  have hW_sq : W ^ 2 = 1 - (s₀ / 2) ^ 2 := Real.sq_sqrt (by nlinarith [sq_pos_of_pos hs₀_pos])
  have hW_pos : 0 < W := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hs₀_pos])
  have hW_lt1 : W < 1 := by nlinarith [sq_pos_of_pos hs₀_pos]
  set S : ℝ := W / (s₀ / 2)
  have hS_pos : 0 < S := div_pos hW_pos (by positivity)
  let G : ℝ → ℂ := fun s =>
    ((1 / (1 + s ^ 2) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
    ((scsDiBump (A₁ / Real.sqrt (1 + s ^ 2)) * scsDiBump (A₂ / Real.sqrt (1 + s ^ 2)) : ℝ) : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((s / Real.sqrt (1 + s ^ 2) : ℝ) : ℂ))
  have hG_supp : ∀ s ∉ Set.Icc (-S) S, G s = 0 := fun s hs => by
    have hgt : S < |s| := by
      by_contra hle; push Not at hle; exact hs (abs_le.mp hle)
    have h1s_gt : (s₀ / 2)⁻¹ ^ 2 < 1 + s ^ 2 := by
      have hS2 : 1 + S ^ 2 = (s₀ / 2)⁻¹ ^ 2 := by
        dsimp only [S]; rw [div_pow, hW_sq]; field_simp [hs₀_pos.ne']; ring
      have hs2 : S ^ 2 < s ^ 2 := by rw [← sq_abs s]; exact pow_lt_pow_left₀ hgt hS_pos.le (by decide)
      linarith
    have hinv_lt : 1 / Real.sqrt (1 + s ^ 2) < s₀ := by
      have hsq : (s₀ / 2)⁻¹ < Real.sqrt (1 + s ^ 2) := by
        have h1 := Real.sqrt_lt_sqrt (by positivity) h1s_gt
        rwa [Real.sqrt_sq (by positivity)] at h1
      have h2 : 1 / Real.sqrt (1 + s ^ 2) < s₀ / 2 := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have h3 := mul_lt_mul_of_pos_left hsq (show 0 < s₀ / 2 by positivity)
        rwa [mul_inv_cancel₀ (by positivity)] at h3
      linarith
    have hprod_lt : max A₁ A₂ / Real.sqrt (1 + s ^ 2) < 1 / 2 := by
      have h1 := mul_lt_mul_of_pos_left hinv_lt (by linarith : 0 < max A₁ A₂)
      have h2 : max A₁ A₂ * s₀ = 1 / 2 := by dsimp only [s₀]; field_simp [(by linarith : max A₁ A₂ ≠ 0)]
      rw [mul_one_div] at h1; linarith
    dsimp only [G]
    rcases le_total A₂ A₁ with hle | hle
    · rw [max_eq_left hle] at hprod_lt
      have hbz : scsDiBump (A₁ / Real.sqrt (1 + s ^ 2)) = 0 := scsDiBump_eq_zero (fun h => by linarith [h.1])
      rw [hbz]; simp
    · rw [max_eq_right hle] at hprod_lt
      have hbz : scsDiBump (A₂ / Real.sqrt (1 + s ^ 2)) = 0 := scsDiBump_eq_zero (fun h => by linarith [h.1])
      rw [hbz]; simp
  have hG_cont : Continuous G := by
    dsimp only [G]
    have h1s_ne : ∀ s : ℝ, 1 + s ^ 2 ≠ 0 := fun s => by positivity
    have hsq_ne : ∀ s : ℝ, Real.sqrt (1 + s ^ 2) ≠ 0 := fun s => (Real.sqrt_pos.mpr (by positivity)).ne'
    have hc1 : Continuous (fun s : ℝ => (1 + s ^ 2) ^ ((3 : ℝ) / 2)) :=
      (continuous_const.add (continuous_pow 2)).rpow_const fun s => Or.inl (h1s_ne s)
    have hc2 : Continuous (fun s : ℝ => Real.sqrt (1 + s ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
    exact ((Complex.continuous_ofReal.comp (continuous_const.div hc1 (fun s => (Real.rpow_pos_of_pos (by positivity) _).ne'))).mul
      (Complex.continuous_ofReal.comp ((scsDiBump.continuous.comp (continuous_const.div hc2 hsq_ne)).mul
        (scsDiBump.continuous.comp (continuous_const.div hc2 hsq_ne))))).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div hc2 hsq_ne))))
  -- Reduce `∫ s : ℝ, G s` to `∫ s in (-S)..S, G s` and substitute `s = φ(w) = w / √(1 - w^2)` on `[-W, W]`!
  have hLHS_int : (∫ s : ℝ, G s) = ∫ s in (-S)..S, G s := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Set.Icc (-S) S
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, hG_supp s hs]
  let φ : ℝ → ℝ := fun w => w / Real.sqrt (1 - w ^ 2)
  let φ' : ℝ → ℝ := fun w => (1 - w ^ 2) ^ (-(3 : ℝ) / 2)
  have h1w_pos : ∀ w ∈ Set.uIcc (-W) W, 0 < 1 - w ^ 2 := fun w hw => by
    rw [Set.uIcc_of_le (by linarith)] at hw
    have : w ^ 2 ≤ W ^ 2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg w) (abs_le.mpr hw) 2
    nlinarith [sq_pos_of_pos hs₀_pos]
  have hφ_deriv : ∀ w ∈ Set.uIcc (-W) W, HasDerivAt φ (φ' w) w := fun w hw => by
    have hpos := h1w_pos w hw
    have hsq_pos : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr hpos
    have hd_1w : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * w)) w :=
      ((hasDerivAt_pow 2 w).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hd_sq : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2)) (-w / Real.sqrt (1 - w ^ 2)) w := by
      have h0 := (Real.hasDerivAt_sqrt hpos.ne').comp w hd_1w
      refine h0.congr_deriv ?_; field_simp [hsq_pos.ne']
    have h0 := (hasDerivAt_id' w).div hd_sq hsq_pos.ne'
    refine h0.congr_deriv ?_
    dsimp only [φ']
    have hcube : Real.sqrt (1 - w ^ 2) ^ 3 = (1 - w ^ 2) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos.le]; congr 1; norm_num
    rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hpos.le, ← hcube]
    have hsq2 : Real.sqrt (1 - w ^ 2) ^ 2 = 1 - w ^ 2 := Real.sq_sqrt hpos.le
    have hsq3 : Real.sqrt (1 - w ^ 2) ^ 3 = (1 - w ^ 2) * Real.sqrt (1 - w ^ 2) := by
      rw [pow_succ, hsq2]
    have hnum : 1 * Real.sqrt (1 - w ^ 2) - w * (-w / Real.sqrt (1 - w ^ 2)) = 1 / Real.sqrt (1 - w ^ 2) := by
      field_simp [hsq_pos.ne']; rw [hsq2]; ring
    rw [hnum, hsq2, hsq3, one_div, div_eq_mul_inv, mul_inv, mul_comm]
  have hφ'_cont : ContinuousOn φ' (Set.uIcc (-W) W) :=
    fun w hw => ContinuousAt.continuousWithinAt (ContinuousAt.rpow_const (by fun_prop) (Or.inl (h1w_pos w hw).ne'))
  have hφ_neg : φ (-W) = -S := by
    dsimp only [φ, S]; rw [neg_sq, hW_sq, show 1 - (1 - (s₀ / 2) ^ 2) = (s₀ / 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity), neg_div]
  have hφ_pos : φ W = S := by
    dsimp only [φ, S]; rw [hW_sq, show 1 - (1 - (s₀ / 2) ^ 2) = (s₀ / 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hφ_cont : ContinuousOn φ (Set.uIcc (-W) W) :=
    continuousOn_id.div (Real.continuous_sqrt.continuousOn.comp (by fun_prop) (Set.mapsTo_univ _ _))
      fun w hw => (Real.sqrt_pos.mpr (h1w_pos w hw)).ne'
  have hsub : (∫ s in (-S)..S, G s) = ∫ w in (-W)..W, (φ' w : ℂ) * G (φ w) := by
    have hreal : ∀ g : ℝ → ℝ, Continuous g →
        (∫ s in (-S)..S, g s) = ∫ w in (-W)..W, φ' w * g (φ w) := fun g hg => by
      have h1 := intervalIntegral.integral_comp_mul_deriv' (a := -W) (b := W) (f := φ) (f' := φ') (g := g)
        hφ_deriv hφ'_cont hg.continuousOn
      rw [hφ_neg, hφ_pos] at h1
      simpa [mul_comm] using h1.symm
    have hG_int : IntervalIntegrable G volume (-S) S := hG_cont.intervalIntegrable _ _
    have hGφ_cont : ContinuousOn (fun w : ℝ => (φ' w : ℂ) * G (φ w)) (Set.uIcc (-W) W) :=
      (Complex.continuous_ofReal.continuousOn.comp hφ'_cont (Set.mapsTo_univ _ _)).mul
        (hG_cont.continuousOn.comp hφ_cont (Set.mapsTo_univ _ _))
    have hGφ_int : IntervalIntegrable (fun w : ℝ => (φ' w : ℂ) * G (φ w)) volume (-W) W :=
      hGφ_cont.intervalIntegrable
    apply Complex.ext
    · change Complex.reCLM (∫ s in (-S)..S, G s) = Complex.reCLM (∫ w in (-W)..W, (φ' w : ℂ) * G (φ w))
      rw [← Complex.reCLM.intervalIntegral_comp_comm hG_int, ← Complex.reCLM.intervalIntegral_comp_comm hGφ_int]
      simpa [Complex.reCLM_apply] using hreal (fun s => (G s).re) (Complex.continuous_re.comp hG_cont)
    · change Complex.imCLM (∫ s in (-S)..S, G s) = Complex.imCLM (∫ w in (-W)..W, (φ' w : ℂ) * G (φ w))
      rw [← Complex.imCLM.intervalIntegral_comp_comm hG_int, ← Complex.imCLM.intervalIntegral_comp_comm hGφ_int]
      simpa [Complex.imCLM_apply] using hreal (fun s => (G s).im) (Complex.continuous_im.comp hG_cont)
  rw [hLHS_int, hsub, Real.fourier_eq']
  have hRHS_int : (∫ w : ℝ, Complex.exp (↑(-2 * Real.pi * inner ℝ w ξ) * Complex.I) •
        (scsDiWAtom A₁ A₂ 0 0 scsDiBump scsDiBump w : ℂ)) =
      ∫ w in (-W)..W, (scsDiWAtom A₁ A₂ 0 0 scsDiBump scsDiBump w : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    by_cases hw : w ∈ Set.Icc (-W) W
    · rw [Set.indicator_of_mem hw, mul_comm]
      congr 2; push_cast; ring
    · rw [Set.indicator_of_notMem hw]
      have h1w_lt : 1 - w ^ 2 < s₀ ^ 2 := by
        have hgt : W < |w| := by by_contra hle; push Not at hle; exact hw (abs_le.mp hle)
        have : W ^ 2 < w ^ 2 := by rw [← sq_abs w]; exact pow_lt_pow_left₀ hgt hW_pos.le (by decide)
        nlinarith [sq_pos_of_pos hs₀_pos]
      rw [scsDiWAtom_eq_zero_of_sq_lt (by linarith) (by linarith) (fun _ hv => scsDiBump_eq_zero hv)
        (fun _ hv => scsDiBump_eq_zero hv) 0 0 h1w_lt]
      simp
  rw [hRHS_int]
  refine intervalIntegral.integral_congr fun w hw => ?_
  have hpos := h1w_pos w hw
  have hsq_pos : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr hpos
  have hw_lt : |w| < 1 := by
    rw [Set.uIcc_of_le (by linarith)] at hw
    exact (abs_le.mpr hw).trans_lt hW_lt1
  have h1φ2 : 1 + φ w ^ 2 = (1 - w ^ 2)⁻¹ := by
    dsimp only [φ]; rw [div_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring
  have hsq_1φ2 : Real.sqrt (1 + φ w ^ 2) = (Real.sqrt (1 - w ^ 2))⁻¹ := by
    rw [h1φ2, Real.sqrt_inv]
  have hcancel : φ' w * (1 / (1 + φ w ^ 2) ^ ((3 : ℝ) / 2)) = 1 := by
    dsimp only [φ']
    rw [h1φ2, Real.inv_rpow hpos.le, one_div, inv_inv, show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring,
      Real.rpow_neg hpos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hpos _).ne']
  dsimp only [G]
  rw [hsq_1φ2, div_inv_eq_mul, div_inv_eq_mul, show φ w / (Real.sqrt (1 - w ^ 2))⁻¹ = w by
    dsimp only [φ]; rw [div_inv_eq_mul, div_mul_cancel₀ w hsq_pos.ne']]
  unfold scsDiWAtom
  rw [ite_eq_left hw_lt]
  simp only [pow_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul]
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, hcancel, Complex.ofReal_one, one_mul]

private def scsDiK (T : ℝ) (ε : ℤ) (q m n : ℕ) (x y : ℝ) : ℂ :=
  ((Real.sqrt y * Real.sqrt (y / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) : ℝ) : ℂ) *
  scsDiProfile T (2 * Real.pi * (m : ℝ) * y) *
  scsDiProfile T (2 * Real.pi * (n : ℝ) * (y / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)))) *
  Complex.exp (2 * Real.pi * Complex.I * ((ε : ℤ) : ℂ) * (((m : ℝ) * x + (n : ℝ) * (x / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) : ℝ) : ℂ))

private theorem scsDiK_continuousOn (T : ℝ) (ε : ℤ) {q : ℕ} (hq : 1 ≤ q) (m n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => scsDiK T ε q m n p.1 p.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  intro p hp
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hy_pos : 0 < p.2 := hp.2
  have hD_pos : 0 < (q : ℝ) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by positivity
  have hcD : ContinuousAt (fun r : ℝ × ℝ => (q : ℝ) ^ 2 * (r.1 ^ 2 + r.2 ^ 2)) p := by fun_prop
  have hcyD : ContinuousAt (fun r : ℝ × ℝ => r.2 / ((q : ℝ) ^ 2 * (r.1 ^ 2 + r.2 ^ 2))) p :=
    continuousAt_snd.div hcD hD_pos.ne'
  have hcxD : ContinuousAt (fun r : ℝ × ℝ => r.1 / ((q : ℝ) ^ 2 * (r.1 ^ 2 + r.2 ^ 2))) p :=
    continuousAt_fst.div hcD hD_pos.ne'
  refine ContinuousAt.continuousWithinAt ?_
  unfold scsDiK
  exact (((Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuous_sqrt.continuousAt.comp continuousAt_snd).mul
        (Real.continuous_sqrt.continuousAt.comp hcyD))).mul
    ((scsDiProfile_continuous T).continuousAt.comp (continuousAt_const.mul continuousAt_snd))).mul
    ((scsDiProfile_continuous T).continuousAt.comp (continuousAt_const.mul hcyD))).mul
    (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
      (Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.mul continuousAt_fst).add (continuousAt_const.mul hcxD)))))

private theorem scsDiK_ys_aestronglyMeasurable (T : ℝ) (ε : ℤ) {q : ℕ} (hq : 1 ≤ q) (m n : ℕ) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => ((p.1⁻¹ : ℝ) : ℂ) * scsDiK T ε q m n (p.1 * p.2) p.1)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ => ((p.1⁻¹ : ℝ) : ℂ) * scsDiK T ε q m n (p.1 * p.2) p.1)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    have h1 : ContinuousOn (fun r : ℝ × ℝ => ((r.1⁻¹ : ℝ) : ℂ)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      Complex.continuous_ofReal.continuousOn.comp
        (continuousOn_fst.inv₀ fun r hr => (Set.mem_Ioi.mp hr.1).ne') (Set.mapsTo_univ _ _)
    have h2 : ContinuousOn (fun r : ℝ × ℝ => scsDiK T ε q m n (r.1 * r.2) r.1) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      ContinuousOn.comp (f := fun r : ℝ × ℝ => (r.1 * r.2, r.1))
        (g := fun p : ℝ × ℝ => scsDiK T ε q m n p.1 p.2)
        (scsDiK_continuousOn T ε hq m n)
        ((continuous_fst.mul continuous_snd).prodMk continuous_fst).continuousOn
        (fun r hr => ⟨trivial, hr.1⟩)
    exact h1.mul h2
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  exact (hcont.aestronglyMeasurable hopen.measurableSet).mono_measure (by
    rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict])

private theorem scsDiK_sr_aestronglyMeasurable (T : ℝ) (ε : ℤ) {q : ℕ} (hq : 1 ≤ q) (m n : ℕ) :
    AEStronglyMeasurable (fun p : ℝ × ℝ =>
        ((p.2⁻¹ : ℝ) : ℂ) * scsDiK T ε q m n (p.2 * p.1 / Real.sqrt (1 + p.1 ^ 2)) (p.2 / Real.sqrt (1 + p.1 ^ 2)))
      (volume.prod (volume.restrict (Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ))))) := by
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hcont : ContinuousOn (fun p : ℝ × ℝ =>
      ((p.2⁻¹ : ℝ) : ℂ) * scsDiK T ε q m n (p.2 * p.1 / Real.sqrt (1 + p.1 ^ 2)) (p.2 / Real.sqrt (1 + p.1 ^ 2)))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
    have h1 : ContinuousOn (fun r : ℝ × ℝ => ((r.2⁻¹ : ℝ) : ℂ)) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
      Complex.continuous_ofReal.continuousOn.comp
        (continuousOn_snd.inv₀ fun r hr => (Set.mem_Ioi.mp hr.2).ne') (Set.mapsTo_univ _ _)
    have hc_sq : Continuous (fun r : ℝ × ℝ => Real.sqrt (1 + r.1 ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_fst.pow 2))
    have hf : Continuous (fun r : ℝ × ℝ =>
        (r.2 * r.1 / Real.sqrt (1 + r.1 ^ 2), r.2 / Real.sqrt (1 + r.1 ^ 2))) :=
      ((continuous_snd.mul continuous_fst).div hc_sq (fun r => (Real.sqrt_pos.mpr (by positivity)).ne')).prodMk
        (continuous_snd.div hc_sq (fun r => (Real.sqrt_pos.mpr (by positivity)).ne'))
    have h2 : ContinuousOn (fun r : ℝ × ℝ =>
        scsDiK T ε q m n (r.2 * r.1 / Real.sqrt (1 + r.1 ^ 2)) (r.2 / Real.sqrt (1 + r.1 ^ 2)))
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
      ContinuousOn.comp (f := fun r : ℝ × ℝ => (r.2 * r.1 / Real.sqrt (1 + r.1 ^ 2), r.2 / Real.sqrt (1 + r.1 ^ 2)))
        (g := fun p : ℝ × ℝ => scsDiK T ε q m n p.1 p.2)
        (scsDiK_continuousOn T ε hq m n) hf.continuousOn
        (fun r hr => ⟨trivial, div_pos hr.2 (Real.sqrt_pos.mpr (by positivity))⟩)
    exact h1.mul h2
  have hsub : (Set.univ : Set ℝ) ×ˢ Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ)) ⊆ Set.univ ×ˢ Set.Ioi (0 : ℝ) :=
    Set.prod_mono Subset.rfl fun r hr => lt_of_lt_of_le (by positivity) hr.1
  rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
  exact (hcont.mono hsub).aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Icc)

set_option maxHeartbeats 800000 in
/-- Exact 3-step 1D change of variables + `k`-fold `w`-IBP decay for `scsDiPhi`. -/
theorem scs_di_phi_decay (k : ℕ) :
    ∃ C_phi : ℝ, 0 < C_phi ∧
      ∀ {T : ℝ} {ε : ℤ} {M q m n : ℕ},
        1 ≤ T → |ε| = 1 → 1 ≤ M → 1 ≤ q → M ≤ m → m ≤ 2 * M → M ≤ n → n ≤ 2 * M →
        ‖scsDiPhi T (T / (8 * Real.pi * (M : ℝ))) (2 * T / (Real.pi * (M : ℝ))) ε q m n‖ ≤
          C_phi * (q : ℝ)⁻¹ * ((M : ℝ) / ((q : ℝ) * T)) ^ 2 * ((M : ℝ) / ((q : ℝ) * T ^ 2)) ^ k := by
  obtain ⟨C_w, hCw_pos, hCw⟩ := scs_di_w_fourier_decay k
  refine ⟨Real.log 16 * (16 * Real.pi) ^ 2 * C_w * (32 * Real.pi) ^ k, by positivity,
    fun {T ε M q m n} hT hε hM hq hm1 hm2 hn1 hn2 => ?_⟩
  have hT_pos : 0 < T := by linarith
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast hM
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le hM hm1)
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hM hn1)
  set a : ℝ := T / (8 * Real.pi * (M : ℝ))
  set b : ℝ := 2 * T / (Real.pi * (M : ℝ))
  have ha_pos : 0 < a := by positivity
  have hba : b = 16 * a := by dsimp only [a, b]; field_simp [Real.pi_pos.ne', hM_pos.ne']; ring
  let K : ℝ → ℝ → ℂ := scsDiK T ε q m n
  have hK_supp : ∀ x y : ℝ, K x y ≠ 0 →
      y ∈ Set.Icc a b ∧ (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2) > 0 ∧
      y / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)) ∈ Set.Icc a b ∧
      |x| ≤ 4 / (q : ℝ) ∧ Real.sqrt (x ^ 2 + y ^ 2) ∈ Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ)) := by
    intro x y hne
    have h1 : 2 * Real.pi * (m : ℝ) * y ∈ Set.Icc (T / 2) (4 * T) := by
      by_contra hnot
      exact hne (by dsimp only [K]; unfold scsDiK; rw [scsDiProfile_support hT_pos _ hnot]; simp)
    have hy_mem : y ∈ Set.Icc a b := by
      have hm1R : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm2R : (m : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hm2
      constructor
      · dsimp only [a]; rw [div_le_iff₀ (by positivity)]
        have h1' := h1.1; nlinarith [Real.pi_pos, hM_pos, hm2R]
      · dsimp only [b]; rw [le_div_iff₀ (by positivity)]
        have h2' := h1.2; nlinarith [Real.pi_pos, hM_pos, hm1R]
    have hy_pos : 0 < y := lt_of_lt_of_le ha_pos hy_mem.1
    set D := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
    have hD_pos : 0 < D := by positivity
    have h2 : 2 * Real.pi * (n : ℝ) * (y / D) ∈ Set.Icc (T / 2) (4 * T) := by
      by_contra hnot
      exact hne (by dsimp only [K]; unfold scsDiK; dsimp only [D] at hnot; rw [scsDiProfile_support hT_pos _ hnot]; simp)
    have hyD_mem : y / D ∈ Set.Icc a b := by
      have hn1R : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hn2R : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hn2
      constructor
      · dsimp only [a]; rw [div_le_iff₀ (by positivity)]
        have h1' := h2.1; nlinarith [Real.pi_pos, hM_pos, hn2R]
      · dsimp only [b]; rw [le_div_iff₀ (by positivity)]
        have h2' := h2.2; nlinarith [Real.pi_pos, hM_pos, hn1R]
    have hD_le : D ≤ 16 := by
      have : a * D ≤ y := (le_div_iff₀ hD_pos).mp hyD_mem.1
      nlinarith [hy_mem.2, hba, ha_pos]
    have hD_ge : 1 / 16 ≤ D := by
      have : y ≤ b * D := (div_le_iff₀ hD_pos).mp hyD_mem.2
      nlinarith [hy_mem.1, hba, ha_pos]
    have hx_le : |x| ≤ 4 / (q : ℝ) := by
      have hqx : ((q : ℝ) * |x|) ^ 2 ≤ 4 ^ 2 := by
        rw [mul_pow, sq_abs]; dsimp only [D] at hD_le; nlinarith [sq_nonneg y]
      have : (q : ℝ) * |x| ≤ 4 := by nlinarith [mul_nonneg hq_pos.le (abs_nonneg x)]
      exact (le_div_iff₀' hq_pos).mpr this
    have hr_mem : Real.sqrt (x ^ 2 + y ^ 2) ∈ Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ)) := by
      have hr2_eq : x ^ 2 + y ^ 2 = D / (q : ℝ) ^ 2 := by dsimp only [D]; field_simp [hq_pos.ne']
      rw [hr2_eq]
      constructor
      · rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (4 * (q : ℝ)))]
        refine Real.sqrt_le_sqrt ?_
        rw [div_pow, one_pow, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hq_pos]
      · rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 / (q : ℝ))]
        refine Real.sqrt_le_sqrt ?_
        rw [div_pow, show (4 : ℝ) ^ 2 = 16 by norm_num, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hq_pos]
    exact ⟨hy_mem, hD_pos, hyD_mem, hx_le, hr_mem⟩
  have hK_bd : ∀ x y : ℝ, 0 < y → ‖K x y‖ ≤ 16 / (q : ℝ) := fun x y hy => by
    dsimp only [K]; unfold scsDiK
    set D := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
    have hD_pos : 0 < D := by positivity
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hph : ‖Complex.exp (2 * Real.pi * Complex.I * ((ε : ℤ) : ℂ) * (((m : ℝ) * x + (n : ℝ) * (x / D) : ℝ) : ℂ))‖ = 1 := by
      have : 2 * Real.pi * Complex.I * ((ε : ℤ) : ℂ) * (((m : ℝ) * x + (n : ℝ) * (x / D) : ℝ) : ℂ) =
          ((2 * Real.pi * (ε : ℝ) * ((m : ℝ) * x + (n : ℝ) * (x / D)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hph, mul_one]
    have hsq : Real.sqrt y * Real.sqrt (y / D) ≤ 1 / (q : ℝ) := by
      rw [← Real.sqrt_mul hy.le, ← mul_div_assoc, Real.sqrt_div (by positivity), ← sq, Real.sqrt_sq hy.le]
      have hq2y2 : (q : ℝ) ^ 2 * y ^ 2 ≤ D := by dsimp only [D]; nlinarith [sq_nonneg x]
      have hqy : (q : ℝ) * y ≤ Real.sqrt D := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (q : ℝ) * y)]
        exact Real.sqrt_le_sqrt (by rw [mul_pow]; exact hq2y2)
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hD_pos) hq_pos]; linarith
    calc Real.sqrt y * Real.sqrt (y / D) * ‖scsDiProfile T _‖ * ‖scsDiProfile T _‖
        ≤ (1 / (q : ℝ)) * 4 * 4 := by gcongr; exact scsDiProfile_norm_le hT_pos _; exact scsDiProfile_norm_le hT_pos _
      _ = 16 / (q : ℝ) := by ring
  have hK_cont_pos : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    scsDiK_continuousOn T ε hq m n
  -- Step 1: Substitute `x = y * s`, swap `(y, s)`, substitute `y = r / √(1 + s^2)`, swap `(s, r)`!
  have hstep12 : scsDiPhi T a b ε q m n =
      ∫ r in Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ)),
        ((r⁻¹ : ℝ) : ℂ) *
          ∫ s : ℝ, K (r * s / Real.sqrt (1 + s ^ 2)) (r / Real.sqrt (1 + s ^ 2)) := by
    unfold scsDiPhi
    change (∫ y in Set.Icc a b, (((y ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x : ℝ, K x y) = _
    -- Step 1a: `x = y * s` for each `y ∈ Icc a b`:
    have hx_sub : ∀ y ∈ Set.Icc a b,
        (((y ^ 2)⁻¹ : ℝ) : ℂ) * (∫ x : ℝ, K x y) = ∫ s : ℝ, ((y⁻¹ : ℝ) : ℂ) * K (y * s) y := fun y hy => by
      have hy_pos : 0 < y := lt_of_lt_of_le ha_pos hy.1
      have hch := Measure.integral_comp_mul_left (g := fun x : ℝ => K x y) y
      rw [abs_of_pos (inv_pos.mpr hy_pos), Complex.real_smul] at hch
      have hmul := congrArg (fun z : ℂ => ((y⁻¹ : ℝ) : ℂ) * z) hch.symm
      rw [← mul_assoc, ← Complex.ofReal_mul, show y⁻¹ * y⁻¹ = (y ^ 2)⁻¹ by field_simp [hy_pos.ne']] at hmul
      rw [hmul, integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Icc hx_sub]
    -- Extend `y` from `Icc a b` to `Ioi 0` (since `K` vanishes outside `y ∈ Icc a b`):
    have hy_ext : (∫ y in Set.Icc a b, ∫ s : ℝ, ((y⁻¹ : ℝ) : ℂ) * K (y * s) y) =
        ∫ y in Set.Ioi (0 : ℝ), ∫ s : ℝ, ((y⁻¹ : ℝ) : ℂ) * K (y * s) y := by
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (lt_of_lt_of_le ha_pos hy.1)]
      · rw [Set.indicator_of_notMem hy]
        have hz : (∫ s : ℝ, ((y⁻¹ : ℝ) : ℂ) * K (y * s) y) = 0 := by
          refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
          dsimp only
          by_cases hk0 : K (y * s) y = 0
          · rw [hk0, mul_zero]; rfl
          · exact False.elim (hy (hK_supp (y * s) y hk0).1)
        by_cases hy0 : y ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hy0, hz]
        · rw [Set.indicator_of_notMem hy0]
    rw [hy_ext]
    -- Integrability of `(y, s) ↦ y⁻¹ * K (y * s) y` on `Ioi 0 × ℝ` (supported on compact `Icc a b × Icc (-S₀) S₀`!):
    set S₀ : ℝ := (4 / (q : ℝ)) / a
    have hKys_supp : ∀ p : ℝ × ℝ, p.1 > 0 → (p.1 ∉ Set.Icc a b ∨ p.2 ∉ Set.Icc (-S₀) S₀) →
        K (p.1 * p.2) p.1 = 0 := fun p _ hnot => by
      by_contra hne
      have hsp := hK_supp (p.1 * p.2) p.1 hne
      rcases hnot with h1 | h2
      · exact h1 hsp.1
      · apply h2; rw [Set.mem_Icc, ← abs_le]
        have hx := hsp.2.2.2.1
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le ha_pos hsp.1.1)] at hx
        dsimp only [S₀]; rw [le_div_iff₀ ha_pos]
        calc |p.2| * a ≤ |p.2| * p.1 := mul_le_mul_of_nonneg_left hsp.1.1 (abs_nonneg p.2)
          _ = p.1 * |p.2| := mul_comm _ _
          _ ≤ 4 / (q : ℝ) := hx
    have hint1 : Integrable (fun p : ℝ × ℝ => ((p.1⁻¹ : ℝ) : ℂ) * K (p.1 * p.2) p.1)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ =>
          (Set.Icc a b).indicator (fun _ => a⁻¹ * (16 / (q : ℝ))) p.1 *
          (Set.Icc (-S₀) S₀).indicator (fun _ => (1 : ℝ)) p.2)
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
        have h1 : Integrable (fun y : ℝ => (Set.Icc a b).indicator (fun _ => a⁻¹ * (16 / (q : ℝ))) y)
            (volume.restrict (Set.Ioi (0 : ℝ))) :=
          ((continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc).restrict
        have h2 : Integrable (fun s : ℝ => (Set.Icc (-S₀) S₀).indicator (fun _ => (1 : ℝ)) s) volume :=
          (continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
        exact h1.mul_prod h2
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => ((p.1⁻¹ : ℝ) : ℂ) * K (p.1 * p.2) p.1)
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
        scsDiK_ys_aestronglyMeasurable T ε hq m n
      refine hdom.mono' hmeas ?_
      rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
      have hy_pos : 0 < p.1 := hp.1
      by_cases hm : p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (-S₀) S₀
      · rw [Set.indicator_of_mem hm.1, Set.indicator_of_mem hm.2, mul_one, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le)]
        exact mul_le_mul (inv_anti₀ ha_pos hm.1.1) (hK_bd (p.1 * p.2) p.1 hy_pos) (norm_nonneg _) (by positivity)
      · have hnot : p.1 ∉ Set.Icc a b ∨ p.2 ∉ Set.Icc (-S₀) S₀ := not_and_or.mp hm
        rw [hKys_supp p hy_pos hnot, mul_zero, norm_zero]
        exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    rw [MeasureTheory.integral_integral_swap hint1]
    -- Step 1b: For fixed `s`, substitute `y = c_s * r` with `c_s = (Real.sqrt (1 + s^2))⁻¹`:
    have hr_sub : ∀ s : ℝ,
        (∫ y in Set.Ioi (0 : ℝ), ((y⁻¹ : ℝ) : ℂ) * K (y * s) y) =
        ∫ r in Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ)),
          ((r⁻¹ : ℝ) : ℂ) * K (r * s / Real.sqrt (1 + s ^ 2)) (r / Real.sqrt (1 + s ^ 2)) := fun s => by
      set c_s : ℝ := (Real.sqrt (1 + s ^ 2))⁻¹
      have hcs_pos : 0 < c_s := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
      have hch := Measure.integral_comp_mul_left
        (g := fun y : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun z => ((z⁻¹ : ℝ) : ℂ) * K (z * s) z) y) c_s
      rw [abs_of_pos (inv_pos.mpr hcs_pos), Complex.real_smul, integral_indicator measurableSet_Ioi] at hch
      have hmul := congrArg (fun z : ℂ => (c_s : ℂ) * z) hch
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hcs_pos.ne', Complex.ofReal_one, one_mul] at hmul
      rw [← hmul, ← integral_const_mul, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      dsimp only
      by_cases hr : r ∈ Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ))
      · have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
        have hcsr_pos : 0 < c_s * r := mul_pos hcs_pos hr_pos
        rw [Set.indicator_of_mem hcsr_pos, Set.indicator_of_mem hr, ← mul_assoc, ← Complex.ofReal_mul]
        have h1 : c_s * (c_s * r)⁻¹ = r⁻¹ := by field_simp [hcs_pos.ne', hr_pos.ne']
        have h2 : c_s * r * s = r * s / Real.sqrt (1 + s ^ 2) := by dsimp only [c_s]; ring
        have h3 : c_s * r = r / Real.sqrt (1 + s ^ 2) := by dsimp only [c_s]; ring
        rw [h1, h2, h3]
      · rw [Set.indicator_of_notMem hr]
        by_cases hcsr : c_s * r ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hcsr]
          have hr_pos : 0 < r := by nlinarith [Set.mem_Ioi.mp hcsr]
          have hsq_eq : Real.sqrt ((c_s * r * s) ^ 2 + (c_s * r) ^ 2) = r := by
            have h1 : (c_s * r * s) ^ 2 + (c_s * r) ^ 2 = r ^ 2 * (c_s ^ 2 * (1 + s ^ 2)) := by ring
            have h2 : c_s ^ 2 * (1 + s ^ 2) = 1 := by
              dsimp only [c_s]; rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
            rw [h1, h2, mul_one, Real.sqrt_sq hr_pos.le]
          by_cases hk0 : K (c_s * r * s) (c_s * r) = 0
          · rw [hk0, mul_zero, mul_zero]
          · exact False.elim (hr (hsq_eq ▸ (hK_supp (c_s * r * s) (c_s * r) hk0).2.2.2.2))
        · rw [Set.indicator_of_notMem hcsr, mul_zero]
    simp_rw [hr_sub]
    -- Step 1c: Swap `(s, r)` via Fubini (supported on compact `Icc (-S₀) S₀ × Icc (1/(4q)) (4/q)`!):
    have hint2 : Integrable (fun p : ℝ × ℝ =>
        ((p.2⁻¹ : ℝ) : ℂ) * K (p.2 * p.1 / Real.sqrt (1 + p.1 ^ 2)) (p.2 / Real.sqrt (1 + p.1 ^ 2)))
        (volume.prod (volume.restrict (Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ))))) := by
      have hdom : Integrable (fun p : ℝ × ℝ =>
          (Set.Icc (-S₀) S₀).indicator (fun _ => (1 : ℝ)) p.1 *
          (Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ))).indicator (fun _ => (4 * (q : ℝ)) * (16 / (q : ℝ))) p.2)
          (volume.prod (volume.restrict (Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ))))) := by
        have h1 : Integrable (fun s : ℝ => (Set.Icc (-S₀) S₀).indicator (fun _ => (1 : ℝ)) s) volume :=
          (continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
        have h2 : Integrable (fun r : ℝ => (Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ))).indicator
            (fun _ => (4 * (q : ℝ)) * (16 / (q : ℝ))) r) (volume.restrict (Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ)))) :=
          ((continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc).restrict
        exact h1.mul_prod h2
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          ((p.2⁻¹ : ℝ) : ℂ) * K (p.2 * p.1 / Real.sqrt (1 + p.1 ^ 2)) (p.2 / Real.sqrt (1 + p.1 ^ 2)))
          (volume.prod (volume.restrict (Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ))))) :=
        scsDiK_sr_aestronglyMeasurable T ε hq m n
      refine hdom.mono' hmeas ?_
      rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with p hp
      have hr_mem : p.2 ∈ Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ)) := hp.2
      have hr_pos : 0 < p.2 := lt_of_lt_of_le (by positivity) hr_mem.1
      have hy_pos : 0 < p.2 / Real.sqrt (1 + p.1 ^ 2) := div_pos hr_pos (Real.sqrt_pos.mpr (by positivity))
      by_cases hs : p.1 ∈ Set.Icc (-S₀) S₀
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hr_mem, one_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
        have hr_inv : p.2⁻¹ ≤ 4 * (q : ℝ) := by
          have h1 := hr_mem.1; rw [one_div] at h1
          exact (inv_le_comm₀ hr_pos (by positivity)).mpr h1
        exact mul_le_mul hr_inv (hK_bd _ _ hy_pos) (norm_nonneg _) (by positivity)
      · have hk0 : K (p.2 * p.1 / Real.sqrt (1 + p.1 ^ 2)) (p.2 / Real.sqrt (1 + p.1 ^ 2)) = 0 := by
          have h1 := hKys_supp (p.2 / Real.sqrt (1 + p.1 ^ 2), p.1) hy_pos (Or.inr hs)
          rwa [show p.2 / Real.sqrt (1 + p.1 ^ 2) * p.1 = p.2 * p.1 / Real.sqrt (1 + p.1 ^ 2) by ring] at h1
        rw [hk0, mul_zero, norm_zero]
        exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (Set.indicator_nonneg (fun _ _ => by positivity) _)
    rw [MeasureTheory.integral_integral_swap hint2]
    refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
    rw [integral_const_mul]
  rw [hstep12]
  -- Step 2: Bound each `r ∈ Icc (1/(4q)) (4/q)` fiber via `scs_di_s_to_w_integral` + `scs_di_w_fourier_decay`!
  have hr_bd : ∀ r ∈ Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ)),
      ‖((r⁻¹ : ℝ) : ℂ) * ∫ s : ℝ, K (r * s / Real.sqrt (1 + s ^ 2)) (r / Real.sqrt (1 + s ^ 2))‖ ≤
        r⁻¹ * ((q : ℝ)⁻¹ * (16 * Real.pi * ((M : ℝ) / ((q : ℝ) * T))) ^ 2 *
          C_w * (32 * Real.pi * ((M : ℝ) / ((q : ℝ) * T ^ 2))) ^ k) := fun r hr => by
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr_pos.le)
    set A₁ : ℝ := 2 * Real.pi * (m : ℝ) * r / T
    set A₂ : ℝ := 2 * Real.pi * (n : ℝ) / (T * (q : ℝ) ^ 2 * r)
    have hA₁_pos : 0 < A₁ := by positivity
    have hA₂_pos : 0 < A₂ := by positivity
    by_cases hA : 1 / 2 ≤ A₁ ∧ 1 / 2 ≤ A₂
    · set ξ : ℝ := -((ε : ℝ) * ((m : ℝ) * r + (n : ℝ) / ((q : ℝ) ^ 2 * r)))
      have hK_eq_s : ∀ s : ℝ, K (r * s / Real.sqrt (1 + s ^ 2)) (r / Real.sqrt (1 + s ^ 2)) =
          (((A₁ * A₂ / (q : ℝ) : ℝ) : ℂ)) *
            (((1 / (1 + s ^ 2) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
              ((scsDiBump (A₁ / Real.sqrt (1 + s ^ 2)) * scsDiBump (A₂ / Real.sqrt (1 + s ^ 2)) : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((s / Real.sqrt (1 + s ^ 2) : ℝ) : ℂ))) := fun s => by
        have h1s_pos : 0 < 1 + s ^ 2 := by positivity
        have hsq_pos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr h1s_pos
        set x := r * s / Real.sqrt (1 + s ^ 2)
        set y := r / Real.sqrt (1 + s ^ 2)
        have hD_eq : (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2) = (q : ℝ) ^ 2 * r ^ 2 := by
          dsimp only [x, y]
          have : (r * s / Real.sqrt (1 + s ^ 2)) ^ 2 + (r / Real.sqrt (1 + s ^ 2)) ^ 2 = r ^ 2 := by
            rw [div_pow, div_pow, Real.sq_sqrt h1s_pos.le, ← add_div]
            have : (r * s) ^ 2 + r ^ 2 = r ^ 2 * (1 + s ^ 2) := by ring
            rw [this, mul_div_cancel_right₀ _ h1s_pos.ne']
          rw [this]
        have harg1 : 2 * Real.pi * (m : ℝ) * y / T = A₁ / Real.sqrt (1 + s ^ 2) := by
          dsimp only [y, A₁]; ring
        have harg2 : 2 * Real.pi * (n : ℝ) * (y / ((q : ℝ) ^ 2 * r ^ 2)) / T = A₂ / Real.sqrt (1 + s ^ 2) := by
          dsimp only [y, A₂]; field_simp [hT_pos.ne', hq_pos.ne', hr_pos.ne', hsq_pos.ne']
        have hsq_prod : Real.sqrt y * Real.sqrt (y / ((q : ℝ) ^ 2 * r ^ 2)) = 1 / ((q : ℝ) * Real.sqrt (1 + s ^ 2)) := by
          have hy_pos : 0 < y := div_pos hr_pos hsq_pos
          rw [← Real.sqrt_mul hy_pos.le, ← mul_div_assoc, Real.sqrt_div (by positivity),
            ← sq, Real.sqrt_sq hy_pos.le, show (q : ℝ) ^ 2 * r ^ 2 = ((q : ℝ) * r) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
          dsimp only [y]; field_simp [hq_pos.ne', hr_pos.ne', hsq_pos.ne']
        have hcube : Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + s ^ 2) = (1 + s ^ 2) ^ ((3 : ℝ) / 2) := by
          rw [show Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + s ^ 2) = Real.sqrt (1 + s ^ 2) ^ 3 by ring,
            Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul h1s_pos.le]
          congr 1; norm_num
        have hph : 2 * Real.pi * Complex.I * ((ε : ℤ) : ℂ) * (((m : ℝ) * x + (n : ℝ) * (x / ((q : ℝ) ^ 2 * r ^ 2)) : ℝ) : ℂ) =
            -2 * Real.pi * Complex.I * (ξ : ℂ) * ((s / Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) := by
          dsimp only [x, ξ]
          have hr_eq : (m : ℝ) * (r * s / Real.sqrt (1 + s ^ 2)) +
              (n : ℝ) * (r * s / Real.sqrt (1 + s ^ 2) / ((q : ℝ) ^ 2 * r ^ 2)) =
              ((m : ℝ) * r + (n : ℝ) / ((q : ℝ) ^ 2 * r)) * (s / Real.sqrt (1 + s ^ 2)) := by
            field_simp [hq_pos.ne', hr_pos.ne', hsq_pos.ne']
          rw [hr_eq]; push_cast; ring
        dsimp only [K]; unfold scsDiK
        change ((Real.sqrt y * Real.sqrt (y / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) : ℝ) : ℂ) *
            scsDiProfile T (2 * Real.pi * (m : ℝ) * y) *
            scsDiProfile T (2 * Real.pi * (n : ℝ) * (y / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)))) *
            Complex.exp (2 * Real.pi * Complex.I * ((ε : ℤ) : ℂ) *
              (((m : ℝ) * x + (n : ℝ) * (x / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) : ℝ) : ℂ)) = _
        rw [hD_eq, hsq_prod, hph]
        unfold scsDiProfile
        rw [harg1, harg2]
        have hreal_fac : (1 / ((q : ℝ) * Real.sqrt (1 + s ^ 2))) * (A₁ / Real.sqrt (1 + s ^ 2)) *
            (A₂ / Real.sqrt (1 + s ^ 2)) = (A₁ * A₂ / (q : ℝ)) * (1 / (1 + s ^ 2) ^ ((3 : ℝ) / 2)) := by
          rw [← hcube]; field_simp [hq_pos.ne', hsq_pos.ne']
        have hreal_c : (((1 / ((q : ℝ) * Real.sqrt (1 + s ^ 2)) : ℝ) : ℂ) *
            ((A₁ / Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) *
            ((A₂ / Real.sqrt (1 + s ^ 2) : ℝ) : ℂ)) =
            ((A₁ * A₂ / (q : ℝ) : ℝ) : ℂ) * ((1 / (1 + s ^ 2) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hreal_fac]
        simp only [Complex.ofReal_mul]
        linear_combination hreal_c *
          ((scsDiBump (A₁ / Real.sqrt (1 + s ^ 2)) : ℂ) * (scsDiBump (A₂ / Real.sqrt (1 + s ^ 2)) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((s / Real.sqrt (1 + s ^ 2) : ℝ) : ℂ)))
      simp_rw [hK_eq_s]
      rw [integral_const_mul, scs_di_s_to_w_integral hA.1 hA.2, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hξ_ge : T * max A₁ A₂ ≤ 2 * Real.pi * |ξ| := by
        have hεR : |(ε : ℝ)| = 1 := by exact_mod_cast hε
        have hsum_eq : 2 * Real.pi * |ξ| = T * (A₁ + A₂) := by
          dsimp only [ξ, A₁, A₂]
          rw [abs_neg, abs_mul, hεR, one_mul, abs_of_pos (by positivity)]
          field_simp [hT_pos.ne', hq_pos.ne', hr_pos.ne']
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hT_pos.le
      have hξ_ne : ξ ≠ 0 := by
        intro h0; rw [h0, abs_zero, mul_zero] at hξ_ge
        have : 0 < T * max A₁ A₂ := mul_pos hT_pos (lt_max_of_lt_left hA₁_pos); linarith
      have hdec := hCw hA.1 hA.2 hξ_ne
      have hmax_le : max A₁ A₂ ≤ 16 * Real.pi * ((M : ℝ) / ((q : ℝ) * T)) := by
        refine max_le ?_ ?_
        · dsimp only [A₁]
          have hm2R : (m : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hm2
          calc 2 * Real.pi * (m : ℝ) * r / T ≤ 2 * Real.pi * (2 * (M : ℝ)) * (4 / (q : ℝ)) / T := by
                gcongr; exact hr.2
            _ = 16 * Real.pi * ((M : ℝ) / ((q : ℝ) * T)) := by field_simp [hq_pos.ne', hT_pos.ne']; ring
        · dsimp only [A₂]
          have hn2R : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hn2
          have hr1 : 1 / (4 * (q : ℝ)) ≤ r := hr.1
          calc 2 * Real.pi * (n : ℝ) / (T * (q : ℝ) ^ 2 * r)
              ≤ 2 * Real.pi * (2 * (M : ℝ)) / (T * (q : ℝ) ^ 2 * (1 / (4 * (q : ℝ)))) := by
                gcongr
            _ = 16 * Real.pi * ((M : ℝ) / ((q : ℝ) * T)) := by field_simp [hq_pos.ne', hT_pos.ne']; ring
      have hA1A2 : A₁ * A₂ ≤ (16 * Real.pi * ((M : ℝ) / ((q : ℝ) * T))) ^ 2 := by
        rw [sq]; exact mul_le_mul ((le_max_left _ _).trans hmax_le) ((le_max_right _ _).trans hmax_le) hA₂_pos.le (by positivity)
      have hquot : (max A₁ A₂) ^ (2 * k) / (2 * Real.pi * |ξ|) ^ k ≤
          (16 * Real.pi * ((M : ℝ) / ((q : ℝ) * T ^ 2))) ^ k := by
        calc (max A₁ A₂) ^ (2 * k) / (2 * Real.pi * |ξ|) ^ k
            ≤ (max A₁ A₂) ^ (2 * k) / (T * max A₁ A₂) ^ k :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hξ_ge k)
          _ = (max A₁ A₂ / T) ^ k := by
              rw [mul_pow, div_pow, pow_mul, sq, mul_pow]
              field_simp [(lt_max_of_lt_left hA₁_pos).ne', hT_pos.ne']
          _ ≤ (16 * Real.pi * ((M : ℝ) / ((q : ℝ) * T)) / T) ^ k :=
              pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hmax_le hT_pos.le) k
          _ = (16 * Real.pi * ((M : ℝ) / ((q : ℝ) * T ^ 2))) ^ k := by
              congr 1; field_simp [hq_pos.ne', hT_pos.ne']
      calc A₁ * A₂ / (q : ℝ) * ‖𝓕 (fun w => (scsDiWAtom A₁ A₂ 0 0 scsDiBump scsDiBump w : ℂ)) ξ‖
          ≤ ((16 * Real.pi * ((M : ℝ) / ((q : ℝ) * T))) ^ 2 / (q : ℝ)) *
              (C_w * (max A₁ A₂) ^ (2 * k) / (2 * Real.pi * |ξ|) ^ k) :=
            mul_le_mul (div_le_div_of_nonneg_right hA1A2 hq_pos.le) hdec (norm_nonneg _) (by positivity)
        _ = (q : ℝ)⁻¹ * (16 * Real.pi * ((M : ℝ) / ((q : ℝ) * T))) ^ 2 * C_w *
              ((max A₁ A₂) ^ (2 * k) / (2 * Real.pi * |ξ|) ^ k) := by ring
        _ ≤ (q : ℝ)⁻¹ * (16 * Real.pi * ((M : ℝ) / ((q : ℝ) * T))) ^ 2 * C_w *
              (16 * Real.pi * ((M : ℝ) / ((q : ℝ) * T ^ 2))) ^ k := by gcongr
        _ ≤ (q : ℝ)⁻¹ * (16 * Real.pi * ((M : ℝ) / ((q : ℝ) * T))) ^ 2 * C_w *
              (32 * Real.pi * ((M : ℝ) / ((q : ℝ) * T ^ 2))) ^ k := by
            gcongr; norm_num
    · -- If `A₁ < 1/2` or `A₂ < 1/2`, then `K` vanishes identically for all `s`!
      have hzero : (∫ s : ℝ, K (r * s / Real.sqrt (1 + s ^ 2)) (r / Real.sqrt (1 + s ^ 2))) = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
        have hsq_ge : (1 : ℝ) ≤ Real.sqrt (1 + s ^ 2) := by
          have h1s : (1 : ℝ) ≤ 1 + s ^ 2 := by linarith [sq_nonneg s]
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (1 + s ^ 2) := Real.sqrt_le_sqrt h1s
        have hD_eq : (q : ℝ) ^ 2 * ((r * s / Real.sqrt (1 + s ^ 2)) ^ 2 + (r / Real.sqrt (1 + s ^ 2)) ^ 2) = (q : ℝ) ^ 2 * r ^ 2 := by
          rw [div_pow, div_pow, Real.sq_sqrt (by positivity), ← add_div,
            show (r * s) ^ 2 + r ^ 2 = r ^ 2 * (1 + s ^ 2) by ring, mul_div_cancel_right₀ _ (by positivity)]
        dsimp only [K]; unfold scsDiK
        rw [hD_eq]
        rcases not_and_or.mp hA with h1 | h2
        · push Not at h1
          have hlt : 2 * Real.pi * (m : ℝ) * (r / Real.sqrt (1 + s ^ 2)) < T / 2 := by
            have h1' : 2 * Real.pi * (m : ℝ) * r < T / 2 := by
              dsimp only [A₁] at h1; rw [div_lt_iff₀ hT_pos] at h1; linarith
            calc 2 * Real.pi * (m : ℝ) * (r / Real.sqrt (1 + s ^ 2))
                = (2 * Real.pi * (m : ℝ) * r) / Real.sqrt (1 + s ^ 2) := by ring
              _ ≤ 2 * Real.pi * (m : ℝ) * r := div_le_self (by positivity) hsq_ge
              _ < T / 2 := h1'
          rw [scsDiProfile_support hT_pos _ (fun h => by linarith [h.1])]; simp
        · push Not at h2
          have hlt : 2 * Real.pi * (n : ℝ) * (r / Real.sqrt (1 + s ^ 2) / ((q : ℝ) ^ 2 * r ^ 2)) < T / 2 := by
            have h2' : 2 * Real.pi * (n : ℝ) / ((q : ℝ) ^ 2 * r) < T / 2 := by
              dsimp only [A₂] at h2; rw [div_lt_iff₀ (by positivity)] at h2
              rw [div_lt_iff₀ (by positivity)]; linarith
            have heq : 2 * Real.pi * (n : ℝ) * (r / Real.sqrt (1 + s ^ 2) / ((q : ℝ) ^ 2 * r ^ 2)) =
                (2 * Real.pi * (n : ℝ) / ((q : ℝ) ^ 2 * r)) / Real.sqrt (1 + s ^ 2) := by
              field_simp [hq_pos.ne', hr_pos.ne', (Real.sqrt_pos.mpr (by positivity)).ne']
            rw [heq]; exact (div_le_self (by positivity) hsq_ge).trans_lt h2'
          have hpz : scsDiProfile T (2 * Real.pi * (n : ℝ) * (r / Real.sqrt (1 + s ^ 2) / ((q : ℝ) ^ 2 * r ^ 2))) = 0 :=
            scsDiProfile_support hT_pos _ (fun h => by linarith [h.1])
          rw [hpz]; simp
      rw [hzero, norm_zero]; positivity
  -- Step 3: Integrate `r⁻¹` over `Icc (1/(4q)) (4/q)` to get `Real.log 16`!
  set C_r : ℝ := (q : ℝ)⁻¹ * (16 * Real.pi * ((M : ℝ) / ((q : ℝ) * T))) ^ 2 *
    C_w * (32 * Real.pi * ((M : ℝ) / ((q : ℝ) * T ^ 2))) ^ k
  have hr_int : IntegrableOn (fun r : ℝ => r⁻¹ * C_r) (Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ))) :=
    ((continuousOn_id.inv₀ (fun r (hr : r ∈ Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ))) =>
      (lt_of_lt_of_le (by positivity) hr.1).ne')).mul continuousOn_const).integrableOn_compact isCompact_Icc
  have hL_int : IntegrableOn (fun r : ℝ => ‖((r⁻¹ : ℝ) : ℂ) * ∫ s : ℝ, K (r * s / Real.sqrt (1 + s ^ 2)) (r / Real.sqrt (1 + s ^ 2))‖)
      (Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ))) := by
    have hdom_s : Integrable (fun s : ℝ => (Set.Icc (-((4 / (q : ℝ)) / a)) ((4 / (q : ℝ)) / a)).indicator (fun _ => (16 / (q : ℝ))) s) volume :=
      (continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
    have hcont_r : ContinuousOn (fun r : ℝ => ∫ s : ℝ, K (r * s / Real.sqrt (1 + s ^ 2)) (r / Real.sqrt (1 + s ^ 2)))
        (Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ))) := by
      refine continuousOn_of_dominated (bound := fun s : ℝ =>
        (Set.Icc (-((4 / (q : ℝ)) / a)) ((4 / (q : ℝ)) / a)).indicator (fun _ => (16 / (q : ℝ))) s) ?_ ?_ hdom_s ?_
      · intro r hr
        have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
        have hc : Continuous (fun s : ℝ => K (r * s / Real.sqrt (1 + s ^ 2)) (r / Real.sqrt (1 + s ^ 2))) := by
          have hc_sq : Continuous (fun s : ℝ => Real.sqrt (1 + s ^ 2)) :=
            Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
          have h1 : Continuous (fun s : ℝ => (r * s / Real.sqrt (1 + s ^ 2), r / Real.sqrt (1 + s ^ 2))) :=
            ((continuous_const.mul continuous_id).div hc_sq (fun s => (Real.sqrt_pos.mpr (by positivity)).ne')).prodMk
              (continuous_const.div hc_sq (fun s => (Real.sqrt_pos.mpr (by positivity)).ne'))
          refine continuous_iff_continuousAt.mpr fun s => ?_
          have hpos_y : 0 < r / Real.sqrt (1 + s ^ 2) := div_pos hr_pos (Real.sqrt_pos.mpr (by positivity))
          have hmem : (r * s / Real.sqrt (1 + s ^ 2), r / Real.sqrt (1 + s ^ 2)) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) := ⟨trivial, hpos_y⟩
          have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
          exact (hK_cont_pos.continuousAt (hopen.mem_nhds hmem)).comp (f := fun s : ℝ => (r * s / Real.sqrt (1 + s ^ 2), r / Real.sqrt (1 + s ^ 2))) (g := fun p : ℝ × ℝ => K p.1 p.2) h1.continuousAt
        exact hc.aestronglyMeasurable
      · intro r hr
        have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
        refine Eventually.of_forall fun s => ?_
        have hy_pos : 0 < r / Real.sqrt (1 + s ^ 2) := div_pos hr_pos (Real.sqrt_pos.mpr (by positivity))
        by_cases hs : s ∈ Set.Icc (-((4 / (q : ℝ)) / a)) ((4 / (q : ℝ)) / a)
        · rw [Set.indicator_of_mem hs]; exact hK_bd _ _ hy_pos
        · rw [Set.indicator_of_notMem hs]
          have hk0 : K (r * s / Real.sqrt (1 + s ^ 2)) (r / Real.sqrt (1 + s ^ 2)) = 0 := by
            by_contra hne
            have hsp := hK_supp (r * s / Real.sqrt (1 + s ^ 2)) (r / Real.sqrt (1 + s ^ 2)) hne
            apply hs; rw [Set.mem_Icc, ← abs_le]
            have hx := hsp.2.2.2.1
            have heq : r * s / Real.sqrt (1 + s ^ 2) = (r / Real.sqrt (1 + s ^ 2)) * s := by ring
            rw [heq, abs_mul, abs_of_pos hy_pos] at hx
            rw [le_div_iff₀ ha_pos]
            calc |s| * a ≤ |s| * (r / Real.sqrt (1 + s ^ 2)) := mul_le_mul_of_nonneg_left hsp.1.1 (abs_nonneg s)
              _ = r / Real.sqrt (1 + s ^ 2) * |s| := mul_comm _ _
              _ ≤ 4 / (q : ℝ) := hx
          rw [hk0, norm_zero]
      · refine Eventually.of_forall fun s => ?_
        intro r hr
        have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
        have hpos_y : 0 < r / Real.sqrt (1 + s ^ 2) := div_pos hr_pos (Real.sqrt_pos.mpr (by positivity))
        have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
        have hmem : (r * s / Real.sqrt (1 + s ^ 2), r / Real.sqrt (1 + s ^ 2)) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) := ⟨trivial, hpos_y⟩
        have h1 : Continuous (fun r' : ℝ => (r' * s / Real.sqrt (1 + s ^ 2), r' / Real.sqrt (1 + s ^ 2))) :=
          ((continuous_id.mul continuous_const).div_const _).prodMk (continuous_id.div_const _)
        exact ((hK_cont_pos.continuousAt (hopen.mem_nhds hmem)).comp
          (f := fun r' : ℝ => (r' * s / Real.sqrt (1 + s ^ 2), r' / Real.sqrt (1 + s ^ 2)))
          (g := fun p : ℝ × ℝ => K p.1 p.2) h1.continuousAt).continuousWithinAt
    have hmeas_r : AEStronglyMeasurable
        (fun r : ℝ => ‖((r⁻¹ : ℝ) : ℂ) * ∫ s : ℝ, K (r * s / Real.sqrt (1 + s ^ 2)) (r / Real.sqrt (1 + s ^ 2))‖)
        (volume.restrict (Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ)))) :=
      (((Complex.continuous_ofReal.continuousOn.comp
        (continuousOn_id.inv₀ (fun r (hr : r ∈ Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ))) =>
          (lt_of_lt_of_le (by positivity) hr.1).ne'))
        (Set.mapsTo_univ _ _)).mul hcont_r).aestronglyMeasurable measurableSet_Icc).norm
    exact hr_int.mono' hmeas_r ((ae_restrict_mem measurableSet_Icc).mono fun r hr => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hr_bd r hr)
  have hI_r : (∫ r in Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ)), r⁻¹ * C_r) = Real.log 16 * C_r := by
    rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by rw [div_le_div_iff₀ (by positivity) hq_pos]; nlinarith [hq_pos]),
      integral_inv_of_pos (by positivity) (by positivity)]
    congr 2; field_simp [hq_pos.ne']; ring
  have hnorm_le : ‖∫ r in Set.Icc (1 / (4 * (q : ℝ))) (4 / (q : ℝ)),
        ((r⁻¹ : ℝ) : ℂ) * ∫ s : ℝ, K (r * s / Real.sqrt (1 + s ^ 2)) (r / Real.sqrt (1 + s ^ 2))‖ ≤
      Real.log 16 * C_r := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← hI_r]
    exact setIntegral_mono_on hL_int hr_int measurableSet_Icc hr_bd
  refine hnorm_le.trans_eq ?_
  dsimp only [C_r]; rw [mul_pow, mul_pow]; ring

end Bfi47Scs
