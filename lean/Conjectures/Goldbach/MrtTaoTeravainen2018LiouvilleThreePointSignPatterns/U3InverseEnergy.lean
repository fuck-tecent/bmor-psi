import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.BohrAndFourierComplexity

/-! # U3 Norm Identity and Step 1 Additive Energy of Approximate Phase Frequencies -/

namespace MrtTt2018

noncomputable section

/-- Multiplicative discrete derivative `Δ_h f(x) = f(x) conj(f(x + h))`. -/
def diffOp {P : ℕ} (h : ZMod P) (f : ZMod P → ℂ) (x : ZMod P) : ℂ :=
  f x * starRingEnd ℂ (f (x + h))

/-- Fourth power of the Gowers U2 uniformity norm on `ZMod P`. -/
def u2NormPow4 {P : ℕ} [NeZero P] (g : ZMod P → ℂ) : ℝ :=
  (P : ℝ)⁻¹ ^ 3 * (∑ x : ZMod P, ∑ h₁ : ZMod P, ∑ h₂ : ZMod P,
    g x * starRingEnd ℂ (g (x + h₁)) * starRingEnd ℂ (g (x + h₂)) * g (x + h₁ + h₂)).re

/-- Eighth power of the Gowers U3 uniformity norm on `ZMod P`. -/
def u3NormPow8 {P : ℕ} [NeZero P] (f : ZMod P → ℂ) : ℝ :=
  (P : ℝ)⁻¹ ^ 4 * (∑ x : ZMod P, ∑ h₁ : ZMod P, ∑ h₂ : ZMod P, ∑ h₃ : ZMod P,
    f x * starRingEnd ℂ (f (x + h₁)) * starRingEnd ℂ (f (x + h₂)) * starRingEnd ℂ (f (x + h₃)) *
    f (x + h₁ + h₂) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * starRingEnd ℂ (f (x + h₁ + h₂ + h₃))).re

/-- Additive energy of the frequency graph `{(h, ξ h) : h ∈ H}` in `ZMod P × ZMod P`. -/
def graphAddEnergy {P : ℕ} (H : Finset (ZMod P)) (ξ : ZMod P → ZMod P) : ℕ :=
  (((H ×ˢ H) ×ˢ (H ×ˢ H)).filter fun q =>
    q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ ξ q.1.1 + ξ q.1.2 = ξ q.2.1 + ξ q.2.2).card

private lemma norm_sq_cast_eq_mul_star (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma norm_pow4_cast_eq (z : ℂ) :
    ((‖z‖ ^ 4 : ℝ) : ℂ) = z * starRingEnd ℂ z * starRingEnd ℂ z * z := by
  have h2 := norm_sq_cast_eq_mul_star z
  calc ((‖z‖ ^ 4 : ℝ) : ℂ) = (((‖z‖ ^ 2) * (‖z‖ ^ 2) : ℝ) : ℂ) := by congr 1; ring
    _ = ((‖z‖ ^ 2 : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := Complex.ofReal_mul _ _
    _ = (z * starRingEnd ℂ z) * (z * starRingEnd ℂ z) := by rw [h2]
    _ = z * starRingEnd ℂ z * starRingEnd ℂ z * z := by ring

lemma u2NormPow4_eq_sum_dft_pow4 {P : ℕ} [NeZero P] (g : ZMod P → ℂ) :
    u2NormPow4 g = ∑ ξ : ZMod P, ‖dft P g ξ‖ ^ 4 := by
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have hC : ((∑ ξ : ZMod P, ‖dft P g ξ‖ ^ 4 : ℝ) : ℂ) =
      (P : ℂ)⁻¹ ^ 3 * ∑ x : ZMod P, ∑ h₁ : ZMod P, ∑ h₂ : ZMod P,
        g x * starRingEnd ℂ (g (x + h₁)) * starRingEnd ℂ (g (x + h₂)) * g (x + h₁ + h₂) := by
    rw [Complex.ofReal_sum]
    have hstep1 : ∑ ξ : ZMod P, ((‖dft P g ξ‖ ^ 4 : ℝ) : ℂ) =
        (P : ℂ)⁻¹ ^ 4 * ∑ ξ : ZMod P, ∑ x₁ : ZMod P, ∑ x₂ : ZMod P, ∑ x₃ : ZMod P, ∑ x₄ : ZMod P,
          g x₁ * starRingEnd ℂ (g x₂) * starRingEnd ℂ (g x₃) * g x₄ *
            eP P ((x₂ + x₃ - x₁ - x₄) * ξ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [norm_pow4_cast_eq, star_dft, dft]
      have hfactor :
          ((P : ℂ)⁻¹ * ∑ x₁ : ZMod P, g x₁ * eP P (-ξ * x₁)) *
          ((P : ℂ)⁻¹ * ∑ x₂ : ZMod P, starRingEnd ℂ (g x₂) * eP P (ξ * x₂)) *
          ((P : ℂ)⁻¹ * ∑ x₃ : ZMod P, starRingEnd ℂ (g x₃) * eP P (ξ * x₃)) *
          ((P : ℂ)⁻¹ * ∑ x₄ : ZMod P, g x₄ * eP P (-ξ * x₄)) =
          (P : ℂ)⁻¹ ^ 4 *
            ((∑ x₁ : ZMod P, g x₁ * eP P (-ξ * x₁)) *
             ((∑ x₂ : ZMod P, starRingEnd ℂ (g x₂) * eP P (ξ * x₂)) *
              ((∑ x₃ : ZMod P, starRingEnd ℂ (g x₃) * eP P (ξ * x₃)) *
               (∑ x₄ : ZMod P, g x₄ * eP P (-ξ * x₄))))) := by ring
      rw [hfactor]
      refine congrArg ((P : ℂ)⁻¹ ^ 4 * ·) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₃ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₄ _ => ?_
      have he : eP P (-ξ * x₁) * eP P (ξ * x₂) * eP P (ξ * x₃) * eP P (-ξ * x₄) =
          eP P ((x₂ + x₃ - x₁ - x₄) * ξ) := by
        rw [← eP_add, ← eP_add, ← eP_add]
        exact congrArg (eP P) (by ring)
      linear_combination g x₁ * starRingEnd ℂ (g x₂) * starRingEnd ℂ (g x₃) * g x₄ * he
    have hstep2 :
        ∑ ξ : ZMod P, ∑ x₁ : ZMod P, ∑ x₂ : ZMod P, ∑ x₃ : ZMod P, ∑ x₄ : ZMod P,
          g x₁ * starRingEnd ℂ (g x₂) * starRingEnd ℂ (g x₃) * g x₄ *
            eP P ((x₂ + x₃ - x₁ - x₄) * ξ) =
        ∑ x₁ : ZMod P, ∑ x₂ : ZMod P, ∑ x₃ : ZMod P, ∑ x₄ : ZMod P,
          g x₁ * starRingEnd ℂ (g x₂) * starRingEnd ℂ (g x₃) * g x₄ *
            ∑ ξ : ZMod P, eP P ((x₂ + x₃ - x₁ - x₄) * ξ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₃ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₄ _ => ?_
      rw [Finset.mul_sum]
    have hstep3 :
        ∑ x₁ : ZMod P, ∑ x₂ : ZMod P, ∑ x₃ : ZMod P, ∑ x₄ : ZMod P,
          g x₁ * starRingEnd ℂ (g x₂) * starRingEnd ℂ (g x₃) * g x₄ *
            ∑ ξ : ZMod P, eP P ((x₂ + x₃ - x₁ - x₄) * ξ) =
        (P : ℂ) * ∑ x₁ : ZMod P, ∑ x₂ : ZMod P, ∑ x₃ : ZMod P,
          g x₁ * starRingEnd ℂ (g x₂) * starRingEnd ℂ (g x₃) * g (x₂ + x₃ - x₁) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₃ _ => ?_
      rw [Finset.sum_eq_single (x₂ + x₃ - x₁)]
      · rw [show x₂ + x₃ - x₁ - (x₂ + x₃ - x₁) = 0 by ring, sum_eP_mul]; simp; ring
      · intro x₄ _ hx₄
        have hne : x₂ + x₃ - x₁ - x₄ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx₄)
        rw [sum_eP_mul]; simp [hne]
      · intro hx; exact (hx (Finset.mem_univ _)).elim
    have hstep4 :
        ∑ x₁ : ZMod P, ∑ x₂ : ZMod P, ∑ x₃ : ZMod P,
          g x₁ * starRingEnd ℂ (g x₂) * starRingEnd ℂ (g x₃) * g (x₂ + x₃ - x₁) =
        ∑ x : ZMod P, ∑ h₁ : ZMod P, ∑ h₂ : ZMod P,
          g x * starRingEnd ℂ (g (x + h₁)) * starRingEnd ℂ (g (x + h₂)) * g (x + h₁ + h₂) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← sum_add_right_zmod (fun x₂ => ∑ x₃ : ZMod P,
        g x * starRingEnd ℂ (g x₂) * starRingEnd ℂ (g x₃) * g (x₂ + x₃ - x)) x]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [← sum_add_right_zmod (fun x₃ =>
        g x * starRingEnd ℂ (g (h₁ + x)) * starRingEnd ℂ (g x₃) * g (h₁ + x + x₃ - x)) x]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [show h₁ + x = x + h₁ by ring, show h₂ + x = x + h₂ by ring,
        show x + h₁ + (x + h₂) - x = x + h₁ + h₂ by ring]
    rw [hstep1, hstep2, hstep3, hstep4]
    have hpow : (P : ℂ)⁻¹ ^ 4 * (P : ℂ) = (P : ℂ)⁻¹ ^ 3 := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hP, mul_one]
    rw [← mul_assoc, hpow]
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re] at hre
  have hcast : ((P : ℂ)⁻¹ ^ 3) = (((P : ℝ)⁻¹ ^ 3 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul] at hre
  exact hre.symm

lemma u3NormPow8_eq_avg_u2 {P : ℕ} [NeZero P] (f : ZMod P → ℂ) :
    u3NormPow8 f = (P : ℝ)⁻¹ * ∑ h : ZMod P, u2NormPow4 (diffOp h f) := by
  unfold u3NormPow8 u2NormPow4
  rw [← Finset.mul_sum, ← mul_assoc, show (P : ℝ)⁻¹ * (P : ℝ)⁻¹ ^ 3 = (P : ℝ)⁻¹ ^ 4 by ring]
  refine congrArg ((P : ℝ)⁻¹ ^ 4 * ·) ?_
  rw [← Complex.re_sum]
  refine congrArg Complex.re ?_
  calc ∑ x : ZMod P, ∑ h₁ : ZMod P, ∑ h₂ : ZMod P, ∑ h₃ : ZMod P,
        f x * starRingEnd ℂ (f (x + h₁)) * starRingEnd ℂ (f (x + h₂)) *
          starRingEnd ℂ (f (x + h₃)) * f (x + h₁ + h₂) * f (x + h₁ + h₃) *
          f (x + h₂ + h₃) * starRingEnd ℂ (f (x + h₁ + h₂ + h₃))
      = ∑ h₃ : ZMod P, ∑ x : ZMod P, ∑ h₁ : ZMod P, ∑ h₂ : ZMod P,
          f x * starRingEnd ℂ (f (x + h₁)) * starRingEnd ℂ (f (x + h₂)) *
            starRingEnd ℂ (f (x + h₃)) * f (x + h₁ + h₂) * f (x + h₁ + h₃) *
            f (x + h₂ + h₃) * starRingEnd ℂ (f (x + h₁ + h₂ + h₃)) := by
        conv_rhs =>
          rw [Finset.sum_comm]
          arg 2; ext x
          rw [Finset.sum_comm]
          arg 2; ext h₁
          rw [Finset.sum_comm]
    _ = ∑ h : ZMod P, ∑ x : ZMod P, ∑ h₁ : ZMod P, ∑ h₂ : ZMod P,
          diffOp h f x * starRingEnd ℂ (diffOp h f (x + h₁)) *
            starRingEnd ℂ (diffOp h f (x + h₂)) * diffOp h f (x + h₁ + h₂) := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
        unfold diffOp
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring

lemma norm_diffOp_le_one {P : ℕ} {f : ZMod P → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (h x : ZMod P) : ‖diffOp h f x‖ ≤ 1 := by
  unfold diffOp
  rw [norm_mul, starRingEnd_apply, norm_star]
  nlinarith [hf x, hf (x + h), norm_nonneg (f x), norm_nonneg (f (x + h))]

lemma sum_dft_diffOp_sq_le_one {P : ℕ} [NeZero P] {f : ZMod P → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (h : ZMod P) : ∑ ξ : ZMod P, ‖dft P (diffOp h f) ξ‖ ^ 2 ≤ 1 := by
  have hP : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  rw [parseval]
  calc (P : ℝ)⁻¹ * ∑ x : ZMod P, ‖diffOp h f x‖ ^ 2
      ≤ (P : ℝ)⁻¹ * ∑ _x : ZMod P, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (inv_nonneg.mpr hP.le)
        nlinarith [norm_diffOp_le_one hf h x, norm_nonneg (diffOp h f x)]
    _ = 1 := by simp [ZMod.card P, inv_mul_cancel₀ hP.ne']

lemma norm_dft_diffOp_sq_le_one {P : ℕ} [NeZero P] {f : ZMod P → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (h ξ : ZMod P) : ‖dft P (diffOp h f) ξ‖ ^ 2 ≤ 1 :=
  (Finset.single_le_sum (f := fun η => ‖dft P (diffOp h f) η‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ ξ)).trans (sum_dft_diffOp_sq_le_one hf h)

lemma u3NormPow8_le_one {P : ℕ} [NeZero P] {f : ZMod P → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    u3NormPow8 f ≤ 1 := by
  have hP : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  rw [u3NormPow8_eq_avg_u2]
  calc (P : ℝ)⁻¹ * ∑ h : ZMod P, u2NormPow4 (diffOp h f)
      ≤ (P : ℝ)⁻¹ * ∑ _h : ZMod P, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) (inv_nonneg.mpr hP.le)
        rw [u2NormPow4_eq_sum_dft_pow4]
        calc ∑ ξ : ZMod P, ‖dft P (diffOp h f) ξ‖ ^ 4
            ≤ ∑ ξ : ZMod P, ‖dft P (diffOp h f) ξ‖ ^ 2 := Finset.sum_le_sum fun ξ _ => by
              nlinarith [norm_dft_diffOp_sq_le_one hf h ξ, sq_nonneg ‖dft P (diffOp h f) ξ‖]
          _ ≤ 1 := sum_dft_diffOp_sq_le_one hf h
    _ = 1 := by simp [ZMod.card P, inv_mul_cancel₀ hP.ne']

private lemma dft_diffOp_norm_sq_expand {P : ℕ} [NeZero P] (f : ZMod P → ℂ)
    (h ξ : ZMod P) :
    ((‖dft P (diffOp h f) ξ‖ ^ 2 : ℝ) : ℂ) =
      (P : ℂ)⁻¹ ^ 2 * ∑ x : ZMod P, ∑ z : ZMod P,
        (f x * starRingEnd ℂ (f (x + z))) *
          (starRingEnd ℂ (f (x + h)) * f (x + z + h) * eP P (ξ * z)) := by
  rw [norm_sq_cast_eq_mul_star, star_dft, dft]
  have h1 :
      ((P : ℂ)⁻¹ * ∑ x : ZMod P, diffOp h f x * eP P (-ξ * x)) *
      ((P : ℂ)⁻¹ * ∑ y : ZMod P, starRingEnd ℂ (diffOp h f y) * eP P (ξ * y)) =
      (P : ℂ)⁻¹ ^ 2 * ∑ x : ZMod P, ∑ y : ZMod P,
        diffOp h f x * starRingEnd ℂ (diffOp h f y) * eP P (ξ * (y - x)) := by
    have hfac :
        ((P : ℂ)⁻¹ * ∑ x : ZMod P, diffOp h f x * eP P (-ξ * x)) *
        ((P : ℂ)⁻¹ * ∑ y : ZMod P, starRingEnd ℂ (diffOp h f y) * eP P (ξ * y)) =
        (P : ℂ)⁻¹ ^ 2 * ((∑ x : ZMod P, diffOp h f x * eP P (-ξ * x)) *
          (∑ y : ZMod P, starRingEnd ℂ (diffOp h f y) * eP P (ξ * y))) := by ring
    rw [hfac]
    refine congrArg ((P : ℂ)⁻¹ ^ 2 * ·) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have he : eP P (-ξ * x) * eP P (ξ * y) = eP P (ξ * (y - x)) := by
      rw [← eP_add]; exact congrArg (eP P) (by ring)
    linear_combination diffOp h f x * starRingEnd ℂ (diffOp h f y) * he
  rw [h1]
  refine congrArg ((P : ℂ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [← sum_add_right_zmod (fun y =>
    diffOp h f x * starRingEnd ℂ (diffOp h f y) * eP P (ξ * (y - x))) x]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold diffOp
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [show z + x = x + z by ring, show x + z - x = z by ring]
  ring

private lemma sum_inner_norm_sq_eq_double_dft {P : ℕ} [NeZero P] (f : ZMod P → ℂ)
    (H : Finset (ZMod P)) (ξ : ZMod P → ZMod P) :
    (P : ℝ)⁻¹ ^ 2 * ∑ x : ZMod P, ∑ z : ZMod P,
        ‖∑ h ∈ H, starRingEnd ℂ (f (x + h)) * f (x + z + h) * eP P (ξ h * z)‖ ^ 2 =
      ∑ h₁ ∈ H, ∑ h₂ ∈ H, ‖dft P (diffOp (h₂ - h₁) f) (ξ h₂ - ξ h₁)‖ ^ 2 := by
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  apply Complex.ofReal_inj.mp
  push_cast
  simp_rw [← Complex.ofReal_pow]
  have hterm : ∀ x z : ZMod P,
      ((‖∑ h ∈ H, starRingEnd ℂ (f (x + h)) * f (x + z + h) * eP P (ξ h * z)‖ ^ 2 : ℝ) : ℂ) =
      ∑ h₁ ∈ H, ∑ h₂ ∈ H,
        (starRingEnd ℂ (f (x + h₁)) * f (x + h₂) * eP P (-(ξ h₁ - ξ h₂) * x)) *
          (f (x + z + h₁) * starRingEnd ℂ (f (x + z + h₂)) * eP P ((ξ h₁ - ξ h₂) * (x + z))) := by
    intro x z
    rw [norm_sq_cast_eq_mul_star, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, star_eP]
    have he : eP P (ξ h₁ * z) * eP P (-(ξ h₂ * z)) =
        eP P (-(ξ h₁ - ξ h₂) * x) * eP P ((ξ h₁ - ξ h₂) * (x + z)) := by
      rw [← eP_add, ← eP_add]; exact congrArg (eP P) (by ring)
    linear_combination starRingEnd ℂ (f (x + h₁)) * f (x + h₂) *
      f (x + z + h₁) * starRingEnd ℂ (f (x + z + h₂)) * he
  have hswap :
      ∑ x : ZMod P, ∑ z : ZMod P,
        ((‖∑ h ∈ H, starRingEnd ℂ (f (x + h)) * f (x + z + h) * eP P (ξ h * z)‖ ^ 2 : ℝ) : ℂ) =
      ∑ h₁ ∈ H, ∑ h₂ ∈ H,
        (∑ u : ZMod P, starRingEnd ℂ (f (u + h₁)) * f (u + h₂) * eP P (-(ξ h₁ - ξ h₂) * u)) *
          (∑ v : ZMod P, f (v + h₁) * starRingEnd ℂ (f (v + h₂)) * eP P ((ξ h₁ - ξ h₂) * v)) := by
    simp_rw [hterm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext z
      rw [Finset.sum_comm]
      arg 2; ext h₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    have hinner :
        ∑ z : ZMod P, f (x + z + h₁) * starRingEnd ℂ (f (x + z + h₂)) *
          eP P ((ξ h₁ - ξ h₂) * (x + z)) =
        ∑ v : ZMod P, f (v + h₁) * starRingEnd ℂ (f (v + h₂)) *
          eP P ((ξ h₁ - ξ h₂) * v) := by
      rw [← sum_add_right_zmod (fun v =>
        f (v + h₁) * starRingEnd ℂ (f (v + h₂)) * eP P ((ξ h₁ - ξ h₂) * v)) x]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [show z + x = x + z by ring]
    rw [hinner]
  have hsingle : ∀ h₁ h₂ : ZMod P,
      (P : ℂ)⁻¹ ^ 2 *
        ((∑ u : ZMod P, starRingEnd ℂ (f (u + h₁)) * f (u + h₂) * eP P (-(ξ h₁ - ξ h₂) * u)) *
          (∑ v : ZMod P, f (v + h₁) * starRingEnd ℂ (f (v + h₂)) * eP P ((ξ h₁ - ξ h₂) * v))) =
      ((‖dft P (diffOp (h₂ - h₁) f) (ξ h₂ - ξ h₁)‖ ^ 2 : ℝ) : ℂ) := by
    intro h₁ h₂
    have hshift :
        (P : ℂ)⁻¹ * ∑ v : ZMod P, f (v + h₁) * starRingEnd ℂ (f (v + h₂)) *
          eP P ((ξ h₁ - ξ h₂) * v) =
        eP P ((ξ h₂ - ξ h₁) * h₁) * dft P (diffOp (h₂ - h₁) f) (ξ h₂ - ξ h₁) := by
      unfold dft diffOp
      rw [← mul_assoc, mul_comm (eP P _), mul_assoc]
      refine congrArg ((P : ℂ)⁻¹ * ·) ?_
      rw [Finset.mul_sum]
      rw [← sum_add_right_zmod (fun w =>
        eP P ((ξ h₂ - ξ h₁) * h₁) * (f w * starRingEnd ℂ (f (w + (h₂ - h₁))) *
          eP P (-(ξ h₂ - ξ h₁) * w))) h₁]
      refine Finset.sum_congr rfl fun v _ => ?_
      have he : eP P ((ξ h₂ - ξ h₁) * h₁) * eP P (-(ξ h₂ - ξ h₁) * (v + h₁)) =
          eP P ((ξ h₁ - ξ h₂) * v) := by
        rw [← eP_add]; exact congrArg (eP P) (by ring)
      rw [show v + h₁ + (h₂ - h₁) = v + h₂ by ring]
      linear_combination f (v + h₁) * starRingEnd ℂ (f (v + h₂)) * he.symm
    have hconj :
        (P : ℂ)⁻¹ * ∑ u : ZMod P, starRingEnd ℂ (f (u + h₁)) * f (u + h₂) *
          eP P (-(ξ h₁ - ξ h₂) * u) =
        starRingEnd ℂ ((P : ℂ)⁻¹ * ∑ v : ZMod P, f (v + h₁) * starRingEnd ℂ (f (v + h₂)) *
          eP P ((ξ h₁ - ξ h₂) * v)) := by
      rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum]
      refine congrArg ((P : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun u _ => ?_)
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, star_eP]
      rw [show -((ξ h₁ - ξ h₂) * u) = -(ξ h₁ - ξ h₂) * u by ring]
    have hfac :
        (P : ℂ)⁻¹ ^ 2 *
          ((∑ u : ZMod P, starRingEnd ℂ (f (u + h₁)) * f (u + h₂) * eP P (-(ξ h₁ - ξ h₂) * u)) *
            (∑ v : ZMod P, f (v + h₁) * starRingEnd ℂ (f (v + h₂)) * eP P ((ξ h₁ - ξ h₂) * v))) =
        ((P : ℂ)⁻¹ * ∑ u : ZMod P, starRingEnd ℂ (f (u + h₁)) * f (u + h₂) *
          eP P (-(ξ h₁ - ξ h₂) * u)) *
        ((P : ℂ)⁻¹ * ∑ v : ZMod P, f (v + h₁) * starRingEnd ℂ (f (v + h₂)) *
          eP P ((ξ h₁ - ξ h₂) * v)) := by ring
    rw [hfac, hconj, hshift, map_mul, star_eP, norm_sq_cast_eq_mul_star]
    have h1 : eP P (-((ξ h₂ - ξ h₁) * h₁)) * eP P ((ξ h₂ - ξ h₁) * h₁) = 1 := by
      rw [← eP_add, neg_add_cancel, eP_zero]
    linear_combination starRingEnd ℂ (dft P (diffOp (h₂ - h₁) f) (ξ h₂ - ξ h₁)) *
      dft P (diffOp (h₂ - h₁) f) (ξ h₂ - ξ h₁) * h1
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  exact hsingle h₁ h₂

lemma avg_dft_sq_le_double_sum {P : ℕ} [NeZero P] {f : ZMod P → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (H : Finset (ZMod P)) (ξ : ZMod P → ZMod P) :
    ((P : ℝ)⁻¹ * ∑ h ∈ H, ‖dft P (diffOp h f) (ξ h)‖ ^ 2) ^ 2 ≤
      (P : ℝ)⁻¹ ^ 2 * ∑ h₁ ∈ H, ∑ h₂ ∈ H,
        ‖dft P (diffOp (h₂ - h₁) f) (ξ h₂ - ξ h₁)‖ ^ 2 := by
  have hP : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  set S : ℝ := (P : ℝ)⁻¹ * ∑ h ∈ H, ‖dft P (diffOp h f) (ξ h)‖ ^ 2
  have hS_nonneg : 0 ≤ S :=
    mul_nonneg (inv_nonneg.mpr hP.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let inner : ZMod P → ZMod P → ℂ := fun x z =>
    ∑ h ∈ H, starRingEnd ℂ (f (x + h)) * f (x + z + h) * eP P (ξ h * z)
  have hSC : (S : ℂ) =
      (P : ℂ)⁻¹ ^ 3 * ∑ x : ZMod P, ∑ z : ZMod P,
        (f x * starRingEnd ℂ (f (x + z))) * inner x z := by
    dsimp only [S]
    push_cast
    simp_rw [← Complex.ofReal_pow, dft_diffOp_norm_sq_expand]
    rw [← Finset.mul_sum, ← mul_assoc, show (P : ℂ)⁻¹ * (P : ℂ)⁻¹ ^ 2 = (P : ℂ)⁻¹ ^ 3 by ring]
    refine congrArg ((P : ℂ)⁻¹ ^ 3 * ·) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
  have hS_le : S ≤ (P : ℝ)⁻¹ ^ 3 * ∑ p ∈ (Finset.univ : Finset (ZMod P × ZMod P)),
      ‖inner p.1 p.2‖ := by
    have h1 : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS_nonneg]
    rw [h1, hSC, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr hP.le) 3)
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun z _ => ?_))
    rw [norm_mul, norm_mul, starRingEnd_apply, norm_star]
    have hfxz : ‖f x‖ * ‖f (x + z)‖ ≤ 1 := by
      nlinarith [hf x, hf (x + z), norm_nonneg (f x), norm_nonneg (f (x + z))]
    exact mul_le_of_le_one_left (norm_nonneg _) hfxz
  have hcs :
      (∑ p ∈ (Finset.univ : Finset (ZMod P × ZMod P)), ‖inner p.1 p.2‖) ^ 2 ≤
        ((P : ℝ) ^ 2) * ∑ p ∈ (Finset.univ : Finset (ZMod P × ZMod P)), ‖inner p.1 p.2‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod P × ZMod P))
      (fun _ => (1 : ℝ)) (fun p => ‖inner p.1 p.2‖)
    simpa [ZMod.card P, sq] using h
  have hS2 : S ^ 2 ≤ (P : ℝ)⁻¹ ^ 4 * ∑ x : ZMod P, ∑ z : ZMod P, ‖inner x z‖ ^ 2 := by
    calc S ^ 2
        ≤ ((P : ℝ)⁻¹ ^ 3 * ∑ p ∈ (Finset.univ : Finset (ZMod P × ZMod P)), ‖inner p.1 p.2‖) ^ 2 :=
          pow_le_pow_left₀ hS_nonneg hS_le 2
      _ = (P : ℝ)⁻¹ ^ 6 * (∑ p ∈ (Finset.univ : Finset (ZMod P × ZMod P)), ‖inner p.1 p.2‖) ^ 2 := by ring
      _ ≤ (P : ℝ)⁻¹ ^ 6 * (((P : ℝ) ^ 2) *
            ∑ p ∈ (Finset.univ : Finset (ZMod P × ZMod P)), ‖inner p.1 p.2‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (P : ℝ)⁻¹ ^ 4 * ∑ x : ZMod P, ∑ z : ZMod P, ‖inner x z‖ ^ 2 := by
          rw [← Finset.univ_product_univ, Finset.sum_product, ← mul_assoc]
          congr 1; field_simp [hP.ne']
  calc S ^ 2 ≤ (P : ℝ)⁻¹ ^ 2 * ((P : ℝ)⁻¹ ^ 2 * ∑ x : ZMod P, ∑ z : ZMod P, ‖inner x z‖ ^ 2) := by
        rw [← mul_assoc, show (P : ℝ)⁻¹ ^ 2 * (P : ℝ)⁻¹ ^ 2 = (P : ℝ)⁻¹ ^ 4 by ring]; exact hS2
    _ = (P : ℝ)⁻¹ ^ 2 * ∑ h₁ ∈ H, ∑ h₂ ∈ H,
          ‖dft P (diffOp (h₂ - h₁) f) (ξ h₂ - ξ h₁)‖ ^ 2 := by
        rw [sum_inner_norm_sq_eq_double_dft]

private lemma sum_diff_fiber_sq_eq_graphAddEnergy {P : ℕ} [NeZero P] (H : Finset (ZMod P))
    (ξ : ZMod P → ZMod P) :
    ∑ p : ZMod P × ZMod P,
        (((H ×ˢ H).filter fun q => q.2 - q.1 = p.1 ∧ ξ q.2 - ξ q.1 = p.2).card : ℝ) ^ 2 =
      (graphAddEnergy H ξ : ℝ) := by
  classical
  let φ : ZMod P × ZMod P → ZMod P × ZMod P := fun q => (q.2 - q.1, ξ q.2 - ξ q.1)
  have hnat :
      ∑ p : ZMod P × ZMod P, (((H ×ˢ H).filter fun q => φ q = p).card) ^ 2 =
      graphAddEnergy H ξ := by
    have hsq : ∀ p : ZMod P × ZMod P,
        (((H ×ˢ H).filter fun q => φ q = p).card) ^ 2 =
        ((((H ×ˢ H) ×ˢ (H ×ˢ H)).filter fun r => φ r.1 = p ∧ φ r.2 = p).card) := fun p => by
      rw [sq, ← Finset.card_product]
      congr 1; ext r; simp [Finset.mem_product, Finset.mem_filter, and_assoc, and_left_comm]
    simp_rw [hsq]
    have hfib :
        ∑ p : ZMod P × ZMod P,
          (((H ×ˢ H) ×ˢ (H ×ˢ H)).filter fun r => φ r.1 = p ∧ φ r.2 = p).card =
        (((H ×ˢ H) ×ˢ (H ×ˢ H)).filter fun r => φ r.1 = φ r.2).card := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := ((H ×ˢ H) ×ˢ (H ×ˢ H)).filter fun r => φ r.1 = φ r.2)
        (t := (Finset.univ : Finset (ZMod P × ZMod P))) (f := fun r => φ r.1)
        (fun _ _ => Finset.mem_univ _)
      rw [hpart]
      refine Finset.sum_congr rfl fun p _ => congrArg Finset.card ?_
      ext r; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hr, h1, h2⟩; exact ⟨⟨hr, h1.trans h2.symm⟩, h1⟩
      · rintro ⟨⟨hr, heq⟩, h1⟩; exact ⟨hr, h1, heq.symm.trans h1⟩
    rw [hfib]
    unfold graphAddEnergy
    refine Finset.card_nbij (fun r => ((r.1.1, r.2.2), (r.1.2, r.2.1))) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq, φ] at hr ⊢
      refine ⟨⟨⟨hr.1.1.1, hr.1.2.2⟩, ⟨hr.1.1.2, hr.1.2.1⟩⟩, ?_, ?_⟩
      · linear_combination hr.2.1.symm
      · linear_combination hr.2.2.symm
    · intro r₁ _ r₂ _ h
      rcases r₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
      rcases r₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
    · intro s hs
      refine ⟨((s.1.1, s.2.1), (s.2.2, s.1.2)), ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq, φ] at hs ⊢
      refine ⟨⟨⟨hs.1.1.1, hs.1.2.1⟩, ⟨hs.1.2.2, hs.1.1.2⟩⟩, ?_, ?_⟩
      · linear_combination hs.2.1.symm
      · linear_combination hs.2.2.symm
  have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
  push_cast at hcast
  rw [← hcast]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 2

/-- Step 1 of the U3 inverse theorem: large U3 norm yields a dense set `H ⊆ ZMod P`
and frequency map `ξ : ZMod P → ZMod P` with large Fourier coefficients on `Δ_h f`
and large additive energy of the graph `{(h, ξ h) : h ∈ H}`. -/
theorem u3_inverse_energy_step {P : ℕ} [NeZero P] {δ : ℝ} (hδ : 0 < δ)
    (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hu3 : δ ^ 8 ≤ u3NormPow8 f) :
    ∃ (H : Finset (ZMod P)) (ξ : ZMod P → ZMod P),
      (δ ^ 8 / 2) * (P : ℝ) ≤ (H.card : ℝ) ∧
      (∀ h ∈ H, δ ^ 8 / 2 ≤ ‖dft P (diffOp h f) (ξ h)‖ ^ 2) ∧
      (δ ^ 32 / 16) * (P : ℝ) ^ 3 ≤ (graphAddEnergy H ξ : ℝ) := by
  classical
  have hP : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hmax_ex : ∀ h : ZMod P, ∃ η : ZMod P, ∀ ζ : ZMod P,
      ‖dft P (diffOp h f) ζ‖ ^ 2 ≤ ‖dft P (diffOp h f) η‖ ^ 2 := fun h => by
    obtain ⟨η, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod P))
      (fun ζ => ‖dft P (diffOp h f) ζ‖ ^ 2) ⟨0, Finset.mem_univ 0⟩
    exact ⟨η, fun ζ => hmax ζ (Finset.mem_univ ζ)⟩
  choose ξ hξ_max using hmax_ex
  have hu2_le : ∀ h : ZMod P, u2NormPow4 (diffOp h f) ≤ ‖dft P (diffOp h f) (ξ h)‖ ^ 2 := fun h => by
    rw [u2NormPow4_eq_sum_dft_pow4]
    calc ∑ ζ : ZMod P, ‖dft P (diffOp h f) ζ‖ ^ 4
        = ∑ ζ : ZMod P, ‖dft P (diffOp h f) ζ‖ ^ 2 * ‖dft P (diffOp h f) ζ‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ζ : ZMod P, ‖dft P (diffOp h f) (ξ h)‖ ^ 2 * ‖dft P (diffOp h f) ζ‖ ^ 2 :=
          Finset.sum_le_sum fun ζ _ => mul_le_mul_of_nonneg_right (hξ_max h ζ) (sq_nonneg _)
      _ = ‖dft P (diffOp h f) (ξ h)‖ ^ 2 * ∑ ζ : ZMod P, ‖dft P (diffOp h f) ζ‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ ‖dft P (diffOp h f) (ξ h)‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (sum_dft_diffOp_sq_le_one hf h) (sq_nonneg _)
      _ = ‖dft P (diffOp h f) (ξ h)‖ ^ 2 := mul_one _
  set H : Finset (ZMod P) := Finset.univ.filter fun h =>
    δ ^ 8 / 2 ≤ ‖dft P (diffOp h f) (ξ h)‖ ^ 2
  set S : ℝ := (P : ℝ)⁻¹ * ∑ h ∈ H, ‖dft P (diffOp h f) (ξ h)‖ ^ 2
  have hS_ge : δ ^ 8 / 2 ≤ S := by
    have htot : δ ^ 8 ≤ (P : ℝ)⁻¹ * ∑ h : ZMod P, ‖dft P (diffOp h f) (ξ h)‖ ^ 2 := by
      calc δ ^ 8 ≤ u3NormPow8 f := hu3
        _ = (P : ℝ)⁻¹ * ∑ h : ZMod P, u2NormPow4 (diffOp h f) := u3NormPow8_eq_avg_u2 f
        _ ≤ (P : ℝ)⁻¹ * ∑ h : ZMod P, ‖dft P (diffOp h f) (ξ h)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hu2_le h) (inv_nonneg.mpr hP.le)
    have hsplit : ∑ h : ZMod P, ‖dft P (diffOp h f) (ξ h)‖ ^ 2 =
        (∑ h ∈ H, ‖dft P (diffOp h f) (ξ h)‖ ^ 2) +
        (∑ h ∈ Finset.univ.filter (fun h => ¬ δ ^ 8 / 2 ≤ ‖dft P (diffOp h f) (ξ h)‖ ^ 2),
          ‖dft P (diffOp h f) (ξ h)‖ ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    have htail :
        (P : ℝ)⁻¹ * ∑ h ∈ Finset.univ.filter
            (fun h => ¬ δ ^ 8 / 2 ≤ ‖dft P (diffOp h f) (ξ h)‖ ^ 2),
          ‖dft P (diffOp h f) (ξ h)‖ ^ 2 ≤ δ ^ 8 / 2 := by
      calc (P : ℝ)⁻¹ * ∑ h ∈ Finset.univ.filter
              (fun h => ¬ δ ^ 8 / 2 ≤ ‖dft P (diffOp h f) (ξ h)‖ ^ 2),
            ‖dft P (diffOp h f) (ξ h)‖ ^ 2
          ≤ (P : ℝ)⁻¹ * ∑ _h ∈ Finset.univ.filter
              (fun h => ¬ δ ^ 8 / 2 ≤ ‖dft P (diffOp h f) (ξ h)‖ ^ 2), (δ ^ 8 / 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh => ?_) (inv_nonneg.mpr hP.le)
            exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hh).2)
        _ ≤ (P : ℝ)⁻¹ * ∑ _h : ZMod P, (δ ^ 8 / 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ => by positivity) (inv_nonneg.mpr hP.le)
        _ = δ ^ 8 / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, ZMod.card P, nsmul_eq_mul]
            field_simp [hP.ne']
    rw [hsplit, mul_add] at htot
    dsimp only [S]; linarith
  have hH_card : (δ ^ 8 / 2) * (P : ℝ) ≤ (H.card : ℝ) := by
    have hS_le_card : S ≤ (P : ℝ)⁻¹ * (H.card : ℝ) := by
      dsimp only [S]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hP.le)
      calc ∑ h ∈ H, ‖dft P (diffOp h f) (ξ h)‖ ^ 2
          ≤ ∑ _h ∈ H, (1 : ℝ) := Finset.sum_le_sum fun h _ => norm_dft_diffOp_sq_le_one hf h (ξ h)
        _ = (H.card : ℝ) := by simp
    have h1 : δ ^ 8 / 2 ≤ (P : ℝ)⁻¹ * (H.card : ℝ) := hS_ge.trans hS_le_card
    have h2 := mul_le_mul_of_nonneg_right h1 hP.le
    rwa [mul_comm (P : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hP.ne', mul_one] at h2
  refine ⟨H, ξ, hH_card, fun h hh => (Finset.mem_filter.mp hh).2, ?_⟩
  let r : ZMod P × ZMod P → ℝ := fun p =>
    (((H ×ˢ H).filter fun q => q.2 - q.1 = p.1 ∧ ξ q.2 - ξ q.1 = p.2).card : ℝ)
  have hgroup :
      ∑ h₁ ∈ H, ∑ h₂ ∈ H, ‖dft P (diffOp (h₂ - h₁) f) (ξ h₂ - ξ h₁)‖ ^ 2 =
      ∑ p : ZMod P × ZMod P, r p * ‖dft P (diffOp p.1 f) p.2‖ ^ 2 := by
    rw [← Finset.sum_product']
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := H ×ˢ H) (t := (Finset.univ : Finset (ZMod P × ZMod P)))
      (g := fun q : ZMod P × ZMod P => (q.2 - q.1, ξ q.2 - ξ q.1))
      (f := fun q : ZMod P × ZMod P => ‖dft P (diffOp (q.2 - q.1) f) (ξ q.2 - ξ q.1)‖ ^ 2)
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hcongr :
        ∑ q ∈ (H ×ˢ H).filter (fun q => (q.2 - q.1, ξ q.2 - ξ q.1) = p),
          ‖dft P (diffOp (q.2 - q.1) f) (ξ q.2 - ξ q.1)‖ ^ 2 =
        ∑ _q ∈ (H ×ˢ H).filter (fun q => q.2 - q.1 = p.1 ∧ ξ q.2 - ξ q.1 = p.2),
          ‖dft P (diffOp p.1 f) p.2‖ ^ 2 := by
      refine Finset.sum_congr (by ext q; simp [Prod.ext_iff]) fun q hq => ?_
      have hqp := (Finset.mem_filter.mp hq).2
      rw [hqp.1, hqp.2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hstep_sq : S ^ 2 ≤ (P : ℝ)⁻¹ ^ 2 * ∑ p : ZMod P × ZMod P,
      r p * ‖dft P (diffOp p.1 f) p.2‖ ^ 2 := by
    rw [← hgroup]
    exact avg_dft_sq_le_double_sum hf H ξ
  have hcs2 :
      (∑ p : ZMod P × ZMod P, r p * ‖dft P (diffOp p.1 f) p.2‖ ^ 2) ^ 2 ≤
        (∑ p : ZMod P × ZMod P, r p ^ 2) *
          (∑ p : ZMod P × ZMod P, (‖dft P (diffOp p.1 f) p.2‖ ^ 2) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ r (fun p => ‖dft P (diffOp p.1 f) p.2‖ ^ 2)
  have hpow4_sum :
      ∑ p : ZMod P × ZMod P, (‖dft P (diffOp p.1 f) p.2‖ ^ 2) ^ 2 ≤ (P : ℝ) := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    calc ∑ k : ZMod P, ∑ η : ZMod P, (‖dft P (diffOp k f) η‖ ^ 2) ^ 2
        ≤ ∑ k : ZMod P, ∑ η : ZMod P, ‖dft P (diffOp k f) η‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun η _ => ?_
          nlinarith [norm_dft_diffOp_sq_le_one hf k η, sq_nonneg ‖dft P (diffOp k f) η‖]
      _ ≤ ∑ _k : ZMod P, (1 : ℝ) := Finset.sum_le_sum fun k _ => sum_dft_diffOp_sq_le_one hf k
      _ = (P : ℝ) := by simp [ZMod.card P]
  have hr_sq : ∑ p : ZMod P × ZMod P, r p ^ 2 = (graphAddEnergy H ξ : ℝ) :=
    sum_diff_fiber_sq_eq_graphAddEnergy H ξ
  have hS4 : S ^ 4 ≤ (P : ℝ)⁻¹ ^ 3 * (graphAddEnergy H ξ : ℝ) := by
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ ((P : ℝ)⁻¹ ^ 2 * ∑ p : ZMod P × ZMod P, r p * ‖dft P (diffOp p.1 f) p.2‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg S) hstep_sq 2
      _ = (P : ℝ)⁻¹ ^ 4 * (∑ p : ZMod P × ZMod P, r p * ‖dft P (diffOp p.1 f) p.2‖ ^ 2) ^ 2 := by ring
      _ ≤ (P : ℝ)⁻¹ ^ 4 * ((graphAddEnergy H ξ : ℝ) * (P : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (∑ p : ZMod P × ZMod P, r p * ‖dft P (diffOp p.1 f) p.2‖ ^ 2) ^ 2
              ≤ (graphAddEnergy H ξ : ℝ) *
                  (∑ p : ZMod P × ZMod P, (‖dft P (diffOp p.1 f) p.2‖ ^ 2) ^ 2) := by
                rwa [hr_sq] at hcs2
            _ ≤ (graphAddEnergy H ξ : ℝ) * (P : ℝ) :=
                mul_le_mul_of_nonneg_left hpow4_sum (Nat.cast_nonneg _)
      _ = (P : ℝ)⁻¹ ^ 3 * (graphAddEnergy H ξ : ℝ) := by field_simp [hP.ne']
  have hδ4 : δ ^ 32 / 16 ≤ S ^ 4 := by
    calc δ ^ 32 / 16 = (δ ^ 8 / 2) ^ 4 := by ring
      _ ≤ S ^ 4 := pow_le_pow_left₀ (by positivity) hS_ge 4
  have hfin := mul_le_mul_of_nonneg_right (hδ4.trans hS4) (pow_nonneg hP.le 3)
  have hcancel : (P : ℝ)⁻¹ ^ 3 * (graphAddEnergy H ξ : ℝ) * (P : ℝ) ^ 3 =
      (graphAddEnergy H ξ : ℝ) := by field_simp [hP.ne']
  rwa [hcancel] at hfin

end

end MrtTt2018
