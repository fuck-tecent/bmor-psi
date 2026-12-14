import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.MinorArcProjection

namespace Goldbach.IsolatedLoggap

open Finset MeasureTheory MinorArc
open scoped ComplexConjugate


def ternaryTuples (N : ℕ) (A₁ A₂ A₃ : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (A₁ ×ˢ (A₂ ×ˢ A₃)).filter (fun t => t.1 + t.2.1 + t.2.2 = N)

@[simp] theorem mem_ternaryTuples {N : ℕ} {A₁ A₂ A₃ : Finset ℕ}
    {t : ℕ × ℕ × ℕ} : t ∈ ternaryTuples N A₁ A₂ A₃ ↔
      t.1 ∈ A₁ ∧ t.2.1 ∈ A₂ ∧ t.2.2 ∈ A₃ ∧ t.1 + t.2.1 + t.2.2 = N := by
  simp [ternaryTuples, and_assoc]


def restrictedTernaryTuples {W : ℕ} (N : ℕ) (A₁ A₂ A₃ : Finset ℕ) (b₁ b₂ b₃ : ZMod W) :
    Finset (ℕ × ℕ × ℕ) :=
  ternaryTuples N (A₁.filter (fun n => (n : ZMod W) = b₁))
    (A₂.filter (fun n => (n : ZMod W) = b₂)) (A₃.filter (fun n => (n : ZMod W) = b₃))

@[simp] theorem mem_restrictedTernaryTuples {W N : ℕ} {A₁ A₂ A₃ : Finset ℕ}
    {b₁ b₂ b₃ : ZMod W} {t : ℕ × ℕ × ℕ} : t ∈ restrictedTernaryTuples N A₁ A₂ A₃ b₁ b₂ b₃ ↔
      t.1 ∈ A₁ ∧ (t.1 : ZMod W) = b₁ ∧ t.2.1 ∈ A₂ ∧ (t.2.1 : ZMod W) = b₂ ∧
        t.2.2 ∈ A₃ ∧ (t.2.2 : ZMod W) = b₃ ∧ t.1 + t.2.1 + t.2.2 = N := by
  simp [restrictedTernaryTuples, and_assoc]

private theorem phase_int (m : ℤ) : phase (m : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  push_cast
  ring

private theorem phase_intervalIntegral_int (m : ℤ) (a : ℝ) :
    (∫ α in a..a+1, phase ((m : ℝ) * α)) = if m = 0 then 1 else 0 := by
  have hp : Function.Periodic (fun α : ℝ => phase ((m : ℝ) * α)) 1 := by
    intro α
    simp only [mul_add, mul_one, phase_add, phase_int]
  have hshift := hp.intervalIntegral_add_eq a 0
  rw [hshift, zero_add]
  by_cases hm : m = 0
  · subst m
    simp [phase]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (α : ℝ) : phase ((m : ℝ) * α) = Complex.exp (c * (α : ℂ)) := by
    unfold phase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hm)
    (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]


theorem ternary_full_integral (N : ℕ) (A₁ A₂ A₃ : Finset ℕ) (f g w : ℕ → ℂ) (a : ℝ) :
    (∫ α in a..a+1, exponentialSum A₁ f α * exponentialSum A₂ g α *
        exponentialSum A₃ w α * phase (-(N : ℝ) * α)) =
      ∑ t ∈ ternaryTuples N A₁ A₂ A₃, f t.1 * g t.2.1 * w t.2.2 := by
  let U := A₁ ×ˢ (A₂ ×ˢ A₃)
  let mode (t : ℕ × ℕ × ℕ) : ℤ := (t.1 : ℤ) + t.2.1 + t.2.2 - N
  let term (t : ℕ × ℕ × ℕ) (α : ℝ) : ℂ :=
    (f t.1 * g t.2.1 * w t.2.2) * phase ((mode t : ℝ) * α)
  have hpoint (α : ℝ) : exponentialSum A₁ f α * exponentialSum A₂ g α *
      exponentialSum A₃ w α * phase (-(N : ℝ) * α) = ∑ t ∈ U, term t α := by
    rw [mul_assoc (exponentialSum A₁ f α)]
    simp only [exponentialSum, sum_mul_sum, U, sum_product]
    simp only [mul_sum, sum_mul]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun z _ => ?_
    dsimp [term, mode]
    have h : (((u : ℤ) + v + z - N : ℤ) : ℝ) * α =
        ((α * u + α * v) + α * z) + -(N : ℝ) * α := by push_cast; ring
    rw [h, phase_add, phase_add, phase_add]
    ring
  simp only [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun t _ => by
    apply Continuous.intervalIntegrable
    unfold term phase
    fun_prop)]
  simp only [ternaryTuples, ← show U = A₁ ×ˢ (A₂ ×ˢ A₃) by rfl, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  simp only [term, intervalIntegral.integral_const_mul, phase_intervalIntegral_int]
  have hzero : mode t = 0 ↔ t.1 + t.2.1 + t.2.2 = N := by dsimp [mode]; omega
  simp only [hzero, mul_ite, mul_one, mul_zero]


theorem restricted_ternary_full_integral {W : ℕ} (N : ℕ) (A₁ A₂ A₃ : Finset ℕ)
    (b₁ b₂ b₃ : ZMod W) (f g w : ℕ → ℂ) (a : ℝ) :
    (∫ α in a..a+1, restrictedSum b₁ A₁ f α * restrictedSum b₂ A₂ g α *
        restrictedSum b₃ A₃ w α * phase (-(N : ℝ) * α)) =
      ∑ t ∈ restrictedTernaryTuples N A₁ A₂ A₃ b₁ b₂ b₃, f t.1 * g t.2.1 * w t.2.2 := by
  simpa only [exponentialSum, restrictedSum, restrictedTernaryTuples, sum_filter] using
    ternary_full_integral N (A₁.filter (fun n => (n : ZMod W) = b₁))
      (A₂.filter (fun n => (n : ZMod W) = b₂)) (A₃.filter (fun n => (n : ZMod W) = b₃)) f g w a

theorem restricted_ternary_full_integral_re {W : ℕ} (N : ℕ) (A₁ A₂ A₃ : Finset ℕ)
    (b₁ b₂ b₃ : ZMod W) (f g w : ℕ → ℝ) (a : ℝ) :
    (∫ α in a..a+1, restrictedSum b₁ A₁ (fun n => (f n : ℂ)) α *
        restrictedSum b₂ A₂ (fun n => (g n : ℂ)) α * restrictedSum b₃ A₃ (fun n => (w n : ℂ)) α *
        phase (-(N : ℝ) * α)).re =
      ∑ t ∈ restrictedTernaryTuples N A₁ A₂ A₃ b₁ b₂ b₃, f t.1 * g t.2.1 * w t.2.2 := by
  rw [restricted_ternary_full_integral]
  simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem conj_phase (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring


theorem exponential_sum_integral_norm_sq (A : Finset ℕ) (f : ℕ → ℂ) (a : ℝ) :
    (∫ α in a..a+1, ‖exponentialSum A f α‖^2) = ∑ n ∈ A, ‖f n‖^2 := by
  let term (t : ℕ × ℕ) (α : ℝ) : ℂ :=
    f t.1 * conj (f t.2) * phase ((((t.1 : ℤ) - t.2 : ℤ) : ℝ) * α)
  have hpoint (α : ℝ) : exponentialSum A f α * conj (exponentialSum A f α) =
      ∑ t ∈ A ×ˢ A, term t α := by
    simp only [exponentialSum, map_sum, map_mul, conj_phase, sum_mul_sum, sum_product]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    dsimp [term]
    rw [show (((u : ℤ) - v : ℤ) : ℝ) * α = α * u + -(α * v) by push_cast; ring, phase_add]
    ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hpoint]
  rw [intervalIntegral.integral_finsetSum (fun t _ => by
    apply Continuous.intervalIntegrable
    unfold term phase
    fun_prop), sum_product, Complex.ofReal_sum]
  apply sum_congr rfl
  intro u hu
  simp only [term, intervalIntegral.integral_const_mul, phase_intervalIntegral_int,
    sub_eq_zero, Int.ofNat_inj, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single u]
  · simp [Complex.mul_conj]
  · intro v _ hv
    simp [Ne.symm hv]
  · exact fun h => (h hu).elim

theorem restricted_sum_integral_norm_sq {W : ℕ} (b : ZMod W) (A : Finset ℕ)
    (f : ℕ → ℂ) (a : ℝ) :
    (∫ α in a..a+1, ‖restrictedSum b A f α‖^2) =
      ∑ n ∈ A.filter (fun n : ℕ => (n : ZMod W) = b), ‖f n‖^2 := by
  simpa only [exponentialSum, restrictedSum, sum_filter] using
    exponential_sum_integral_norm_sq (A.filter (fun n => (n : ZMod W) = b)) f a

end Goldbach.IsolatedLoggap
