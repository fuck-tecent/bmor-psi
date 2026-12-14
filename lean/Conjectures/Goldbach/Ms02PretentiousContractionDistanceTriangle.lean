import Mathlib

namespace DiskDistanceMS

def defect (a b : ℂ) := 1 - (a * star b).re

theorem flip (a b : ℂ) : defect a b = defect b a := by
  simp [defect, Complex.mul_re, mul_comm]

theorem chord (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a - b‖ ^ 2 ≤ 2 * defect a b := by
  have ha' : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hb' : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    defect, Complex.mul_re, Complex.star_def, Complex.conj_im, Complex.conj_re] at *
  nlinarith

theorem three (a b c : ℂ) (hb : ‖b‖ ≤ 1) :
    defect a c ≤ defect a b + defect b c + ‖a - b‖ * ‖b - c‖ := by
  have h := Complex.re_le_norm ((a - b) * star (b - c))
  rw [norm_mul, norm_star] at h
  have hb' : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    defect, Complex.mul_re, Complex.star_def, Complex.conj_im, Complex.conj_re] at *
  nlinarith

end DiskDistanceMS

namespace DiskDistanceMS

noncomputable def mass (S : Finset ℕ) (u v : ℕ → ℂ) := ∑ p ∈ S, defect (u p) (v p) / p

noncomputable def step (u v : ℕ → ℂ) (p : ℕ) := ‖u p - v p‖ / Real.sqrt p

theorem bound (S : Finset ℕ) (u v : ℕ → ℂ)
    (h : ∀ p ∈ S, ‖u p‖ ≤ 1 ∧ ‖v p‖ ≤ 1) :
    (∑ p ∈ S, step u v p ^ 2) ≤ 2 * mass S u v := by
  unfold mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [step, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (chord _ _ (h p hp).1 (h p hp).2) (Nat.cast_nonneg _)

theorem weighted (S : Finset ℕ) (u v w : ℕ → ℂ)
    (h : ∀ p ∈ S, ‖v p‖ ≤ 1) :
    mass S u w ≤ mass S u v + mass S v w +
      Real.sqrt (∑ p ∈ S, step u v p ^ 2) * Real.sqrt (∑ p ∈ S, step v w p ^ 2) := by
  refine le_trans ?_ (add_le_add_right (Real.sum_mul_le_sqrt_mul_sqrt S (step u v) (step v w)) _)
  unfold mass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [step, step, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _),
    ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (three _ _ _ (h p hp)) (Nat.cast_nonneg _)

end DiskDistanceMS

theorem Conjectures.Goldbach.Ms02PretentiousContractionDistanceTriangle : (letI := Classical.propDecidable;
∀ (S : Finset ℕ) (u v w : ℕ → ℂ),
  (∀ p ∈ S, 1 ≤ p) →
  (∀ p ∈ S, ‖u p‖ ≤ 1 ∧ ‖v p‖ ≤ 1 ∧ ‖w p‖ ≤ 1) →
  let D_sq : (ℕ → ℂ) → (ℕ → ℂ) → ℝ := fun a b =>
    S.sum (fun p => (1 - (a p * star (b p)).re) / (p : ℝ))
  0 ≤ D_sq u v ∧
  D_sq u v = D_sq v u ∧
  Real.sqrt (D_sq u w) ≤ Real.sqrt (D_sq u v) + Real.sqrt (D_sq v w) ∧
  D_sq u w ≤ 2 * D_sq u v + 2 * D_sq v w) := by
  intro S u v w _ h
  let D := DiskDistanceMS.mass S
  have ha := DiskDistanceMS.bound S u v fun p hp => ⟨(h p hp).1, (h p hp).2.1⟩
  have hb := DiskDistanceMS.bound S v w fun p hp => (h p hp).2
  have hx : 0 ≤ D u v := by
    have := (Finset.sum_nonneg fun p (_ : p ∈ S) =>
      sq_nonneg (DiskDistanceMS.step u v p)).trans ha
    unfold D
    linarith
  have hy : 0 ≤ D v w := by
    have := (Finset.sum_nonneg fun p (_ : p ∈ S) =>
      sq_nonneg (DiskDistanceMS.step v w p)).trans hb
    unfold D
    linarith
  have hz : D u w ≤ D u v + D v w + Real.sqrt (2 * D u v) * Real.sqrt (2 * D v w) :=
    (DiskDistanceMS.weighted S u v w fun p hp => (h p hp).2.1).trans
      (add_le_add_right (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) _)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hz
  refine ⟨hx, Finset.sum_congr rfl (fun p _ => congrArg (· / (p : ℝ))
    (DiskDistanceMS.flip (u p) (v p))), ?_, ?_⟩
  · change Real.sqrt (D u w) ≤ Real.sqrt (D u v) + Real.sqrt (D v w)
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]⟩
  · change D u w ≤ 2 * D u v + 2 * D v w
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
      sq_nonneg (Real.sqrt (D u v) - Real.sqrt (D v w))]
