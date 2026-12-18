import Mathlib

open scoped BigOperators
open Finset
open MeasureTheory

namespace Y021Proof

lemma sin_int_two_pi (z : ℤ) : Real.sin ((z : ℝ) * (2 * Real.pi)) = 0 := by
  have h := Real.sin_add_int_mul_two_pi (0 : ℝ) z
  simpa using h

lemma int_cos_int (z : ℤ) (hz : z ≠ 0) :
    (∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (z : ℝ) * x)) = 0 := by
  let c : ℝ := 2 * Real.pi * (z : ℝ)
  have hc : c ≠ 0 := by
    dsimp [c]
    have hzr : (z : ℝ) ≠ 0 := by exact_mod_cast hz
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hzr
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.sin (c * t) / c) (Real.cos (c * x)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (c * t)) (Real.cos (c * x) * c) x :=
      (Real.hasDerivAt_sin (c * x)).comp x hlin
    have hdiv := hsin.div_const c
    convert hdiv using 1
    field_simp [hc]
  have hcont : Continuous (fun x : ℝ => Real.cos (c * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hint : IntervalIntegrable (fun x : ℝ => Real.cos (c * x)) MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Real.sin (c * t) / c)
    (fun x _ => hderiv x) hint
  have hsin0 : Real.sin (c * 1) = 0 := by
    dsimp [c]
    rw [show 2 * Real.pi * (z : ℝ) * 1 = (z : ℝ) * (2 * Real.pi) by ring]
    exact sin_int_two_pi z
  rw [h, hsin0]
  simp

lemma first_prop (B : ℕ) :
    ∀ k : Fin B,
      (∫ x in (0 : ℝ)..1,
        Real.sqrt 2 * Real.cos (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x)) = 0 := by
  classical
  intro k
  let z : ℤ := (((2 : ℕ) ^ (k : ℕ) : ℕ) : ℤ)
  have hz : z ≠ 0 := by
    dsimp [z]
    exact_mod_cast (pow_ne_zero (k : ℕ) (by norm_num : (2 : ℕ) ≠ 0))
  have h := int_cos_int z hz
  have harg : ∀ x : ℝ,
      2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x = 2 * Real.pi * (z : ℝ) * x := by
    intro x
    dsimp [z]
    push_cast
    ring
  have heq : (∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x)) =
      (∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (z : ℝ) * x)) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg Real.cos (harg x)
  rw [intervalIntegral.integral_const_mul, heq, h, mul_zero]

lemma second_prop (B : ℕ) :
    ∀ k : Fin B,
      (∫ x in (0 : ℝ)..1,
        (Real.sqrt 2 * Real.cos (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x)) ^ 2) = 1 := by
  classical
  intro k
  let z : ℤ := (((2 : ℕ) ^ (k : ℕ) * 2 : ℕ) : ℤ)
  have hz : z ≠ 0 := by
    dsimp [z]
    exact_mod_cast (mul_ne_zero (pow_ne_zero (k : ℕ) (by norm_num : (2 : ℕ) ≠ 0))
      (by norm_num : (2 : ℕ) ≠ 0))
  have hpt : ∀ x : ℝ,
      (Real.sqrt 2 * Real.cos (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x)) ^ 2 =
        1 + Real.cos (2 * Real.pi * (z : ℝ) * x) := by
    intro x
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    have hcos := Real.cos_sq (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x)
    have harg : 2 * (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x) =
        2 * Real.pi * (z : ℝ) * x := by
      dsimp [z]
      push_cast
      ring
    calc (Real.sqrt 2 * Real.cos (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x)) ^ 2
        = (Real.sqrt 2 * Real.sqrt 2) *
            Real.cos (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x) ^ 2 := by ring
      _ = 2 * Real.cos (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x) ^ 2 := by rw [hsq2]
      _ = 1 + Real.cos (2 * (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x)) := by
            linarith only [hcos]
      _ = 1 + Real.cos (2 * Real.pi * (z : ℝ) * x) := by rw [harg]
  have heq : (∫ x in (0 : ℝ)..1,
      (Real.sqrt 2 * Real.cos (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x)) ^ 2) =
      (∫ x in (0 : ℝ)..1, (1 + Real.cos (2 * Real.pi * (z : ℝ) * x))) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact hpt x
  have hc : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (z : ℝ) * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [heq, intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable 0 1),
    intervalIntegral.integral_const, int_cos_int z hz]
  norm_num

lemma third_prop (B : ℕ) :
    ∀ k l : Fin B, k ≠ l →
      (∫ x in (0 : ℝ)..1,
        (Real.sqrt 2 * Real.cos (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x)) *
          (Real.sqrt 2 * Real.cos (2 * Real.pi * ((2 : ℝ) ^ (l : ℕ)) * x))) = 0 := by
  classical
  intro k l hkl
  let zk : ℤ := (((2 : ℕ) ^ (k : ℕ)) : ℤ)
  let zl : ℤ := (((2 : ℕ) ^ (l : ℕ)) : ℤ)
  have hk : zk ≠ 0 := by
    dsimp [zk]
    exact_mod_cast (pow_ne_zero (k : ℕ) (by norm_num : (2 : ℕ) ≠ 0))
  have hl : zl ≠ 0 := by
    dsimp [zl]
    exact_mod_cast (pow_ne_zero (l : ℕ) (by norm_num : (2 : ℕ) ≠ 0))
  have hdiff : zk - zl ≠ 0 := by
    intro hzero
    have hzeq : zk = zl := by linarith
    have hnat : (2 : ℕ) ^ (k : ℕ) = (2 : ℕ) ^ (l : ℕ) := by
      dsimp [zk, zl] at hzeq
      exact_mod_cast hzeq
    have hkl_eq : k = l := by
      apply Fin.ext
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hnat
    exact hkl hkl_eq
  have hsum : zk + zl ≠ 0 := by
    have hzkpos : 0 < zk := by dsimp [zk]; exact_mod_cast pow_pos (by norm_num : 0 < 2) (k : ℕ)
    have hzlpos : 0 < zl := by dsimp [zl]; exact_mod_cast pow_pos (by norm_num : 0 < 2) (l : ℕ)
    linarith
  have hpt : ∀ x : ℝ,
      (Real.sqrt 2 * Real.cos (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x)) *
        (Real.sqrt 2 * Real.cos (2 * Real.pi * ((2 : ℝ) ^ (l : ℕ)) * x)) =
        Real.cos (2 * Real.pi * ((zk + zl : ℤ) : ℝ) * x) +
          Real.cos (2 * Real.pi * ((zk - zl : ℤ) : ℝ) * x) := by
    intro x
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    let A : ℝ := 2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x
    let C : ℝ := 2 * Real.pi * ((2 : ℝ) ^ (l : ℕ)) * x
    have htrig : Real.cos (A + C) + Real.cos (A - C) = 2 * Real.cos A * Real.cos C := by
      rw [Real.cos_add, Real.cos_sub]
      ring
    calc (Real.sqrt 2 * Real.cos A) * (Real.sqrt 2 * Real.cos C)
        = (Real.sqrt 2 * Real.sqrt 2) * (Real.cos A * Real.cos C) := by ring
      _ = 2 * (Real.cos A * Real.cos C) := by rw [hsq2]
      _ = Real.cos (A + C) + Real.cos (A - C) := by linarith only [htrig]
      _ = Real.cos (2 * Real.pi * ((zk + zl : ℤ) : ℝ) * x) +
          Real.cos (2 * Real.pi * ((zk - zl : ℤ) : ℝ) * x) := by
            have hsumarg : A + C = 2 * Real.pi * ((zk + zl : ℤ) : ℝ) * x := by
              dsimp [A, C, zk, zl]; push_cast; ring
            have hdiffarg : A - C = 2 * Real.pi * ((zk - zl : ℤ) : ℝ) * x := by
              dsimp [A, C, zk, zl]; push_cast; ring
            rw [hsumarg, hdiffarg]
  have heq : (∫ x in (0 : ℝ)..1,
      (Real.sqrt 2 * Real.cos (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x)) *
        (Real.sqrt 2 * Real.cos (2 * Real.pi * ((2 : ℝ) ^ (l : ℕ)) * x))) =
      (∫ x in (0 : ℝ)..1,
        (Real.cos (2 * Real.pi * ((zk + zl : ℤ) : ℝ) * x) +
          Real.cos (2 * Real.pi * ((zk - zl : ℤ) : ℝ) * x))) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact hpt x
  have hc1 : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * ((zk + zl : ℤ) : ℝ) * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hc2 : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * ((zk - zl : ℤ) : ℝ) * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [heq, intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
    int_cos_int (zk + zl) hsum, int_cos_int (zk - zl) hdiff, add_zero]

lemma sum_prop (B : ℕ) :
    (∑ k : Fin B,
      Real.sqrt 2 * Real.cos (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * 0)) =
      (B : ℝ) * Real.sqrt 2 := by
  have hterm : ∀ k : Fin B,
      Real.sqrt 2 * Real.cos (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * (0 : ℝ)) = Real.sqrt 2 := by
    intro k
    simp
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem main :
    ∀ B : ℕ, 1 ≤ B →
      let f : Fin B → ℝ → ℝ := fun k x =>
        Real.sqrt 2 * Real.cos (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x)
      (∀ k : Fin B, (∫ x in (0 : ℝ)..1, f k x) = 0) ∧
      (∀ k : Fin B, (∫ x in (0 : ℝ)..1, (f k x) ^ 2) = 1) ∧
      (∀ k l : Fin B, k ≠ l → (∫ x in (0 : ℝ)..1, f k x * f l x) = 0) ∧
      (∑ k : Fin B, f k 0) = (B : ℝ) * Real.sqrt 2 ∧
      (B : ℝ) ≤ ∑ k : Fin B, f k 0 := by
  classical
  intro B hB f
  refine ⟨first_prop B, second_prop B, third_prop B, sum_prop B, ?_⟩
  rw [sum_prop B]
  have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  nlinarith [mul_nonneg hBnn (sub_nonneg.mpr hsqrt2)]

end Y021Proof

theorem Conjectures.TriangleLogSaving.Y021 : (∀ B : ℕ, 1 ≤ B →
  let f : Fin B → ℝ → ℝ := fun k x =>
    Real.sqrt 2 * Real.cos (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x)
  (∀ k : Fin B, (∫ x in (0 : ℝ)..1, f k x) = 0) ∧
  (∀ k : Fin B, (∫ x in (0 : ℝ)..1, (f k x) ^ 2) = 1) ∧
  (∀ k l : Fin B, k ≠ l → (∫ x in (0 : ℝ)..1, f k x * f l x) = 0) ∧
  (∑ k : Fin B, f k 0) = (B : ℝ) * Real.sqrt 2 ∧
  (B : ℝ) ≤ ∑ k : Fin B, f k 0 ) := by
  classical
  exact Y021Proof.main
