import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetCor28BilinearPerron

/- Adapted from KcTargetCor28Bilinear.Reduction at ab23f51: retain the weighted pointwise error when summing the exact truncated Perron formula. -/
namespace KcCor28
open Complex
theorem sharp_cont_cpow_nat (y : ℕ) (hy : 1 ≤ y) : Continuous (fun t : ℝ => (y : ℂ) ^ (I * (t : ℂ))) := by
  apply Continuous.const_cpow (by fun_prop)
  left; exact_mod_cast (show y ≠ 0 by omega)

/-- R2: Perron applied to a finite block. -/
theorem block_perron_errors (s r : Finset ℕ) (f : ℕ → ℕ → ℂ) (u v : ℕ) (hu : 1 ≤ u) (huv : u ≤ v)
    (T : ℝ) (hT : 1 ≤ T) (B D : ℝ) (err : ℕ → ℝ)
    (hs : ∀ m ∈ s, 1 ≤ m) (hr : ∀ n ∈ r, 1 ≤ n)
    (hS : ∀ t : ℝ, |t| ≤ T → ‖∑ m ∈ s, ∑ n ∈ r, f m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ)))‖ ≤ B)
    (hD : ∀ m ∈ s, ∀ n ∈ r, ‖f m n‖ ≤ D)
    (hpt' : ∀ m ∈ s, ∀ n ∈ r,
      ‖(∫ t in (-T)..T, perronKernel ((u:ℝ)-1/2) (((v+1:ℕ):ℝ)-1/2) t *
        (((m*n:ℕ):ℝ):ℂ)^(I*(t:ℂ))) - (if u ≤ m*n ∧ m*n ≤ v then (1:ℂ) else 0)‖ ≤ err (m*n)) :
    ‖∑ m ∈ s, ∑ n ∈ r, (if u ≤ m * n ∧ m * n ≤ v then f m n else 0)‖ ≤
      (Real.log ((((v + 1 : ℕ) : ℝ) - 1 / 2) / ((u : ℝ) - 1 / 2)) + 2 * Real.log T + 2) * B +
        D * ∑ m ∈ s, ∑ n ∈ r, err (m*n) := by
  set α : ℝ := (u : ℝ) - 1 / 2 with hαdef
  set β : ℝ := ((v + 1 : ℕ) : ℝ) - 1 / 2 with hβdef
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hα : 0 < α := by rw [hαdef]; linarith
  have hαβ : α ≤ β := by
    rw [hαdef, hβdef]; push_cast
    have : (u : ℝ) ≤ v := by exact_mod_cast huv
    linarith
  have hT0 : 0 < T := by linarith
  set K := perronKernel α β with hK
  have hKc : Continuous K := continuous_perronKernel hα hαβ
  let Iy : ℕ → ℂ := fun y => ∫ t in (-T)..T, K t * ((y : ℝ) : ℂ) ^ (I * (t : ℂ))
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hS 0 (by simp; linarith))
  -- pointwise Perron
  -- interchange
  have hint : ∀ y : ℕ, 1 ≤ y → IntervalIntegrable (fun t : ℝ => K t * ((y : ℝ) : ℂ) ^ (I * (t : ℂ)))
      MeasureTheory.volume (-T) T := by
    intro y hy
    apply Continuous.intervalIntegrable
    have := sharp_cont_cpow_nat y hy
    simp only [Complex.ofReal_natCast]
    exact hKc.mul this
  have hswap : ∑ m ∈ s, ∑ n ∈ r, f m n * Iy (m * n) =
      ∫ t in (-T)..T, K t * ∑ m ∈ s, ∑ n ∈ r, f m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ))) := by
    have e : ∀ t : ℝ, K t * ∑ m ∈ s, ∑ n ∈ r, f m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ))) =
        ∑ m ∈ s, ∑ n ∈ r, f m n * (K t * (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ))) := by
      intro t
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _
      rw [Complex.ofReal_natCast, ← Complex.natCast_mul_natCast_cpow, Nat.cast_mul]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl; intro m hm
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl; intro n hn
        rw [intervalIntegral.integral_const_mul]
      · intro n hn
        have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := hs m hm; omega) (by have := hr n hn; omega))
        exact (hint _ hmn).const_mul _
    · intro m hm
      have := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := -T) (b := T) r
        (f := fun n t => f m n * (K t * (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ)))) ?_
      · convert this using 1; ext t; simp [Finset.sum_apply]
      intro n hn
      have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := hs m hm; omega) (by have := hr n hn; omega))
      exact (hint _ hmn).const_mul _
  have hmain : ‖∫ t in (-T)..T, K t * ∑ m ∈ s, ∑ n ∈ r, f m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ)))‖ ≤
      (Real.log (β / α) + 2 * Real.log T + 2) * B := by
    have hKint := integral_norm_perronKernel_le hα hαβ hT
    calc _ ≤ ∫ t in (-T)..T, ‖K t‖ * B := by
          apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          · refine Filter.Eventually.of_forall (fun t ht => ?_)
            have hta : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hS t hta) (norm_nonneg _)
          · exact (hKc.norm.mul continuous_const).intervalIntegrable _ _
      _ = (∫ t in (-T)..T, ‖K t‖) * B := by rw [intervalIntegral.integral_mul_const]
      _ ≤ _ := mul_le_mul_of_nonneg_right hKint hB0
  -- error
  have hdecomp : ∑ m ∈ s, ∑ n ∈ r, (if u ≤ m * n ∧ m * n ≤ v then f m n else 0) =
      ∑ m ∈ s, ∑ n ∈ r, f m n * Iy (m * n) -
        ∑ m ∈ s, ∑ n ∈ r, f m n * (Iy (m * n) - (if u ≤ m * n ∧ m * n ≤ v then (1 : ℂ) else 0)) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro m _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro n _
    split_ifs <;> ring
  have herr : ‖∑ m ∈ s, ∑ n ∈ r, f m n * (Iy (m * n) - (if u ≤ m * n ∧ m * n ≤ v then (1 : ℂ) else 0))‖ ≤
      D * ∑ m ∈ s, ∑ n ∈ r, err (m*n) := by
    have hD0 : ∀ m ∈ s, ∀ n ∈ r, ‖f m n * (Iy (m * n) - (if u ≤ m * n ∧ m * n ≤ v then (1 : ℂ) else 0))‖ ≤
        D * err (m*n) := by
      intro m hm n hn
      rw [norm_mul]
      exact mul_le_mul (hD m hm n hn) (hpt' m hm n hn) (norm_nonneg _) (le_trans (norm_nonneg _) (hD m hm n hn))
    calc _ ≤ ∑ m ∈ s, ‖∑ n ∈ r, f m n * (Iy (m * n) - (if u ≤ m * n ∧ m * n ≤ v then (1 : ℂ) else 0))‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ s, ∑ n ∈ r, D * err (m*n) := by
          apply Finset.sum_le_sum; intro m hm
          exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun n hn => hD0 m hm n hn))
      _ = _ := by simp only [Finset.mul_sum]
  rw [hdecomp, hswap]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add hmain herr
end KcCor28
