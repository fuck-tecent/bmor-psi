import Mathlib

open Finset

private theorem dceBlock {n : ℕ} (K : ℝ) (w a : Fin n → ℝ)
    (b : Fin n → Fin n → ℂ) (hK : 0 ≤ K) (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 ≤ a i)
    (hedge : ∀ i j, b i j ≠ 0 → a i = a j)
    (hrow : ∀ i, ∑ j, ‖b i j‖ * w j ≤ K * a i * w i)
    (hcol : ∀ j, ∑ i, ‖b i j‖ * w i ≤ K * a j * w j)
    (z : Fin n → ℂ) :
    (∑ i, ‖∑ j, b i j * z j‖ ^ 2) ≤ ∑ j, K ^ 2 * ‖z j‖ ^ 2 * a j ^ 2 := by
  have hdiv (j : Fin n) : 0 ≤ ‖z j‖ ^ 2 / w j :=
    div_nonneg (sq_nonneg _) (hw j).le
  have hstep (i : Fin n) : ‖∑ j, b i j * z j‖ ^ 2 ≤
      ∑ j, (‖b i j‖ * w i) * (K * a j * (‖z j‖ ^ 2 / w j)) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    calc
      _ ≤ (∑ j, ‖b i j‖ * w j) * ∑ j, ‖b i j‖ * (‖z j‖ ^ 2 / w j) := by
        refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
          (fun j _ => mul_nonneg (norm_nonneg _) (hw j).le)
          (fun j _ => mul_nonneg (norm_nonneg _) (hdiv j)) ?_
        intro j _
        rw [norm_mul, mul_pow]
        calc
          _ = ‖b i j‖ ^ 2 * ((‖z j‖ ^ 2 / w j) * w j) := by
            rw [div_mul_cancel₀ _ (hw j).ne']
          _ ≤ _ := le_of_eq (by ring)
      _ ≤ (K * a i * w i) * ∑ j, ‖b i j‖ * (‖z j‖ ^ 2 / w j) :=
        mul_le_mul_of_nonneg_right (hrow i)
          (sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hdiv j))
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        by_cases hb : b i j = 0
        · simp [hb]
        · rw [hedge i j hb]
          ring
  refine (sum_le_sum (s := univ) fun i _ => hstep i).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (hcol j)
    (mul_nonneg (mul_nonneg hK (ha j)) (hdiv j))).trans ?_
  calc
    _ = K ^ 2 * ((‖z j‖ ^ 2 / w j) * w j) * a j ^ 2 := by ring
    _ ≤ _ := by rw [div_mul_cancel₀ _ (hw j).ne']

private theorem dceFamily {m n : ℕ} (K S : ℝ) (w : Fin n → ℝ)
    (a : Fin m → Fin n → ℝ) (b : Fin m → Fin n → Fin n → ℂ)
    (E : Finset (Fin n)) (hK : 0 ≤ K) (hw : ∀ i, 0 < w i)
    (ha : ∀ d i, 0 ≤ a d i ∧ a d i ≤ 1)
    (hedge : ∀ d i j, b d i j ≠ 0 → a d i = a d j)
    (hrow : ∀ d i, ∑ j, ‖b d i j‖ * w j ≤ K * a d i * w i)
    (hcol : ∀ d j, ∑ i, ‖b d i j‖ * w i ≤ K * a d j * w j)
    (hs : ∀ i ∈ E, ∑ d, a d i ^ 2 ≤ S)
    (z : Fin n → ℂ) (hz : ∀ i, i ∉ E → z i = 0) :
    (∑ d, ∑ i, ‖∑ j, b d i j * z j‖ ^ 2) ≤ K ^ 2 * S * ∑ i, ‖z i‖ ^ 2 := by
  refine (sum_le_sum (s := univ) fun d _ => dceBlock K w (a d) (b d) hK hw
    (fun i => (ha d i).1) (hedge d) (hrow d) (hcol d) z).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  by_cases hi : i ∈ E
  · refine (mul_le_mul_of_nonneg_left (hs i hi)
      (mul_nonneg (sq_nonneg (K : ℝ)) (sq_nonneg ‖z i‖))).trans ?_
    exact le_of_eq (by ring)
  · simp [hz i hi]

theorem Conjectures.Goldbach.GranvilleDoubleCopyEnergy : (by
  classical
  exact ∀ (m n : ℕ) (K S : ℝ) (w : Fin n → ℝ) (a : Fin m → Fin n → ℝ)
    (b : Fin m → Fin n → Fin n → ℂ) (E : Finset (Fin n)),
    0 ≤ K → 0 ≤ S → (∀ i, 0 < w i) →
    (∀ d i, 0 ≤ a d i ∧ a d i ≤ 1) →
    (∀ d i j, b d i j ≠ 0 → a d i = a d j) →
    (∀ d i, ∑ j, ‖b d i j‖ * w j ≤ K * a d i * w i) →
    (∀ d j, ∑ i, ‖b d i j‖ * w i ≤ K * a d j * w j) →
    (∀ i ∈ E, ∑ d, a d i ^ 2 ≤ S) →
    ∀ (x y : Fin n → ℂ), (∀ i, i ∉ E → x i = 0 ∧ y i = 0) →
      (∑ d, ∑ i, (‖∑ j, b d i j * y j‖ ^ 2 +
        ‖∑ j, star (b d j i) * x j‖ ^ 2)) ≤
      K ^ 2 * S * ∑ i, (‖x i‖ ^ 2 + ‖y i‖ ^ 2)) := by
  classical
  intro m n K S w a b E hK _hS hw ha hedge hrow hcol hs x y hz
  have hy := dceFamily K S w a b E hK hw ha hedge hrow hcol hs y
    (fun i hi => (hz i hi).2)
  have hx := dceFamily K S w a (fun d i j => star (b d j i)) E hK hw ha
    (fun d i j h => (hedge d j i (fun he => h (by simp [he]))).symm)
    (fun d i => by simpa only [norm_star] using hcol d i)
    (fun d j => by simpa only [norm_star] using hrow d j) hs x
    (fun i hi => (hz i hi).1)
  simp only [sum_add_distrib, mul_add]
  rw [add_comm (K ^ 2 * S * ∑ i, ‖x i‖ ^ 2)]
  exact add_le_add hy hx
