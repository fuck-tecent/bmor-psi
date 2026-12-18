import Mathlib

theorem Conjectures.TwinPrimes.F31p1HolderAux (m k : ℕ) (hk : 1 ≤ k) (a b : Fin m → ℝ)
    (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s) :
    (∑ s, a s * b s) ^ k ≤ (∑ s, a s) ^ (k - 1) * ∑ s, a s * b s ^ k := by
  have hp : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hkpos : (0:ℝ) < (k:ℝ) := by linarith
  have hH := Real.inner_le_weight_mul_Lp_of_nonneg (Finset.univ : Finset (Fin m)) hp a b ha hb
  simp only [Real.rpow_natCast] at hH
  have hS0 : 0 ≤ ∑ s, a s * b s := Finset.sum_nonneg fun s _ => mul_nonneg (ha s) (hb s)
  have hA0 : 0 ≤ ∑ s, a s := Finset.sum_nonneg fun s _ => ha s
  have hT0 : 0 ≤ ∑ s, a s * b s ^ k :=
    Finset.sum_nonneg fun s _ => mul_nonneg (ha s) (pow_nonneg (hb s) k)
  have h1 := pow_le_pow_left₀ hS0 hH k
  rw [mul_pow, ← Real.rpow_natCast ((∑ s, a s) ^ (1 - (k:ℝ)⁻¹)) k,
    ← Real.rpow_natCast ((∑ s, a s * b s ^ k) ^ (k:ℝ)⁻¹) k, ← Real.rpow_mul hA0,
    ← Real.rpow_mul hT0, inv_mul_cancel₀ hkpos.ne', Real.rpow_one] at h1
  have he : (1 - (k:ℝ)⁻¹) * (k:ℝ) = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_one, sub_mul, inv_mul_cancel₀ hkpos.ne', one_mul]
  rw [he, Real.rpow_natCast] at h1
  exact h1

theorem Conjectures.TwinPrimes.F31p1HolderL1L2L2kDispersionAndL4Sampling : ((∀ (m k₀ : ℕ) (α β : Fin m → ℂ),
    1 ≤ k₀ →
    ‖(Finset.univ : Finset (Fin m)).sum (fun s => α s * β s)‖ ^ (2 * k₀) ≤
      ((Finset.univ : Finset (Fin m)).sum (fun s => ‖α s‖)) ^ (2 * k₀ - 2) *
      ((Finset.univ : Finset (Fin m)).sum (fun s => ‖α s‖ ^ 2)) *
      ((Finset.univ : Finset (Fin m)).sum (fun s => ‖β s‖ ^ (2 * k₀)))) ∧
  ((∀ a b : ℝ, (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4)) ∧
   (∀ (m : ℕ) (f : Fin m → ℝ),
      ((Finset.univ : Finset (Fin m)).sum f) ^ 4 ≤
        ((m : ℝ) ^ 3) * (Finset.univ : Finset (Fin m)).sum (fun i => (f i) ^ 4)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m k₀ α β hk
    have h0 : ‖∑ s, α s * β s‖ ≤ ∑ s, ‖α s‖ * ‖β s‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => norm_mul_le _ _)
    have h2 : (∑ s, ‖α s‖ * ‖β s‖) ^ k₀ ≤ (∑ s, ‖α s‖) ^ (k₀ - 1) * ∑ s, ‖α s‖ * ‖β s‖ ^ k₀ :=
      Conjectures.TwinPrimes.F31p1HolderAux m k₀ hk (fun s => ‖α s‖) (fun s => ‖β s‖)
        (fun s => norm_nonneg _) (fun s => norm_nonneg _)
    have h3 : (∑ s, ‖α s‖ * ‖β s‖ ^ k₀) ^ 2 ≤ (∑ s, ‖α s‖ ^ 2) * ∑ s, (‖β s‖ ^ k₀) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h4 : ∑ s, (‖β s‖ ^ k₀) ^ 2 = ∑ s, ‖β s‖ ^ (2 * k₀) :=
      Finset.sum_congr rfl fun s _ => by ring
    have hS0 : 0 ≤ ∑ s, ‖α s‖ * ‖β s‖ :=
      Finset.sum_nonneg fun s _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hn : (k₀ - 1) * 2 = 2 * k₀ - 2 := by omega
    calc ‖∑ s, α s * β s‖ ^ (2 * k₀) ≤ (∑ s, ‖α s‖ * ‖β s‖) ^ (2 * k₀) :=
          pow_le_pow_left₀ (norm_nonneg _) h0 _
      _ = ((∑ s, ‖α s‖ * ‖β s‖) ^ k₀) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ ((∑ s, ‖α s‖) ^ (k₀ - 1) * ∑ s, ‖α s‖ * ‖β s‖ ^ k₀) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg hS0 _) h2 2
      _ = ((∑ s, ‖α s‖) ^ (k₀ - 1)) ^ 2 * (∑ s, ‖α s‖ * ‖β s‖ ^ k₀) ^ 2 := by rw [mul_pow]
      _ ≤ ((∑ s, ‖α s‖) ^ (k₀ - 1)) ^ 2 * ((∑ s, ‖α s‖ ^ 2) * ∑ s, ‖β s‖ ^ (2 * k₀)) := by
          rw [← h4]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by rw [← pow_mul, hn, mul_assoc]
  · intro a b
    nlinarith [mul_nonneg (sq_nonneg (a - b)) (sq_nonneg (a + b)),
      mul_nonneg (sq_nonneg (a - b)) (sq_nonneg a), mul_nonneg (sq_nonneg (a - b)) (sq_nonneg b)]
  · intro m f
    have h1 : (∑ i, f i) ^ 2 ≤ (m : ℝ) * ∑ i, f i ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := f)
      simpa [Finset.card_univ, Fintype.card_fin] using this
    have h2 : (∑ i, f i ^ 2) ^ 2 ≤ (m : ℝ) * ∑ i, (f i ^ 2) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
        (f := fun i => f i ^ 2)
      simpa [Finset.card_univ, Fintype.card_fin] using this
    have h5 : ∑ i, (f i ^ 2) ^ 2 = ∑ i, f i ^ 4 := Finset.sum_congr rfl fun i _ => by ring
    have hA : 0 ≤ (∑ i, f i) ^ 2 := sq_nonneg _
    calc (∑ i, f i) ^ 4 = ((∑ i, f i) ^ 2) ^ 2 := by ring
      _ ≤ ((m : ℝ) * ∑ i, f i ^ 2) ^ 2 := pow_le_pow_left₀ hA h1 2
      _ = (m : ℝ) ^ 2 * (∑ i, f i ^ 2) ^ 2 := by ring
      _ ≤ (m : ℝ) ^ 2 * ((m : ℝ) * ∑ i, (f i ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (m : ℝ) ^ 3 * ∑ i, f i ^ 4 := by rw [h5]; ring
