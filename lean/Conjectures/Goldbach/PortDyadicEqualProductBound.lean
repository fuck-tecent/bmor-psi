import Mathlib

private theorem dyadic_card_bound {ι : Type*} {S : Finset ι} {f : ι → ℝ} {b : ℝ}
    (h : ∀ x ∈ S, |f x| ≤ b) : |∑ x ∈ S, f x| ≤ (S.card : ℝ) * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

private theorem equal_product_inner (U V : Finset ℕ) {B : ℝ} {N : ℕ}
    (hB : 0 ≤ B) (hN : 0 < N) (α β : ℕ → ℝ)
    (hα : ∀ n, |α n| ≤ 1) (hβ : ∀ m, |β m| ≤ (m.divisors.card : ℝ)^B) :
    |∑ n ∈ U, ∑ m ∈ V, α n * β m * (if n*m = N then 1 else 0)| ≤
      (N.divisors.card : ℝ)^(B+1) := by
  let T := (U ×ˢ V).filter fun p => p.1 * p.2 = N
  have hs : T ⊆ N.divisorsAntidiagonal := fun _ h =>
    Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp h).2, hN.ne'⟩
  have hc : T.card ≤ N.divisors.card := by
    have h := Finset.card_le_card hs
    rwa [← Nat.map_div_right_divisors, Finset.card_map] at h
  have hn : 0 < N.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hN.ne'⟩⟩
  have hb (p : ℕ × ℕ) (hp : p ∈ T) : |α p.1 * β p.2| ≤ (N.divisors.card : ℝ)^B := by
    have hd : p.2 ∣ N := ⟨p.1, (Finset.mem_filter.mp hp).2.symm.trans (mul_comm _ _)⟩
    have hm := Finset.card_le_card (Nat.divisors_subset_of_dvd hN.ne' hd)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hα _)).trans ((hβ _).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) hB))
  rw [← Finset.sum_product']
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  refine (dyadic_card_bound (S := T) (f := fun p => α p.1 * β p.2) hb).trans ?_
  rw [Real.rpow_add (by positivity : (0 : ℝ) < N.divisors.card), Real.rpow_one, mul_comm _ (N.divisors.card : ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

theorem Conjectures.Goldbach.PortDyadicEqualProductBound : (by
  classical
  exact
    let dyadic := fun Y : ℝ => Finset.Ico ⌈Y⌉₊ ⌈2 * Y⌉₊
    let tau := fun m : ℕ => (m.divisors.card : ℝ)
    ∀ (B : ℝ), 0 ≤ B → ∀ (N : ℕ), 0 < N →
      ∀ (U V Q S R : ℝ) (α β γ₁ γ₂ γ₃ : ℕ → ℝ),
        (∀ n, |α n| ≤ 1) → (∀ m, |β m| ≤ tau m ^ B) →
        (∀ n, |γ₁ n| ≤ 1) → (∀ n, |γ₂ n| ≤ 1) → (∀ n, |γ₃ n| ≤ 1) →
        |∑ q ∈ dyadic Q, ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, γ₁ q * γ₂ s * γ₃ r *
          ∑ n ∈ dyadic U, ∑ m ∈ dyadic V, α n * β m * (if n * m = N then 1 else 0)| ≤
          ((dyadic Q).card : ℝ) * ((dyadic S).card : ℝ) * ((dyadic R).card : ℝ) * tau N ^ (B + 1)) := by
  intro dyadic tau B hB N hN U V Q S R α β γ₁ γ₂ γ₃ hα hβ h₁ h₂ h₃
  have hinner := equal_product_inner (dyadic U) (dyadic V) hB hN α β hα hβ
  rw [mul_assoc, mul_assoc]
  refine dyadic_card_bound fun q _ => ?_
  refine dyadic_card_bound fun s _ => ?_
  refine dyadic_card_bound fun r _ => ?_
  have hw : |γ₁ q * γ₂ s * γ₃ r| ≤ 1 := by
    rw [abs_mul, abs_mul]
    have hs := mul_le_mul (h₁ q) (h₂ s) (abs_nonneg _) zero_le_one
    simpa only [one_mul] using mul_le_mul hs (h₃ r) (abs_nonneg _) (by norm_num)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans hinner
