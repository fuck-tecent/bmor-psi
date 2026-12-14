import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeLiftSingularFan : (by
  classical
  exact
    ∀ N p : ℕ, p.Prime → ∀ k x : ℕ, 0 < k → x < p^k →
      (p:ℤ)^k ∣ (x:ℤ)*((N:ℤ)-x) → (p:ℤ) ∣ (N:ℤ)-2*x →
        ((Finset.range p).filter fun t => (p:ℤ)^(k+1) ∣ ((x:ℤ)+t*(p:ℤ)^k)*((N:ℤ)-x-t*(p:ℤ)^k)).card =
         if (p:ℤ)^(k+1) ∣ (x:ℤ)*((N:ℤ)-x) then p else 0) := by
  intro N p _ k x hk _ _ hdiv
  have hiff : ∀ t : ℤ,
      ((p:ℤ)^(k+1) ∣ ((x:ℤ)+t*(p:ℤ)^k)*((N:ℤ)-x-t*(p:ℤ)^k)) ↔
      ((p:ℤ)^(k+1) ∣ (x:ℤ)*((N:ℤ)-x)) := by
    intro t
    have hEq : ((x:ℤ)+t*(p:ℤ)^k)*((N:ℤ)-x-t*(p:ℤ)^k) =
        (x:ℤ)*((N:ℤ)-x) + (t * ((p:ℤ)^k * ((N:ℤ) - 2*x)) - t^2 * (p:ℤ)^(2*k)) := by
      ring
    have hd1 : (p:ℤ)^(k+1) ∣ t * ((p:ℤ)^k * ((N:ℤ) - 2*x)) := by
      rcases hdiv with ⟨c, hc⟩
      refine ⟨t * c, ?_⟩
      rw [hc]
      ring
    have hd2 : (p:ℤ)^(k+1) ∣ t^2 * (p:ℤ)^(2*k) := by
      have hle : k + 1 ≤ 2 * k := by omega
      exact dvd_mul_of_dvd_right (pow_dvd_pow (p:ℤ) hle) _
    rw [hEq, dvd_add_left (dvd_sub hd1 hd2)]
  by_cases h : (p:ℤ)^(k+1) ∣ (x:ℤ)*((N:ℤ)-x)
  · rw [Finset.filter_true_of_mem (fun t _ => (hiff t).2 h)]
    simp only [h, ↓reduceIte]
    trans ((Finset.range p).image (Nat.cast : ℕ → ℤ)).card
    · congr 1
      ext z
      simp
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  · rw [Finset.filter_false_of_mem (fun t _ => mt (hiff t).1 h)]
    simp [h]
