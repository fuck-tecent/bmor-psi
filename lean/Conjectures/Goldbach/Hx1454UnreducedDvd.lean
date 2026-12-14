import Mathlib
theorem Conjectures.Goldbach.Hx1454UnreducedDvd : (by
  classical
  exact
    ∀ d q x y U V J : ℤ, (∃ a b c : ℤ, a * q + b * x + c * y = 1) → (d ∣ q) → (d ∣ x) → (U * x - V * y = q * J) → d ∣ V) := by
  intro d q x y U V J hbez hdq hdx hU
  obtain ⟨a, b, c, habc⟩ := hbez
  obtain ⟨k1, hk1⟩ := hdq
  obtain ⟨k2, hk2⟩ := hdx
  have hd1 : d ∣ a * q + b * x := by
    refine ⟨a * k1 + b * k2, ?_⟩
    rw [hk1, hk2]
    ring
  obtain ⟨k, hk⟩ := hd1
  have hcop : IsCoprime d (c * y) := by
    refine ⟨k, 1, ?_⟩
    linarith
  have hdvy : d ∣ V * y := by
    have h1 : d ∣ U * x := ⟨U * k2, by rw [hk2]; ring⟩
    have h2 : d ∣ q * J := ⟨k1 * J, by rw [hk1]; ring⟩
    have h3 : V * y = U * x - q * J := by linarith
    rw [h3]
    exact dvd_sub h1 h2
  have h4 : d ∣ V * (c * y) := by
    obtain ⟨m, hm⟩ := hdvy
    refine ⟨m * c, ?_⟩
    calc V * (c * y) = c * (V * y) := by ring
      _ = c * (d * m) := by rw [hm]
      _ = d * (m * c) := by ring
  exact hcop.dvd_of_dvd_mul_right h4
