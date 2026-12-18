import Mathlib

theorem Conjectures.TwinPrimes.F31p1UltrametricMonicPhaseAndBezoutReciprocity : ((∀ (dZ dJ : ℕ) (Z₁ Z₂ H : Polynomial (ZMod 3)),
    1 ≤ dZ → dJ ≤ dZ →
    Polynomial.Monic Z₁ → Z₁.natDegree = dZ →
    Polynomial.Monic Z₂ → Z₂.natDegree = dZ →
    Polynomial.degree (H * Polynomial.X ^ dJ) < Polynomial.degree Z₁ →
    (Polynomial.modByMonic (H * Polynomial.X ^ dJ) Z₁).coeff (dZ - 1) =
      (H * Polynomial.X ^ dJ).coeff (dZ - 1) ∧
    (Polynomial.modByMonic (H * Polynomial.X ^ dJ) Z₁).coeff (dZ - 1) =
      (Polynomial.modByMonic (H * Polynomial.X ^ dJ) Z₂).coeff (dZ - 1)) ∧
  (∀ (Q R N₁ u v M₀ : Polynomial (ZMod 3)),
    Polynomial.Monic Q → Polynomial.Monic R → Polynomial.Monic N₁ →
    1 ≤ (Q * R * N₁).natDegree →
    u * (Q * R) + v * N₁ = 1 →
    let v_red : Polynomial (ZMod 3) := Polynomial.modByMonic v (Q * R)
    let q_shift : Polynomial (ZMod 3) := Polynomial.divByMonic v (Q * R)
    let u_red : Polynomial (ZMod 3) := u + q_shift * N₁
    Polynomial.degree v_red < Polynomial.degree (Q * R) ∧
    u_red * (Q * R) + v_red * N₁ = 1 ∧
    M₀ = M₀ * u_red * (Q * R) + M₀ * v_red * N₁ ∧
    (Polynomial.degree M₀ < Polynomial.degree (Q * R * N₁) →
      (Polynomial.modByMonic M₀ (Q * R * N₁)).coeff ((Q * R * N₁).natDegree - 1) =
        M₀.coeff ((Q * R * N₁).natDegree - 1)))) := by
  refine ⟨?_, ?_⟩
  · intro dZ dJ Z₁ Z₂ H _h1 _h2 hZ1 hd1 hZ2 hd2 hlt
    have hdeg : Z₂.degree = Z₁.degree := by
      rw [Polynomial.degree_eq_natDegree hZ2.ne_zero, Polynomial.degree_eq_natDegree hZ1.ne_zero, hd1, hd2]
    have hlt2 : Polynomial.degree (H * Polynomial.X ^ dJ) < Polynomial.degree Z₂ := by
      rw [hdeg]; exact hlt
    have e1 := (Polynomial.modByMonic_eq_self_iff hZ1).2 hlt
    have e2 := (Polynomial.modByMonic_eq_self_iff hZ2).2 hlt2
    exact ⟨by rw [e1], by rw [e1, e2]⟩
  · intro Q R N₁ u v M₀ hQ hR hN _hdeg h v_red q_shift u_red
    have hQR : (Q * R).Monic := hQ.mul hR
    have hQRN : (Q * R * N₁).Monic := hQR.mul hN
    have hd : v_red + Q * R * q_shift = v := Polynomial.modByMonic_add_div v (Q * R)
    have hu : u_red = u + q_shift * N₁ := rfl
    have key : u_red * (Q * R) + v_red * N₁ = 1 := by
      linear_combination h + N₁ * hd + (Q * R) * hu
    refine ⟨Polynomial.degree_modByMonic_lt v hQR, key, ?_, ?_⟩
    · linear_combination (-M₀) * key
    · intro hM
      rw [(Polynomial.modByMonic_eq_self_iff hQRN).2 hM]
