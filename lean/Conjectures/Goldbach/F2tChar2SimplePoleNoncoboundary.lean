import Mathlib

-- The Wave 145-B brief, section 2.3, identifies the pole-order obstruction. The proof cancels a common factor of the numerator and denominator by induction on denominator degree.
theorem Conjectures.Goldbach.F2tChar2SimplePoleNoncoboundary : (∀ (F : Type) [Field F] [CharP F 2] (A B A' B' : Polynomial F) (c : F) (π : Polynomial F),
      B' ≠ 0 → Irreducible π → π ∣ B → ¬(π ^ 2 ∣ B) → ¬(π ∣ A) →
      A * B' ^ 2 = (A' ^ 2 + A' * B' + Polynomial.C c * B' ^ 2) * B →
      False) := by
  intro F _ _ A B A' B' c π hB' hIrred hB hB₂ hA hEq
  have hp : Prime π := hIrred.prime
  have hpdeg : 0 < π.natDegree := by
    have h := Polynomial.degree_pos_of_irreducible hIrred
    rw [Polynomial.degree_eq_natDegree hp.ne_zero] at h
    exact_mod_cast h
  obtain ⟨D, hD⟩ := hB
  have hnD : ¬ π ∣ D := by
    rintro ⟨E, hE⟩
    apply hB₂
    refine ⟨E, ?_⟩
    rw [hD, hE]
    ring
  let G : Polynomial F → Polynomial F → Polynomial F :=
    fun P Q => P ^ 2 + P * Q + Polynomial.C c * Q ^ 2
  have descend : ∀ n : ℕ, ∀ P Q : Polynomial F, Q.natDegree = n → Q ≠ 0 →
      A * Q ^ 2 = G P Q * B → False := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro m ih P Q hdegree hQ h
    have hprod : π ∣ A * Q ^ 2 := by
      rw [h]
      exact dvd_mul_of_dvd_right ⟨D, hD⟩ _
    have hQ2 : π ∣ Q ^ 2 := (hp.dvd_or_dvd hprod).resolve_left hA
    have hQdvd : π ∣ Q := (hp.dvd_or_dvd (by simpa only [pow_two] using hQ2)).elim id id
    obtain ⟨q, hq⟩ := hQdvd
    have hcancel : π * (π * (A * q ^ 2)) = π * (G P Q * D) := by
      calc
        π * (π * (A * q ^ 2)) = A * Q ^ 2 := by rw [hq]; ring
        _ = G P Q * B := h
        _ = π * (G P Q * D) := by rw [hD]; ring
    have hDprod : π ∣ G P Q * D :=
      ⟨A * q ^ 2, (mul_left_cancel₀ hp.ne_zero hcancel).symm⟩
    have hG : π ∣ G P Q := (hp.dvd_or_dvd hDprod).resolve_right hnD
    have hPQ : π ∣ P * Q := dvd_mul_of_dvd_right ⟨q, hq⟩ _
    have hCQ : π ∣ Polynomial.C c * Q ^ 2 := dvd_mul_of_dvd_right hQ2 _
    have hP2 : π ∣ P ^ 2 := by
      have hd := dvd_sub (dvd_sub hG hCQ) hPQ
      have hsub : G P Q - Polynomial.C c * Q ^ 2 - P * Q = P ^ 2 := by
        dsimp only [G]
        ring
      rwa [hsub] at hd
    have hPdvd : π ∣ P := (hp.dvd_or_dvd (by simpa only [pow_two] using hP2)).elim id id
    obtain ⟨p, hp'⟩ := hPdvd
    have hGscale : G P Q = π ^ 2 * G p q := by
      simp only [G, hp', hq]
      ring
    have hscale : π ^ 2 * (A * q ^ 2) = π ^ 2 * (G p q * B) := by
      calc
        π ^ 2 * (A * q ^ 2) = A * Q ^ 2 := by rw [hq]; ring
        _ = G P Q * B := h
        _ = π ^ 2 * (G p q * B) := by rw [hGscale, mul_assoc]
    have hq0 : q ≠ 0 := by
      intro hz
      apply hQ
      rw [hq, hz, mul_zero]
    have hlt : q.natDegree < m := by
      rw [← hdegree, hq, Polynomial.natDegree_mul hp.ne_zero hq0]
      omega
    exact ih q.natDegree hlt p q rfl hq0 (mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) hscale)
  exact descend B'.natDegree A' B' rfl hB' hEq
