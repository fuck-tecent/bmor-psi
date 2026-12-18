import Mathlib

theorem Conjectures.Goldbach.ShortModularDilationLift : ((∀ q c a u l p p' w j : ℤ,
  0 < q → a * p + u * l = c * q → u * p' - w * p = q * j →
  (a * (p' - p) + (w - u) * l).natAbs < (q / (Int.gcd u q : ℤ)).natAbs →
  (a * p' + w * l = c * q ∧ c * (p' - p) = j * l ∧ c * (w - u) = -(j * a)) ∧
  (c ≠ 0 → (c * (p' - p)).natAbs < l.natAbs → j = 0 ∧ p' = p ∧ w = u)) ∧
(∀ q a u l p p' w : ℤ,
  0 < q → a * p + u * l = q → Int.ModEq q (w * p) (u * p') →
  (a * (p' - p) + (w - u) * l).natAbs < (q / (Int.gcd u q : ℤ)).natAbs →
  ∃ j : ℤ, a * p' + w * l = q ∧ p' = p + j * l ∧ w = u - j * a)) := by
  have lift : ∀ q c a u l p p' w j : ℤ,
      0 < q → a * p + u * l = c * q → u * p' - w * p = q * j →
      (a * (p' - p) + (w - u) * l).natAbs < (q / (Int.gcd u q : ℤ)).natAbs →
      a * p' + w * l = c * q ∧ c * (p' - p) = j * l ∧ c * (w - u) = -(j * a) := by
    intro q c a u l p p' w j hq h hdet hs
    let d := a * (p' - p) + (w - u) * l
    have hd : u * d = q * (a * j + c * (w - u)) := by
      unfold d
      linear_combination a * hdet + (w - u) * h
    let g : ℤ := Int.gcd u q
    have hg : g ∣ q := Int.gcd_dvd_right u q
    have gn : g ≠ 0 := ne_zero_of_dvd_ne_zero hq.ne' hg
    have dv : q / g ∣ d := by
      refine ⟨Int.gcdA u q * (a * j + c * (w - u)) + Int.gcdB u q * d, ?_⟩
      apply mul_left_cancel₀ gn
      rw [← mul_assoc g (q / g), Int.mul_ediv_cancel' hg]
      have hb : g = u * Int.gcdA u q + q * Int.gcdB u q := Int.gcd_eq_gcd_ab u q
      linear_combination d * hb + Int.gcdA u q * hd
    have dz : d = 0 := by
      by_contra hn
      exact (not_lt_of_ge (Int.natAbs_le_of_dvd_ne_zero dv hn)) hs
    unfold d at dz
    have h' : a * p' + w * l = c * q := by linear_combination h + dz
    refine ⟨h', mul_left_cancel₀ hq.ne' ?_, mul_left_cancel₀ hq.ne' ?_⟩
    · linear_combination p * h' - p' * h + l * hdet
    · linear_combination u * h' - w * h - a * hdet
  constructor
  · intro q c a u l p p' w j hq h ht hs
    obtain ⟨he, hp, hw⟩ := lift q c a u l p p' w j hq h ht hs
    refine ⟨⟨he, hp, hw⟩, ?_⟩
    intro hc hl
    rw [hp] at hl
    have hj : j = 0 := by
      by_contra hn
      rw [Int.natAbs_mul] at hl
      exact (not_lt_of_ge (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hn))) hl
    subst j
    simp [hc, sub_eq_zero] at hp hw
    exact ⟨rfl, hp, hw⟩
  · intro q a u l p p' w hq h hm hs
    obtain ⟨j, ht⟩ := Int.modEq_iff_dvd.mp hm
    obtain ⟨he, hp, hw⟩ := lift q 1 a u l p p' w j hq (by simpa using h) ht hs
    simp only [one_mul] at he hp hw
    exact ⟨j, he, by omega, by omega⟩
