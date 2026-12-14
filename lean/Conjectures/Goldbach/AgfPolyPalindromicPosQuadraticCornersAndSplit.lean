import Mathlib

theorem Conjectures.Goldbach.AgfPolyPalindromicPosQuadraticCornersAndSplit : (by
  classical
  exact
    let pal2 : ℤ → ℤ → Polynomial ℤ := fun a b =>
      Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C a
    let isPosIrrPal2 : ℤ → ℤ → Prop := fun a b =>
      1 ≤ a ∧ 1 ≤ b ∧ Irreducible (pal2 a b)
    (¬ ∃ a₁ b₁ a₂ b₂ : ℤ, isPosIrrPal2 a₁ b₁ ∧ isPosIrrPal2 a₂ b₂ ∧ a₁ + a₂ = 2 ∧ b₁ + b₂ = 3) ∧
    (¬ ∃ a₁ b₁ a₂ b₂ : ℤ, isPosIrrPal2 a₁ b₁ ∧ isPosIrrPal2 a₂ b₂ ∧ a₁ + a₂ = 3 ∧ b₁ + b₂ = 3) ∧
    (∀ A B : ℤ, 4 ≤ A → 4 ≤ B →
      ∃ a₁ b₁ a₂ b₂ : ℤ, isPosIrrPal2 a₁ b₁ ∧ isPosIrrPal2 a₂ b₂ ∧ a₁ + a₂ = A ∧ b₁ + b₂ = B)) := by
  classical
  dsimp only
  have h12 : ¬ Irreducible (Polynomial.C (1:ℤ) * Polynomial.X^2 + Polynomial.C (2:ℤ) * Polynomial.X + Polynomial.C (1:ℤ) : Polynomial ℤ) := by
    have hX1 : ¬ IsUnit (Polynomial.X + 1 : Polynomial ℤ) := by
      rw [Polynomial.isUnit_iff]
      rintro ⟨r, hr, hC⟩
      have h := congrArg (fun p : Polynomial ℤ => p.natDegree) hC
      rw [Polynomial.natDegree_C] at h
      rw [show (Polynomial.X + 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C 1 by simp] at h
      rw [Polynomial.natDegree_X_add_C] at h
      omega
    have heq : (Polynomial.C (1:ℤ) * Polynomial.X^2 + Polynomial.C (2:ℤ) * Polynomial.X + Polynomial.C (1:ℤ) : Polynomial ℤ) = (Polynomial.X + 1) * (Polynomial.X + 1) := by
      simp
      ring
    rw [heq]
    intro hirr
    rcases hirr.isUnit_or_isUnit rfl with h | h <;> exact hX1 h
  have h22 : ¬ Irreducible (Polynomial.C (2:ℤ) * Polynomial.X^2 + Polynomial.C (2:ℤ) * Polynomial.X + Polynomial.C (2:ℤ) : Polynomial ℤ) := by
    have h2 : ¬ IsUnit (Polynomial.C (2:ℤ) : Polynomial ℤ) := by
      rw [Polynomial.isUnit_C, Int.isUnit_iff]
      norm_num
    have hq : ¬ IsUnit ((Polynomial.X^2 + Polynomial.X + 1) : Polynomial ℤ) := by
      rw [Polynomial.isUnit_iff]
      rintro ⟨r, hr, hC⟩
      have h := congrArg (fun p : Polynomial ℤ => p.natDegree) hC
      rw [Polynomial.natDegree_C] at h
      have h2' : (Polynomial.X^2 + Polynomial.X + 1 : Polynomial ℤ).natDegree = 2 := by compute_degree!
      rw [h2'] at h
      omega
    have heq : (Polynomial.C (2:ℤ) * Polynomial.X^2 + Polynomial.C (2:ℤ) * Polynomial.X + Polynomial.C (2:ℤ) : Polynomial ℤ) = Polynomial.C (2:ℤ) * (Polynomial.X^2 + Polynomial.X + 1) := by
      ring
    rw [heq]
    intro hirr
    rcases hirr.isUnit_or_isUnit rfl with h | h
    · exact h2 h
    · exact hq h
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a₁, b₁, a₂, b₂, ⟨h1a, h1b, h1i⟩, ⟨h2a, h2b, h2i⟩, ha, hb⟩
    have ha₁ : a₁ = 1 := by omega
    have ha₂ : a₂ = 1 := by omega
    subst ha₁
    subst ha₂
    have hb₁ : b₁ ≤ 2 := by omega
    interval_cases b₁
    · have hb₂ : b₂ = 2 := by omega
      subst hb₂
      exact h12 h2i
    · exact h12 h1i
  · rintro ⟨a₁, b₁, a₂, b₂, ⟨h1a, h1b, h1i⟩, ⟨h2a, h2b, h2i⟩, ha, hb⟩
    have ha₁ : a₁ = 1 ∨ a₁ = 2 := by omega
    rcases ha₁ with h | h
    · subst h
      have ha₂ : a₂ = 2 := by omega
      subst ha₂
      have hb₁ : b₁ = 1 ∨ b₁ = 2 := by omega
      rcases hb₁ with hb1 | hb1
      · subst hb1
        have hb₂ : b₂ = 2 := by omega
        subst hb₂
        exact h22 h2i
      · subst hb1
        exact h12 h1i
    · subst h
      have ha₂ : a₂ = 1 := by omega
      subst ha₂
      have hb₁ : b₁ = 1 ∨ b₁ = 2 := by omega
      rcases hb₁ with hb1 | hb1
      · subst hb1
        have hb₂ : b₂ = 2 := by omega
        subst hb₂
        exact h12 h2i
      · subst hb1
        exact h22 h1i
  · intro A B hA hB
    refine ⟨1, B - 1, A - 1, 1, ?_, ?_, ?_, ?_⟩
    · refine ⟨le_rfl, by omega, ?_⟩
      have hp : Irreducible (Polynomial.X^2 + Polynomial.C (B-1) * Polynomial.X + 1 : Polynomial ℤ) := by
        have hb : 3 ≤ B - 1 := by omega
        have hmonic : (Polynomial.X^2 + Polynomial.C (B-1) * Polynomial.X + 1 : Polynomial ℤ).Monic := by
          monicity!
        have hdeg2 : (Polynomial.X^2 + Polynomial.C (B-1) * Polynomial.X + 1 : Polynomial ℤ).natDegree = 2 := by
          compute_degree!
        rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hmonic (by omega) (by omega)]
        rw [Polynomial.roots_eq_zero_iff_not_isRoot hmonic.ne_zero]
        intro x hx
        rw [Polynomial.IsRoot] at hx
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, Polynomial.eval_one] at hx
        have hmul : x * (x + (B - 1)) = -1 := by nlinarith
        have hunit : IsUnit x := by
          rw [isUnit_iff_dvd_one]
          exact ⟨-(x + (B - 1)), by nlinarith⟩
        have hxpm : x = 1 ∨ x = -1 := Int.isUnit_iff.mp hunit
        rcases hxpm with h | h
        · subst h; norm_num at hx; omega
        · subst h; norm_num at hx; omega
      simpa using hp
    · refine ⟨by omega, le_rfl, ?_⟩
      have hq : Irreducible (Polynomial.C (A-1) * Polynomial.X^2 + Polynomial.X + Polynomial.C (A-1) : Polynomial ℤ) := by
        have hAq : (4:ℚ) ≤ (A:ℚ) := by exact_mod_cast hA
        have hc3 : (3:ℚ) ≤ ((A-1:ℤ):ℚ) := by push_cast; linarith
        have hc : ((A-1:ℤ):ℚ) ≠ 0 := by linarith
        have hprim : (Polynomial.C (A-1) * Polynomial.X^2 + Polynomial.X + Polynomial.C (A-1) : Polynomial ℤ).IsPrimitive := by
          intro r hr
          rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
          have h1 : r ∣ (1:ℤ) := by
            have h := hr 1
            rw [show (Polynomial.C (A-1) * Polynomial.X^2 + Polynomial.X + Polynomial.C (A-1) : Polynomial ℤ).coeff 1 = 1 from by
              rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                Polynomial.coeff_X, Polynomial.coeff_C]
              norm_num] at h
            exact h
          exact isUnit_iff_dvd_one.mpr h1
        rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
        have hmap : (Polynomial.C (A-1) * Polynomial.X^2 + Polynomial.X + Polynomial.C (A-1) : Polynomial ℤ).map (Int.castRingHom ℚ)
            = (Polynomial.C ((A-1:ℤ):ℚ) * Polynomial.X^2 + Polynomial.X + Polynomial.C ((A-1:ℤ):ℚ) : Polynomial ℚ) := by
          simp
        rw [hmap]
        apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
        · have hdeg : (Polynomial.C ((A-1:ℤ):ℚ) * Polynomial.X^2 + Polynomial.X + Polynomial.C ((A-1:ℤ):ℚ) : Polynomial ℚ).natDegree = 2 := by
            rw [show (Polynomial.C ((A-1:ℤ):ℚ) * Polynomial.X^2 + Polynomial.X + Polynomial.C ((A-1:ℤ):ℚ) : Polynomial ℚ)
                = Polynomial.C ((A-1:ℤ):ℚ) * Polynomial.X^2 + (Polynomial.X + Polynomial.C ((A-1:ℤ):ℚ)) by ring]
            rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
            · rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X_pow]
            · rw [Polynomial.natDegree_X_add_C, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X_pow]
              norm_num
          rw [hdeg]
          norm_num
        · intro x hx
          rw [Polynomial.IsRoot] at hx
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C] at hx
          have key : 4 * ((A-1:ℤ):ℚ) * (((A-1:ℤ):ℚ) * x^2 + x + ((A-1:ℤ):ℚ))
              = (2 * ((A-1:ℤ):ℚ) * x + 1)^2 + (4 * ((A-1:ℤ):ℚ)^2 - 1) := by ring
          have hzero : 4 * ((A-1:ℤ):ℚ) * (((A-1:ℤ):ℚ) * x^2 + x + ((A-1:ℤ):ℚ)) = 0 := by
            rw [hx]; ring
          have hpos : (0:ℚ) < (2 * ((A-1:ℤ):ℚ) * x + 1)^2 + (4 * ((A-1:ℤ):ℚ)^2 - 1) := by
            have h1 : (0:ℚ) ≤ (2 * ((A-1:ℤ):ℚ) * x + 1)^2 := sq_nonneg _
            have h2 : (0:ℚ) < 4 * ((A-1:ℤ):ℚ)^2 - 1 := by nlinarith
            linarith
          linarith
      simpa using hq
    · omega
    · omega
