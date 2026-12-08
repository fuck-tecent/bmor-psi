import Mathlib

theorem henB_part2 (I : Finset ℕ) (H : ℕ → ℕ → ℂ) (hH : ∀ x ∈ I, ∀ y ∈ I, ‖H x y‖ = 1) :
    (Finset.sum I (fun y₁ => Finset.sum I (fun y₂ => ‖Finset.sum I (fun x => star (H x y₁) * H x y₂)‖ ^ 2)) ≤ (I.card : ℝ) ^ 4) ∧ ((∃ x₁ ∈ I, ∃ x₂ ∈ I, ∃ y₁ ∈ I, ∃ y₂ ∈ I, H x₁ y₁ * H x₂ y₂ ≠ H x₁ y₂ * H x₂ y₁) → Finset.sum I (fun y₁ => Finset.sum I (fun y₂ => ‖Finset.sum I (fun x => star (H x y₁) * H x y₂)‖ ^ 2)) < (I.card : ℝ) ^ 4) := by
  have hterm : ∀ y₁ ∈ I, ∀ y₂ ∈ I, ∀ x ∈ I, ‖star (H x y₁) * H x y₂‖ = 1 := by
    intro y₁ hy₁ y₂ hy₂ x hx
    rw [norm_mul, norm_star, hH x hx y₁ hy₁, hH x hx y₂ hy₂, one_mul]
  have hsub : ∀ y₁ ∈ I, ∀ y₂ ∈ I, ∀ J : Finset ℕ, J ⊆ I →
      ‖Finset.sum J (fun x => star (H x y₁) * H x y₂)‖ ≤ (J.card : ℝ) := by
    intro y₁ hy₁ y₂ hy₂ J hJ
    calc ‖Finset.sum J (fun x => star (H x y₁) * H x y₂)‖
        ≤ Finset.sum J (fun x => ‖star (H x y₁) * H x y₂‖) := norm_sum_le _ _
      _ = Finset.sum J (fun _ => (1:ℝ)) :=
          Finset.sum_congr rfl (fun x hx => hterm y₁ hy₁ y₂ hy₂ x (hJ hx))
      _ = (J.card : ℝ) := by simp
  have htot : (I.card : ℝ) ^ 4 = Finset.sum I (fun _ => Finset.sum I (fun _ => (I.card : ℝ) ^ 2)) := by
    simp only [Finset.sum_const, nsmul_eq_mul]; ring
  constructor
  · rw [htot]
    apply Finset.sum_le_sum
    intro y₁ hy₁
    apply Finset.sum_le_sum
    intro y₂ hy₂
    have h1 := hsub y₁ hy₁ y₂ hy₂ I (subset_refl I)
    have h0 := norm_nonneg (Finset.sum I (fun x => star (H x y₁) * H x y₂))
    nlinarith
  · rintro ⟨x₁, hx₁, x₂, hx₂, y₁, hy₁, y₂, hy₂, hne⟩
    have hfne : star (H x₁ y₁) * H x₁ y₂ ≠ star (H x₂ y₁) * H x₂ y₂ := by
      intro heq
      apply hne
      have ha : H x₁ y₁ * star (H x₁ y₁) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hH x₁ hx₁ y₁ hy₁]; simp
      have hc : H x₂ y₁ * star (H x₂ y₁) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hH x₂ hx₂ y₁ hy₁]; simp
      linear_combination (-(H x₁ y₁ * H x₂ y₁)) * heq + (H x₁ y₂ * H x₂ y₁) * ha - (H x₁ y₁ * H x₂ y₂) * hc
    have hx12 : x₁ ≠ x₂ := by
      intro h; apply hfne; rw [h]
    have hx₂' : x₂ ∈ I.erase x₁ := Finset.mem_erase.mpr ⟨hx12.symm, hx₂⟩
    have hpair : ‖star (H x₁ y₁) * H x₁ y₂ + star (H x₂ y₁) * H x₂ y₂‖ < 2 := by
      have hn1 := hterm y₁ hy₁ y₂ hy₂ x₁ hx₁
      have hn2 := hterm y₁ hy₁ y₂ hy₂ x₂ hx₂
      have hns : ¬ SameRay ℝ (star (H x₁ y₁) * H x₁ y₂) (star (H x₂ y₁) * H x₂ y₂) := by
        intro hs
        exact hfne (hs.eq_of_norm_eq (by rw [hn1, hn2]))
      have := norm_add_lt_of_not_sameRay hns
      rw [hn1, hn2] at this
      linarith
    have hcard : ((I.erase x₁).erase x₂).card + 2 = I.card := by
      have e1 := Finset.card_erase_add_one hx₁
      have e2 := Finset.card_erase_add_one hx₂'
      omega
    have hcardR : (((I.erase x₁).erase x₂).card : ℝ) + 2 = (I.card : ℝ) := by
      exact_mod_cast hcard
    have hrest := hsub y₁ hy₁ y₂ hy₂ ((I.erase x₁).erase x₂)
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have hstrict : ‖Finset.sum I (fun x => star (H x y₁) * H x y₂)‖ < (I.card : ℝ) := by
      rw [← Finset.add_sum_erase I _ hx₁, ← Finset.add_sum_erase (I.erase x₁) _ hx₂', ← add_assoc]
      calc _ ≤ ‖star (H x₁ y₁) * H x₁ y₂ + star (H x₂ y₁) * H x₂ y₂‖
            + ‖Finset.sum ((I.erase x₁).erase x₂) (fun x => star (H x y₁) * H x y₂)‖ := norm_add_le _ _
        _ < (I.card : ℝ) := by linarith
    rw [htot]
    apply Finset.sum_lt_sum
    · intro a ha
      apply Finset.sum_le_sum
      intro b hb
      have h1 := hsub a ha b hb I (subset_refl I)
      have h0 := norm_nonneg (Finset.sum I (fun x => star (H x a) * H x b))
      nlinarith
    · refine ⟨y₁, hy₁, ?_⟩
      apply Finset.sum_lt_sum
      · intro b hb
        have h1 := hsub y₁ hy₁ b hb I (subset_refl I)
        have h0 := norm_nonneg (Finset.sum I (fun x => star (H x y₁) * H x b))
        nlinarith
      · refine ⟨y₂, hy₂, ?_⟩
        have h0 := norm_nonneg (Finset.sum I (fun x => star (H x y₁) * H x y₂))
        nlinarith

theorem Conjectures.Goldbach.PostgrhHenselHalfRadiusLinearization : ((∀ (p m γ x₀ inv_x₀ : ℕ), Nat.Prime p → 1 ≤ m → let pm : ℕ := p ^ m; let U : ℕ := p ^ (2 * m); γ < U → Nat.Coprime γ p → x₀ < pm → Nat.Coprime x₀ p → inv_x₀ < pm → (x₀ * inv_x₀) % pm = 1 → let y₀ : ℕ := (γ * inv_x₀) % pm; let κ₀ : ℤ := ((γ : ℤ) - ((x₀ * y₀ : ℕ) : ℤ)) / (pm : ℤ); ∀ x₁ : ℕ, x₁ < pm → let x : ℕ := x₀ + pm * x₁; let y₁ : ℕ := (((κ₀ - ((y₀ * x₁ : ℕ) : ℤ)) * (inv_x₀ : ℤ)).emod (pm : ℤ)).toNat; let y : ℕ := y₀ + pm * y₁; x < U ∧ Nat.Coprime x p ∧ y < U ∧ Nat.Coprime y p ∧ (x * y) % U = γ ∧ (((x * y) / U : ℕ) : ℤ) = ((((y₀ * x₁ + x₀ * y₁ : ℕ) : ℤ) - κ₀) / (pm : ℤ)) + ((x₁ * y₁ : ℕ) : ℤ)) ∧ (∀ (I : Finset ℕ) (H : ℕ → ℕ → ℂ), (∀ x ∈ I, ∀ y ∈ I, ‖H x y‖ = 1) → (Finset.sum I (fun y₁ => Finset.sum I (fun y₂ => ‖Finset.sum I (fun x => star (H x y₁) * H x y₂)‖ ^ 2)) ≤ (I.card : ℝ) ^ 4) ∧ ((∃ x₁ ∈ I, ∃ x₂ ∈ I, ∃ y₁ ∈ I, ∃ y₂ ∈ I, H x₁ y₁ * H x₂ y₂ ≠ H x₁ y₂ * H x₂ y₁) → Finset.sum I (fun y₁ => Finset.sum I (fun y₂ => ‖Finset.sum I (fun x => star (H x y₁) * H x y₂)‖ ^ 2)) < (I.card : ℝ) ^ 4))) := by
  refine ⟨?_, fun I H hH => henB_part2 I H hH⟩
  intro p m γ x₀ inv hp hm pm U hγU hγp hx₀ hx₀p hinv hinv1 y₀ κ₀ x₁ hx₁ x y₁ y
  have hpm : pm = p ^ m := rfl
  have hU : U = p ^ (2 * m) := rfl
  have hy₀ : y₀ = (γ * inv) % pm := rfl
  have hκ₀ : κ₀ = ((γ : ℤ) - ((x₀ * y₀ : ℕ) : ℤ)) / (pm : ℤ) := rfl
  have hx : x = x₀ + pm * x₁ := rfl
  have hy₁ : y₁ = (((κ₀ - ((y₀ * x₁ : ℕ) : ℤ)) * (inv : ℤ)).emod (pm : ℤ)).toNat := rfl
  have hy : y = y₀ + pm * y₁ := rfl
  clear_value y y₁ x κ₀ y₀ U pm
  have hpm0 : 0 < pm := by rw [hpm]; exact pow_pos hp.pos m
  have hUpm : U = pm * pm := by rw [hU, hpm, two_mul, pow_add]
  have hP0 : (0 : ℤ) < (pm : ℤ) := by exact_mod_cast hpm0
  have hPne : (pm : ℤ) ≠ 0 := ne_of_gt hP0
  -- q1 : x₀ * inv = P q1 + 1
  have hinvZ : ((x₀ : ℤ) * (inv : ℤ)) % (pm : ℤ) = 1 := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hinv1
    simpa [Int.natCast_mod] using this
  have e1 := Int.mul_ediv_add_emod ((x₀ : ℤ) * (inv : ℤ)) (pm : ℤ)
  rw [hinvZ] at e1
  have hy₀Z : (y₀ : ℤ) = ((γ : ℤ) * (inv : ℤ)) % (pm : ℤ) := by
    rw [hy₀]; push_cast; rfl
  have e2 := Int.mul_ediv_add_emod ((γ : ℤ) * (inv : ℤ)) (pm : ℤ)
  rw [← hy₀Z] at e2
  set q1 := ((x₀ : ℤ) * (inv : ℤ)) / (pm : ℤ) with hq1
  set q2 := ((γ : ℤ) * (inv : ℤ)) / (pm : ℤ) with hq2
  have hκ : κ₀ = (x₀ : ℤ) * q2 - (γ : ℤ) * q1 := by
    rw [hκ₀]
    have : ((γ : ℤ) - ((x₀ * y₀ : ℕ) : ℤ)) = (pm : ℤ) * ((x₀ : ℤ) * q2 - (γ : ℤ) * q1) := by
      push_cast
      linear_combination (-(x₀ : ℤ)) * e2 + (γ : ℤ) * e1
    rw [this, Int.mul_ediv_cancel_left _ hPne]
  have hy₁Z : (y₁ : ℤ) = ((κ₀ - ((y₀ * x₁ : ℕ) : ℤ)) * (inv : ℤ)) % (pm : ℤ) := by
    rw [hy₁]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hPne)
  have hy₁lt : (y₁ : ℤ) < (pm : ℤ) := by
    rw [hy₁Z]; exact Int.emod_lt_of_pos _ hP0
  have e3 := Int.mul_ediv_add_emod ((κ₀ - ((y₀ * x₁ : ℕ) : ℤ)) * (inv : ℤ)) (pm : ℤ)
  rw [← hy₁Z] at e3
  set q3 := ((κ₀ - ((y₀ * x₁ : ℕ) : ℤ)) * (inv : ℤ)) / (pm : ℤ) with hq3
  set D : ℤ := (κ₀ - (y₀ : ℤ) * (x₁ : ℤ)) * q1 - (x₀ : ℤ) * q3 with hD
  have hΔ : (((y₀ * x₁ + x₀ * y₁ : ℕ) : ℤ) - κ₀) = (pm : ℤ) * D := by
    rw [hD]; push_cast at e3 ⊢
    linear_combination (x₀ : ℤ) * e3 - (κ₀ - (y₀ : ℤ) * (x₁ : ℤ)) * e1
  have hγx : (γ : ℤ) - (x₀ : ℤ) * (y₀ : ℤ) = (pm : ℤ) * κ₀ := by
    rw [hκ]; linear_combination (-(x₀ : ℤ)) * e2 + (γ : ℤ) * e1
  have hxy : ((x * y : ℕ) : ℤ) = (γ : ℤ) + (U : ℤ) * (D + (x₁ : ℤ) * (y₁ : ℤ)) := by
    have hΔ' := hΔ
    push_cast at hΔ'
    rw [hUpm, hx, hy]; push_cast
    linear_combination (-1 : ℤ) * hγx + (pm : ℤ) * hΔ'
  have hU0 : (0 : ℤ) < (U : ℤ) := by rw [hUpm]; push_cast; positivity
  have hγUZ : (γ : ℤ) < (U : ℤ) := by exact_mod_cast hγU
  have hmod : (x * y) % U = γ := by
    have : (((x * y) % U : ℕ) : ℤ) = (γ : ℤ) := by
      rw [Int.natCast_mod, hxy, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by positivity) hγUZ
    exact_mod_cast this
  have hdiv : (((x * y) / U : ℕ) : ℤ) = D + (x₁ : ℤ) * (y₁ : ℤ) := by
    rw [Int.natCast_div, hxy, Int.add_mul_ediv_left _ _ (ne_of_gt hU0)]
    rw [Int.ediv_eq_zero_of_lt (by positivity) hγUZ, zero_add]
  have hpU : p ∣ U := by
    rw [hU]; exact dvd_pow_self p (by omega)
  have hγnd : ¬ p ∣ γ := (Nat.Prime.coprime_iff_not_dvd hp).mp hγp.symm
  have hy₁lt' : y₁ < pm := by exact_mod_cast hy₁lt
  have hy₀lt : y₀ < pm := by rw [hy₀]; exact Nat.mod_lt _ hpm0
  refine ⟨?_, ?_, ?_, ?_, hmod, ?_⟩
  · rw [hx, hUpm]
    calc x₀ + pm * x₁ < pm + pm * x₁ := by omega
      _ = pm * (x₁ + 1) := by ring
      _ ≤ pm * pm := Nat.mul_le_mul_left pm (Nat.succ_le_of_lt hx₁)
  · apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
    intro hpx
    apply hγnd
    rw [← hmod]
    exact (Nat.dvd_mod_iff hpU).mpr (dvd_mul_of_dvd_left hpx y)
  · rw [hy, hUpm]
    calc y₀ + pm * y₁ < pm + pm * y₁ := by omega
      _ = pm * (y₁ + 1) := by ring
      _ ≤ pm * pm := Nat.mul_le_mul_left pm (Nat.succ_le_of_lt hy₁lt')
  · apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
    intro hpy
    apply hγnd
    rw [← hmod]
    exact (Nat.dvd_mod_iff hpU).mpr (dvd_mul_of_dvd_right hpy x)
  · rw [hdiv, hΔ, Int.mul_ediv_cancel_left _ hPne]
    push_cast; ring
