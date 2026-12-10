import Mathlib

theorem Conjectures.Goldbach.FieldSurplusPolynomialSupportFibers :
by
  classical
  exact
    let T : Type := ({K : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ K});
    letI (K : T) : NumberField K.1 := (@NumberField.mk _ _ inferInstance K.2);
    let AtMost : Set T → ℝ → Prop := (fun S x => S.Finite ∧ (S.ncard : ℝ) ≤ x);

    (∀ d g : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      AtMost {K | Module.finrank ℚ K.1 = d ∧
        ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ NumberField.discr K.1 → p ∣ m}
        (C * (m : ℝ) ^ (1 / ((g : ℝ)+1)))) →
    ∀ (d A : ℕ) (η mu : ℝ), 0 ≤ mu → mu < η →
      ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ M : ℕ, 0 < M → M ≤ X^A →
        ∀ (W : Finset ℕ) (f : ℕ → T),
          (∀ w ∈ W, Module.finrank ℚ (f w).1 = d ∧
            ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ NumberField.discr (f w).1 → p ∣ M) →
          (∀ w ∈ W, (((W.filter (fun v => f v = f w)).card : ℕ) : ℝ) ≤ (X : ℝ)^mu) →
          (W.card : ℝ) < (X : ℝ)^η := by
  classical
  intro T inst Hh d A η mu hmu hlt
  have hp : 0 < (η - mu) / 2 := by linarith
  obtain ⟨g, hg⟩ : ∃ g : ℕ, (A : ℝ) / ((g : ℝ) + 1) < (η - mu) / 2 := by
    obtain ⟨g, hg⟩ := exists_nat_gt ((A : ℝ) / ((η - mu) / 2))
    refine ⟨g, ?_⟩
    rw [div_lt_iff₀ hp] at hg
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨C, hC, hCb⟩ := Hh d g
  have hev : ∀ᶠ n : ℕ in Filter.atTop, C < (n : ℝ) ^ ((η - mu) / 2) :=
    ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop C
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max X₁ 1, ?_⟩
  intro X hX M hM hMX W f hW hfib
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hXpos : (1 : ℝ) ≤ (X : ℝ) := by
    have : 1 ≤ X := le_trans (le_max_right _ _) hX
    exact_mod_cast this
  have hXp : (0 : ℝ) < (X : ℝ) := by linarith
  have hCX := hX₁ X hX1
  obtain ⟨hfin, hcard⟩ := hCb M hM
  have himg : W.image f ⊆ hfin.toFinset := by
    intro K hK
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hK
    rw [Set.Finite.mem_toFinset]
    exact hW w hw
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  have hic : (W.image f).card ≤ hfin.toFinset.card := Finset.card_le_card himg
  have hmul : W.card ≤ ⌊(X : ℝ) ^ mu⌋₊ * (W.image f).card := by
    apply Finset.card_le_mul_card_image
    intro a ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
    exact Nat.le_floor (hfib w hw)
  have hmul' : (W.card : ℝ) ≤ (X : ℝ) ^ mu * ((W.image f).card : ℝ) := by
    calc (W.card : ℝ) ≤ ((⌊(X : ℝ) ^ mu⌋₊ * (W.image f).card : ℕ) : ℝ) := by exact_mod_cast hmul
      _ = (⌊(X : ℝ) ^ mu⌋₊ : ℝ) * ((W.image f).card : ℝ) := by push_cast; ring
      _ ≤ (X : ℝ) ^ mu * ((W.image f).card : ℝ) := by
        apply mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
  have hic' : ((W.image f).card : ℝ) ≤ C * (M : ℝ) ^ (1 / ((g : ℝ) + 1)) :=
    le_trans (by exact_mod_cast hic) hcard
  have hMr : (M : ℝ) ≤ (X : ℝ) ^ A := by exact_mod_cast hMX
  have hMpow : (M : ℝ) ^ (1 / ((g : ℝ) + 1)) ≤ (X : ℝ) ^ ((η - mu) / 2) := by
    calc (M : ℝ) ^ (1 / ((g : ℝ) + 1)) ≤ ((X : ℝ) ^ A) ^ (1 / ((g : ℝ) + 1)) :=
          Real.rpow_le_rpow (by positivity) hMr (by positivity)
      _ = (X : ℝ) ^ ((A : ℝ) / ((g : ℝ) + 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le]
          congr 1
          ring
      _ ≤ (X : ℝ) ^ ((η - mu) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hXpos hg.le
  have hXe : (0 : ℝ) < (X : ℝ) ^ ((η - mu) / 2) := Real.rpow_pos_of_pos hXp _
  have hXm : (0 : ℝ) < (X : ℝ) ^ mu := Real.rpow_pos_of_pos hXp _
  have hfin' : (W.card : ℝ) ≤ (X : ℝ) ^ mu * (C * (X : ℝ) ^ ((η - mu) / 2)) := by
    calc (W.card : ℝ) ≤ (X : ℝ) ^ mu * ((W.image f).card : ℝ) := hmul'
      _ ≤ (X : ℝ) ^ mu * (C * (M : ℝ) ^ (1 / ((g : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hic' hXm.le
      _ ≤ (X : ℝ) ^ mu * (C * (X : ℝ) ^ ((η - mu) / 2)) := by
          apply mul_le_mul_of_nonneg_left _ hXm.le
          exact mul_le_mul_of_nonneg_left hMpow hC.le
  have heq : (X : ℝ) ^ η = (X : ℝ) ^ mu * ((X : ℝ) ^ ((η - mu) / 2) * (X : ℝ) ^ ((η - mu) / 2)) := by
    rw [← Real.rpow_add hXp, ← Real.rpow_add hXp]
    congr 1
    ring
  rw [heq]
  calc (W.card : ℝ) ≤ (X : ℝ) ^ mu * (C * (X : ℝ) ^ ((η - mu) / 2)) := hfin'
    _ < (X : ℝ) ^ mu * ((X : ℝ) ^ ((η - mu) / 2) * (X : ℝ) ^ ((η - mu) / 2)) := by
        apply mul_lt_mul_of_pos_left _ hXm
        rw [mul_comm C]
        exact mul_lt_mul_of_pos_left hCX hXe
