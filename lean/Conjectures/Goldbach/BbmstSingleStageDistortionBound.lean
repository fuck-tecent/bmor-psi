import Mathlib

theorem Conjectures.Goldbach.BbmstSingleStageDistortionBound :
    ∀ (p M : ℕ), 2 ≤ p → ∀ (δ : ℝ), 0 ≤ δ → δ < 1 →
      ∀ (ν : Fin M → ℝ), (∀ y : Fin M, 0 ≤ ν y) → (Finset.sum Finset.univ ν = 1) →
      ∀ (E₀ : Finset (Fin M)) (B : Fin M → Finset (Fin p)) (Ehi : Finset (Fin p × Fin M)),
      ∃ μ : Fin M → Fin p → ℝ,
        (∀ y : Fin M, ∀ x : Fin p, 0 ≤ μ y x) ∧
        (∀ y : Fin M, Finset.sum Finset.univ (μ y) = 1) ∧
        (∀ y : Fin M, ∀ x : Fin p, μ y x ≤ 1 / ((1 - δ) * (p : ℝ))) ∧
        Finset.sum Finset.univ (fun y : Fin M => ν y * Finset.sum Finset.univ
          (fun x : Fin p => if y ∈ E₀ ∨ x ∈ B y ∨ (x, y) ∈ Ehi then μ y x else 0)) ≤
        Finset.sum E₀ ν + Finset.sum (Finset.univ.filter (fun y : Fin M => y ∉ E₀))
          (fun y : Fin M =>
            let α : ℝ := ((B y).card : ℝ) / (p : ℝ)
            let b : ℝ := (Finset.sum Finset.univ (fun x : Fin p => if (x, y) ∈ Ehi then (1 : ℝ) else 0)) / (p : ℝ)
            ν y * (if α ≤ δ then b / (1 - α) else (α - δ) / (1 - δ) + b / (1 - δ))) := by
  classical
  intro p M hp δ hδ0 hδ1 ν hν0 _ E₀ B Ehi
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h1δ_pos : (0 : ℝ) < 1 - δ := by linarith
  have h1δp_pos : (0 : ℝ) < (1 - δ) * (p : ℝ) := mul_pos h1δ_pos hp_pos
  let α : Fin M → ℝ := fun y => ((B y).card : ℝ) / (p : ℝ)
  let μ : Fin M → Fin p → ℝ := fun y x =>
    if α y ≤ δ then
      if x ∈ B y then 0 else 1 / ((1 - α y) * (p : ℝ))
    else
      if x ∈ B y then (α y - δ) / ((1 - δ) * ((B y).card : ℝ))
      else 1 / ((1 - δ) * (p : ℝ))
  have hcard_le : ∀ y : Fin M, (B y).card ≤ p := by
    intro y
    calc (B y).card ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_univ _
      _ = p := Fintype.card_fin p
  have hcard_compl : ∀ y : Fin M,
      ((Finset.univ.filter (fun x : Fin p => x ∉ B y)).card : ℝ) = (1 - α y) * (p : ℝ) := by
    intro y
    have hsum : (Finset.univ.filter (fun x : Fin p => x ∈ B y)).card +
        (Finset.univ.filter (fun x : Fin p => x ∉ B y)).card = p := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p))
          (fun x : Fin p => x ∈ B y) (fun _ => (1 : ℕ))
    have hfilt : (Finset.univ.filter (fun x : Fin p => x ∈ B y)) = B y := by
      ext x; simp
    rw [hfilt] at hsum
    have hsumR : ((B y).card : ℝ) + ((Finset.univ.filter (fun x : Fin p => x ∉ B y)).card : ℝ) = (p : ℝ) := by
      exact_mod_cast hsum
    dsimp only [α]
    field_simp [hp_pos.ne']
    linarith
  have hμ_nonneg : ∀ y : Fin M, ∀ x : Fin p, 0 ≤ μ y x := by
    intro y x
    dsimp only [μ]
    split_ifs with hα hx
    · linarith
    · have h1α : 0 < 1 - α y := by linarith
      exact div_nonneg (by norm_num) (mul_nonneg h1α.le hp_pos.le)
    · have hα_gt : δ < α y := not_le.mp hα
      have hα_pos : 0 < α y := lt_of_le_of_lt hδ0 hα_gt
      have hcard_pos : (0 : ℝ) < ((B y).card : ℝ) := by
        dsimp only [α] at hα_pos
        exact (div_pos_iff_of_pos_right hp_pos).mp hα_pos
      exact div_nonneg (by linarith) (mul_nonneg h1δ_pos.le hcard_pos.le)
    · exact div_nonneg (by norm_num) h1δp_pos.le
  have hμ_sum : ∀ y : Fin M, Finset.sum Finset.univ (μ y) = 1 := by
    intro y
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin p => x ∈ B y)]
    have hfilt : (Finset.univ.filter (fun x : Fin p => x ∈ B y)) = B y := by
      ext x; simp
    rw [hfilt]
    by_cases hα : α y ≤ δ
    · have h1 : Finset.sum (B y) (μ y) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        simp [μ, hα, hx]
      have h2 : Finset.sum (Finset.univ.filter (fun x : Fin p => x ∉ B y)) (μ y) = 1 := by
        have hcongr : Finset.sum (Finset.univ.filter (fun x : Fin p => x ∉ B y)) (μ y) =
            Finset.sum (Finset.univ.filter (fun x : Fin p => x ∉ B y))
              (fun _ => 1 / ((1 - α y) * (p : ℝ))) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hnx : x ∉ B y := (Finset.mem_filter.mp hx).2
          simp [μ, hα, hnx]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard_compl y]
        have hden : (1 - α y) * (p : ℝ) ≠ 0 := (mul_pos (by linarith) hp_pos).ne'
        have h1α : 1 - α y ≠ 0 := by linarith
        field_simp [hden, h1α]
      linarith
    · have hα_gt : δ < α y := not_le.mp hα
      have hα_pos : 0 < α y := lt_of_le_of_lt hδ0 hα_gt
      have hcard_pos : (0 : ℝ) < ((B y).card : ℝ) := by
        dsimp only [α] at hα_pos
        exact (div_pos_iff_of_pos_right hp_pos).mp hα_pos
      have h1 : Finset.sum (B y) (μ y) = (α y - δ) / (1 - δ) := by
        have hcongr : Finset.sum (B y) (μ y) =
            Finset.sum (B y) (fun _ => (α y - δ) / ((1 - δ) * ((B y).card : ℝ))) := by
          apply Finset.sum_congr rfl
          intro x hx
          simp [μ, hα, hx]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        have hmul : ((B y).card : ℝ) * ((α y - δ) / ((1 - δ) * ((B y).card : ℝ))) =
            (α y - δ) / (1 - δ) := by
          rw [mul_div_assoc', mul_comm ((B y).card : ℝ) (α y - δ),
            mul_div_mul_right _ _ hcard_pos.ne']
        exact hmul
      have h2 : Finset.sum (Finset.univ.filter (fun x : Fin p => x ∉ B y)) (μ y) =
          (1 - α y) / (1 - δ) := by
        have hcongr : Finset.sum (Finset.univ.filter (fun x : Fin p => x ∉ B y)) (μ y) =
            Finset.sum (Finset.univ.filter (fun x : Fin p => x ∉ B y))
              (fun _ => 1 / ((1 - δ) * (p : ℝ))) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hnx : x ∉ B y := (Finset.mem_filter.mp hx).2
          simp [μ, hα, hnx]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard_compl y]
        field_simp [h1δ_pos.ne', hp_pos.ne']
      rw [h1, h2]
      field_simp [h1δ_pos.ne']
      ring
  have hμ_le : ∀ y : Fin M, ∀ x : Fin p, μ y x ≤ 1 / ((1 - δ) * (p : ℝ)) := by
    intro y x
    dsimp only [μ]
    split_ifs with hα hx
    · exact div_nonneg (by norm_num) h1δp_pos.le
    · apply one_div_le_one_div_of_le h1δp_pos
      exact mul_le_mul_of_nonneg_right (by linarith) hp_pos.le
    · have hα_gt : δ < α y := not_le.mp hα
      have hα_pos : 0 < α y := lt_of_le_of_lt hδ0 hα_gt
      have hcard_pos : (0 : ℝ) < ((B y).card : ℝ) := by
        dsimp only [α] at hα_pos
        exact (div_pos_iff_of_pos_right hp_pos).mp hα_pos
      have hcard_eq : ((B y).card : ℝ) = α y * (p : ℝ) := by
        dsimp only [α]; field_simp [hp_pos.ne']
      rw [hcard_eq]
      rw [div_le_div_iff₀ (mul_pos h1δ_pos (mul_pos hα_pos hp_pos)) h1δp_pos]
      nlinarith
    · exact le_rfl
  refine ⟨μ, hμ_nonneg, hμ_sum, hμ_le, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin M => y ∈ E₀)]
  have hE0_filt : Finset.univ.filter (fun y : Fin M => y ∈ E₀) = E₀ := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hE0_filt]
  have hpart1 : Finset.sum E₀ (fun y : Fin M => ν y * Finset.sum Finset.univ
      (fun x : Fin p => if y ∈ E₀ ∨ x ∈ B y ∨ (x, y) ∈ Ehi then μ y x else 0)) =
      Finset.sum E₀ ν := by
    apply Finset.sum_congr rfl
    intro y hy
    have hinner : Finset.sum Finset.univ
        (fun x : Fin p => if y ∈ E₀ ∨ x ∈ B y ∨ (x, y) ∈ Ehi then μ y x else 0) = 1 := by
      have hc : Finset.sum Finset.univ
          (fun x : Fin p => if y ∈ E₀ ∨ x ∈ B y ∨ (x, y) ∈ Ehi then μ y x else 0) =
          Finset.sum Finset.univ (μ y) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [hy, true_or, ↓reduceIte]
      rw [hc, hμ_sum y]
    rw [hinner, mul_one]
  rw [hpart1]
  have hpart2 : Finset.sum (Finset.univ.filter (fun y : Fin M => y ∉ E₀))
      (fun y : Fin M => ν y * Finset.sum Finset.univ
        (fun x : Fin p => if y ∈ E₀ ∨ x ∈ B y ∨ (x, y) ∈ Ehi then μ y x else 0)) ≤
      Finset.sum (Finset.univ.filter (fun y : Fin M => y ∉ E₀))
        (fun y : Fin M =>
          let αy : ℝ := ((B y).card : ℝ) / (p : ℝ)
          let b : ℝ := (Finset.sum Finset.univ (fun x : Fin p => if (x, y) ∈ Ehi then (1 : ℝ) else 0)) / (p : ℝ)
          ν y * (if αy ≤ δ then b / (1 - αy) else (αy - δ) / (1 - δ) + b / (1 - δ))) := by
    apply Finset.sum_le_sum
    intro y hy
    have hny : y ∉ E₀ := (Finset.mem_filter.mp hy).2
    apply mul_le_mul_of_nonneg_left _ (hν0 y)
    by_cases hα : α y ≤ δ
    · have hα' : ((B y).card : ℝ) / (p : ℝ) ≤ δ := hα
      rw [if_pos hα']
      have hstep : Finset.sum Finset.univ
          (fun x : Fin p => if y ∈ E₀ ∨ x ∈ B y ∨ (x, y) ∈ Ehi then μ y x else 0) ≤
          Finset.sum Finset.univ
            (fun x : Fin p => (if (x, y) ∈ Ehi then (1 : ℝ) else 0) / ((1 - α y) * (p : ℝ))) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hxB : x ∈ B y
        · have hzero : μ y x = 0 := by simp [μ, hα, hxB]
          simp only [hny, false_or, hxB, true_or, ↓reduceIte, hzero]
          have h1α : 0 < 1 - α y := by linarith
          split_ifs
          · exact div_nonneg (by norm_num) (mul_nonneg h1α.le hp_pos.le)
          · simp
        · by_cases hxE : (x, y) ∈ Ehi
          · simp only [hny, false_or, hxB, hxE, ↓reduceIte]
            simp [μ, hα, hxB]
          · simp only [hny, false_or, hxB, hxE, or_self, ↓reduceIte]
            simp
      refine hstep.trans_eq ?_
      rw [← Finset.sum_div]
      dsimp only [α]
      field_simp [hp_pos.ne', (show 1 - ((B y).card : ℝ) / (p : ℝ) ≠ 0 by linarith)]
    · have hα' : ¬ ((B y).card : ℝ) / (p : ℝ) ≤ δ := hα
      rw [if_neg hα']
      have hα_gt : δ < α y := not_le.mp hα
      have hα_pos : 0 < α y := lt_of_le_of_lt hδ0 hα_gt
      have hcard_pos : (0 : ℝ) < ((B y).card : ℝ) := by
        dsimp only [α] at hα_pos
        exact (div_pos_iff_of_pos_right hp_pos).mp hα_pos
      have hstep : Finset.sum Finset.univ
          (fun x : Fin p => if y ∈ E₀ ∨ x ∈ B y ∨ (x, y) ∈ Ehi then μ y x else 0) ≤
          Finset.sum Finset.univ (fun x : Fin p => if x ∈ B y then μ y x else 0) +
          Finset.sum Finset.univ
            (fun x : Fin p => (if (x, y) ∈ Ehi then (1 : ℝ) else 0) / ((1 - δ) * (p : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro x _
        by_cases hxB : x ∈ B y
        · simp only [hny, false_or, hxB, true_or, ↓reduceIte]
          have hnn : 0 ≤ (if (x, y) ∈ Ehi then (1 : ℝ) else 0) / ((1 - δ) * (p : ℝ)) := by
            split_ifs
            · exact div_nonneg (by norm_num) h1δp_pos.le
            · simp
          linarith
        · by_cases hxE : (x, y) ∈ Ehi
          · simp only [hny, false_or, hxB, hxE, ↓reduceIte, zero_add]
            simp [μ, hα, hxB]
          · simp only [hny, false_or, hxB, hxE, or_self, ↓reduceIte]
            simp
      have hBsum : Finset.sum Finset.univ (fun x : Fin p => if x ∈ B y then μ y x else 0) =
          (α y - δ) / (1 - δ) := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter (fun x : Fin p => x ∈ B y)) = B y := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hfilt]
        have hcongr : Finset.sum (B y) (μ y) =
            Finset.sum (B y) (fun _ => (α y - δ) / ((1 - δ) * ((B y).card : ℝ))) := by
          apply Finset.sum_congr rfl
          intro x hx
          simp only [μ, hα, hx, ↓reduceIte]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        have hmul : ((B y).card : ℝ) * ((α y - δ) / ((1 - δ) * ((B y).card : ℝ))) =
            (α y - δ) / (1 - δ) := by
          rw [mul_div_assoc', mul_comm ((B y).card : ℝ) (α y - δ),
            mul_div_mul_right _ _ hcard_pos.ne']
        exact hmul
      refine hstep.trans_eq ?_
      rw [hBsum, ← Finset.sum_div]
      dsimp only [α]
      field_simp [hp_pos.ne', h1δ_pos.ne']
  linarith
