import Mathlib

theorem Conjectures.Goldbach.AnfSparsePsBinarySubcriticalObstruction : (by
  classical
  exact
    ∀ c : ℝ, 2 < c →
      ∀ ε : ℝ, 0 < ε →
        ∃ X₀ : ℕ, 2 ≤ X₀ ∧
          ∀ X : ℕ, X₀ ≤ X →
            (((Finset.Icc 2 X).filter (fun n =>
              ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧
                (⌊(m₁ : ℝ) ^ c⌋₊).Prime ∧ (⌊(m₂ : ℝ) ^ c⌋₊).Prime ∧
                2 * n = ⌊(m₁ : ℝ) ^ c⌋₊ + ⌊(m₂ : ℝ) ^ c⌋₊)).card : ℝ) ≤
              ε * (X : ℝ)) := by
  classical
  intro c hc ε hε
  have hc_pos : 0 < c := by linarith
  let a : ℝ := c⁻¹
  have ha : a + a < 1 := by
    change c⁻¹ + c⁻¹ < 1
    rw [← two_mul, ← div_eq_mul_inv]
    exact (div_lt_iff₀ hc_pos).2 (by simpa using hc)
  have hlim := tendsto_rpow_neg_atTop (show 0 < 1 - (a + a) by linarith)
  have hevent := hlim.eventually_lt_const (show 0 < ε / 3 by positivity)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 hevent
  obtain ⟨N, hN⟩ := exists_nat_ge R
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro X hX
  have hNX : N ≤ X := (le_max_right _ _).trans hX
  have h2X : 2 ≤ X := (le_max_left _ _).trans hX
  have hXreal : (2 : ℝ) ≤ X := by exact_mod_cast h2X
  let Y : ℝ := 3 * (X : ℝ)
  have hYpos : 0 < Y := by dsimp [Y]; linarith
  have hRY : R ≤ Y := by
    have hNXreal : (N : ℝ) ≤ X := by exact_mod_cast hNX
    dsimp [Y]
    linarith
  have hsmall : Y ^ (a + a - 1) < ε / 3 := by
    rw [show a + a - 1 = -(1 - (a + a)) by ring]
    exact hR Y hRY
  let B : ℕ := ⌊Y ^ a⌋₊
  let S := Finset.Icc 1 B
  let value (m : ℕ) : ℕ := ⌊(m : ℝ) ^ c⌋₊
  have hmem (m : ℕ) (hm : 1 ≤ m) (hmX : value m ≤ 2 * X) : m ∈ S := by
    have hcast : (value m : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hmX
    have hfloor : (m : ℝ) ^ c < (value m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow : (m : ℝ) ^ c < Y := by dsimp only [Y]; linarith
    have hroot : (m : ℝ) < Y ^ a :=
      (Real.lt_rpow_inv_iff_of_pos (Nat.cast_nonneg m) hYpos.le hc_pos).2 hpow
    exact Finset.mem_Icc.mpr ⟨hm, Nat.le_floor hroot.le⟩
  let A := (Finset.Icc 2 X).filter (fun n =>
    ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ (value m₁).Prime ∧ (value m₂).Prime ∧
      2 * n = value m₁ + value m₂)
  let target (p : ℕ × ℕ) := (value p.1 + value p.2) / 2
  have hsub : A ⊆ (S.product S).image target := by
    intro n hn
    obtain ⟨hnIcc, m₁, m₂, hm₁, hm₂, _, _, heq⟩ := Finset.mem_filter.mp hn
    have hnX := (Finset.mem_Icc.mp hnIcc).2
    have hm₁X : value m₁ ≤ 2 * X := by omega
    have hm₂X : value m₂ ≤ 2 * X := by omega
    refine Finset.mem_image.mpr ⟨(m₁, m₂), Finset.mem_product.mpr
      ⟨hmem m₁ hm₁ hm₁X, hmem m₂ hm₂ hm₂X⟩, ?_⟩
    change (value m₁ + value m₂) / 2 = n
    rw [← heq]
    omega
  have hScard : S.card = B := by simp [S, Nat.card_Icc]
  have hcard : A.card ≤ B * B := by
    calc
      A.card ≤ ((S.product S).image target).card := Finset.card_le_card hsub
      _ ≤ (S.product S).card := Finset.card_image_le
      _ = S.card * S.card := Finset.card_product S S
      _ = B * B := by rw [hScard]
  have hB : (B : ℝ) ≤ Y ^ a := Nat.floor_le (Real.rpow_nonneg hYpos.le _)
  change (A.card : ℝ) ≤ ε * (X : ℝ)
  calc
    (A.card : ℝ) ≤ (B : ℝ) * (B : ℝ) := by exact_mod_cast hcard
    _ ≤ Y ^ a * Y ^ a :=
      mul_le_mul hB hB (Nat.cast_nonneg B) (Real.rpow_nonneg hYpos.le _)
    _ = Y ^ (a + a - 1) * Y := by
      rw [← Real.rpow_add hYpos, ← Real.rpow_add_one hYpos.ne']
      congr 1
      ring
    _ ≤ (ε / 3) * Y := mul_le_mul_of_nonneg_right hsmall.le hYpos.le
    _ = ε * (X : ℝ) := by dsimp [Y]; ring
