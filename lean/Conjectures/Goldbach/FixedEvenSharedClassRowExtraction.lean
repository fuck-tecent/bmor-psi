import Mathlib


theorem Conjectures.Goldbach.FixedEvenSharedClassRowExtraction : (by
  classical
  exact ∀ (n : ℕ) (h : Fin n → ℕ) (μ : Fin n → ℝ)
    (x : (b : Fin n) → Fin (h b) → ℝ) (D : Finset (Fin n)) (C : ℝ),
    1.33345 < C → (∀ b, 0 < h b) → (∀ b, 0 ≤ μ b) →
    (∀ b i, x b i ≤ C) →
    let T := fun b => (∑ i, x b i) / (h b : ℝ)
    (∑ b, μ b * T b) > 1.33345 * (∑ b, μ b) + C * (∑ b ∈ D, μ b) →
    ∃ b, b ∉ D ∧ 0 < μ b ∧ 1.33345 < T b ∧
      0.00005 / (C - 1.3334) ≤
        (((Finset.univ.filter (fun i : Fin (h b) => 1.3334 < x b i)).card : ℝ) / (h b : ℝ))) := by
  classical
  intro n h μ x D C hC hh hm hx T hsum
  have hav (b : Fin n) : T b ≤ C := by
    have hp : 0 < (h b : ℝ) := by exact_mod_cast hh b
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ ∑ _i : Fin (h b), C := Finset.sum_le_sum fun i _ => hx b i
      _ = _ := by simp [mul_comm]
  have hex : ∃ b, b ∉ D ∧ 0 < μ b ∧ 1.33345 < T b := by
    by_contra! hn
    apply (not_le.mpr hsum)
    have ed : (∑ b ∈ D, C * μ b) = ∑ b, if b ∈ D then C * μ b else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [Finset.mul_sum, Finset.mul_sum, ed, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    split_ifs with hb
    · have hu := mul_le_mul_of_nonneg_left (hav b) (hm b)
      linarith [hm b]
    · rcases (hm b).eq_or_lt with hz|hp
      · simp [← hz]
      · have hu := mul_le_mul_of_nonneg_left (hn b hb hp) (hm b)
        linarith
  obtain ⟨b,hb,hmb,ht⟩ := hex
  refine ⟨b,hb,hmb,ht,?_⟩
  have hp : 0 < (h b : ℝ) := by exact_mod_cast hh b
  have hc : 0 < C - 1.3334 := by linarith
  have e := (lt_div_iff₀ hp).mp ht
  have a : (∑ i, x b i) ≤ ∑ i, ((1.3334 : ℝ) + if 1.3334 < x b i then C - 1.3334 else 0) := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · linarith [hx b i]
    · linarith
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at a
  apply (div_le_div_iff₀ hc hp).mpr
  linarith
