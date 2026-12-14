import Mathlib

theorem Conjectures.Goldbach.AgfMatNilpotentPlusPrimeNonscalarGcdObstruction : (by
  classical
  exact ∀ (A N X : Matrix (Fin 2) (Fin 2) ℤ) (d : ℤ),
    N ^ 2 = 0 →
    N + X = A →
    d ∣ (A 0 0 - A 1 1) → d ∣ A 0 1 → d ∣ A 1 0 →
    d ∣ (X.det - A.det)) := by
  intro A N X d hN hNX h1 h2 h3
  have hX : X = A - N := by
    rw [← hNX]
    abel
  subst hX
  have e00 := congrFun (congrFun hN 0) 0
  have e01 := congrFun (congrFun hN 0) 1
  have e10 := congrFun (congrFun hN 1) 0
  have e11 := congrFun (congrFun hN 1) 1
  simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at e00 e01 e10 e11
  have htr : N 0 0 + N 1 1 = 0 := by
    by_contra hne
    have hb : N 0 1 = 0 := by
      have hm : N 0 1 * (N 0 0 + N 1 1) = 0 := by linear_combination e01
      rcases mul_eq_zero.mp hm with h | h
      · exact h
      · exact absurd h hne
    have hc : N 1 0 = 0 := by
      have hm : N 1 0 * (N 0 0 + N 1 1) = 0 := by linear_combination e10
      rcases mul_eq_zero.mp hm with h | h
      · exact h
      · exact absurd h hne
    have h00 : N 0 0 * N 0 0 = 0 := by linear_combination e00 - N 1 0 * hb
    have h11 : N 1 1 * N 1 1 = 0 := by linear_combination e11 - N 0 1 * hc
    have ha := mul_self_eq_zero.mp h00
    have hd := mul_self_eq_zero.mp h11
    exact hne (by omega)
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  obtain ⟨w, hw⟩ := h3
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply]
  exact ⟨N 0 0 * u + v * N 1 0 + w * N 0 1, by
    linear_combination (N 0 0 - A 0 0) * htr + N 0 0 * hu - e00 + N 1 0 * hv + N 0 1 * hw⟩
