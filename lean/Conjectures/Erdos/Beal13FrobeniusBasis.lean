import Mathlib

private lemma beal13_mul_eq_zero_of_castHom_eq_zero
    (x y : ZMod 169)
    (hx : ZMod.castHom (by norm_num : 13 ∣ 169) (ZMod 13) x = 0)
    (hy : ZMod.castHom (by norm_num : 13 ∣ 169) (ZMod 13) y = 0) :
    x * y = 0 := by
  have hx' : ((x.val : ℕ) : ZMod 13) = 0 := by
    rw [← map_natCast (ZMod.castHom (by norm_num : 13 ∣ 169) (ZMod 13)) x.val,
      ZMod.natCast_zmod_val, hx]
  have hy' : ((y.val : ℕ) : ZMod 13) = 0 := by
    rw [← map_natCast (ZMod.castHom (by norm_num : 13 ∣ 169) (ZMod 13)) y.val,
      ZMod.natCast_zmod_val, hy]
  have hdx : 13 ∣ x.val := (ZMod.natCast_eq_zero_iff x.val 13).mp hx'
  have hdy : 13 ∣ y.val := (ZMod.natCast_eq_zero_iff y.val 13).mp hy'
  have hmul : 169 ∣ x.val * y.val := by
    have h := mul_dvd_mul hdx hdy
    norm_num at h
    exact h
  have hcast : (((x.val * y.val : ℕ) : ZMod 169)) = 0 :=
    (ZMod.natCast_eq_zero_iff (x.val * y.val) 169).mpr hmul
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
  exact hcast

theorem Conjectures.Erdos.Beal13FrobeniusBasis : (
by
  classical
  exact
    letI : Fact (Nat.Prime 13) := ⟨by decide⟩
    let red := ZMod.castHom (by norm_num : 13 ∣ 169) (ZMod 13)
    ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 169),
    let Δ := M.trace^2 - 4 * M.det
    red Δ = 0 → Δ ≠ 0 →
    let F := M.map red
    let a : ZMod 13 := F.trace / 2
    let N := F - Matrix.scalar (Fin 2) a
    let J : Matrix (Fin 2) (Fin 2) (ZMod 13) := !![a,1;0,a]
    let B := fun Q : Fin 2 → ZMod 13 =>
      (Matrix.of ![N.mulVec Q, Q]).transpose
    N ≠ 0 ∧ N^2 = 0 ∧
    (∃ Q, N.mulVec Q ≠ 0) ∧
    (∀ Q, N.mulVec Q ≠ 0 → (B Q).det ≠ 0 ∧ F * B Q = B Q * J) ∧
    (∀ Q R, N.mulVec Q ≠ 0 → N.mulVec R ≠ 0 →
      IsSquare ((B R).det / (B Q).det))
) := by
  classical
  have h2 : (2 : ZMod 13) ≠ 0 := by decide
  have h4 : (4 : ZMod 13) ≠ 0 := by decide
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  intro red M Δ hredΔ hΔ F a N J B
  have hΔ_eq : Δ = (M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1 * M 1 0) := by
    simp only [Δ, Matrix.trace_fin_two, Matrix.det_fin_two]
    ring
  have hred_disc : (red (M 0 0) - red (M 1 1)) ^ 2 + 4 * (red (M 0 1) * red (M 1 0)) = 0 := by
    have h0 := hredΔ
    rw [hΔ_eq] at h0
    simpa [map_add, map_sub, map_mul, map_pow, map_ofNat] using h0
  have ha_mul : 2 * a = red (M 0 0) + red (M 1 1) := by
    simp only [a, F, Matrix.trace_fin_two, Matrix.map_apply]
    exact mul_div_cancel₀ _ h2
  have hn00 : N 0 0 = red (M 0 0) - a := by
    simp [N, F, Matrix.scalar_apply]
  have hn01 : N 0 1 = red (M 0 1) := by
    simp [N, F, Matrix.scalar_apply]
  have hn10 : N 1 0 = red (M 1 0) := by
    simp [N, F, Matrix.scalar_apply]
  have hn11 : N 1 1 = -(N 0 0) := by
    have h1 : N 1 1 = red (M 1 1) - a := by simp [N, F, Matrix.scalar_apply]
    rw [h1, hn00]
    linear_combination -ha_mul
  have h2n00 : 2 * N 0 0 = red (M 0 0) - red (M 1 1) := by
    rw [hn00]
    linear_combination -ha_mul
  have hndet : (N 0 0) ^ 2 + N 0 1 * N 1 0 = 0 := by
    have hmul : (4 : ZMod 13) * ((N 0 0) ^ 2 + N 0 1 * N 1 0) = 0 := by
      calc
        (4 : ZMod 13) * ((N 0 0) ^ 2 + N 0 1 * N 1 0)
            = (2 * N 0 0) ^ 2 + 4 * (N 0 1 * N 1 0) := by ring
        _ = (red (M 0 0) - red (M 1 1)) ^ 2 + 4 * (red (M 0 1) * red (M 1 0)) := by
            rw [h2n00, hn01, hn10]
        _ = 0 := hred_disc
    exact (mul_eq_zero.mp hmul).resolve_left h4
  have hN_ne : N ≠ 0 := by
    intro hN0
    have h00 : N 0 0 = 0 := by simpa using congrFun (congrFun hN0 0) 0
    have h01 : N 0 1 = 0 := by simpa using congrFun (congrFun hN0 0) 1
    have h10 : N 1 0 = 0 := by simpa using congrFun (congrFun hN0 1) 0
    have hdiff0 : red (M 0 0 - M 1 1) = 0 := by
      rw [map_sub, ← h2n00, h00, mul_zero]
    have hm01 : red (M 0 1) = 0 := by rwa [← hn01]
    have hm10 : red (M 1 0) = 0 := by rwa [← hn10]
    have hsq : (M 0 0 - M 1 1) ^ 2 = 0 := by
      rw [sq]
      exact beal13_mul_eq_zero_of_castHom_eq_zero _ _ hdiff0 hdiff0
    have hprod : M 0 1 * M 1 0 = 0 :=
      beal13_mul_eq_zero_of_castHom_eq_zero _ _ hm01 hm10
    apply hΔ
    rw [hΔ_eq, hsq, hprod]
    ring
  have hN_sq : N ^ 2 = 0 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hn11]
    · linear_combination hndet
    · ring
    · ring
    · linear_combination hndet
  have h_exists_Q : ∃ Q : Fin 2 → ZMod 13, N.mulVec Q ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hN_ne
    ext i j
    fin_cases j
    · have h0 := congrFun (hnone ![1, 0]) i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · have h1 := congrFun (hnone ![0, 1]) i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have hdet_sq0 : ∀ Q : Fin 2 → ZMod 13, (N.mulVec Q 0) ^ 2 = N 0 1 * (B Q).det := by
    intro Q
    simp only [B, Matrix.det_fin_two, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, hn11]
    linear_combination (Q 0) ^ 2 * hndet
  have hdet_sq1 : ∀ Q : Fin 2 → ZMod 13, (N.mulVec Q 1) ^ 2 = -(N 1 0) * (B Q).det := by
    intro Q
    simp only [B, Matrix.det_fin_two, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, hn11]
    linear_combination (Q 1) ^ 2 * hndet
  have hdet_ne : ∀ Q : Fin 2 → ZMod 13, N.mulVec Q ≠ 0 → (B Q).det ≠ 0 := by
    intro Q hQ hdet0
    apply hQ
    ext i
    fin_cases i
    · have hsq0 := hdet_sq0 Q
      rw [hdet0, mul_zero] at hsq0
      exact sq_eq_zero_iff.mp hsq0
    · have hsq1 := hdet_sq1 Q
      rw [hdet0, mul_zero] at hsq1
      exact sq_eq_zero_iff.mp hsq1
  have hFB : ∀ Q : Fin 2 → ZMod 13, F * B Q = B Q * J := by
    intro Q
    have hF_eq : F = N + Matrix.scalar (Fin 2) a := by
      simp [N]
    have hN2Q0 : (N.mulVec (N.mulVec Q)) 0 = 0 := by
      rw [Matrix.mulVec_mulVec, ← sq, hN_sq]
      simp
    have hN2Q1 : (N.mulVec (N.mulVec Q)) 1 = 0 := by
      rw [Matrix.mulVec_mulVec, ← sq, hN_sq]
      simp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [hF_eq, B, J, Matrix.mul_apply, Matrix.add_apply, Matrix.scalar_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue,
        ite_true, ite_false, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero]
    · have := hN2Q0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this ⊢
      linear_combination this
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · have := hN2Q1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this ⊢
      linear_combination this
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  have hisSq : ∀ Q R : Fin 2 → ZMod 13, N.mulVec Q ≠ 0 → N.mulVec R ≠ 0 →
      IsSquare ((B R).det / (B Q).det) := by
    intro Q R hQ _
    have hBQ_ne : (B Q).det ≠ 0 := hdet_ne Q hQ
    by_cases h0 : N.mulVec Q 0 ≠ 0
    · have hn01_ne : N 0 1 ≠ 0 := by
        intro hz
        have hsq := hdet_sq0 Q
        rw [hz, zero_mul] at hsq
        exact h0 (sq_eq_zero_iff.mp hsq)
      refine ⟨N.mulVec R 0 / N.mulVec Q 0, ?_⟩
      have hsqQ := hdet_sq0 Q
      have hsqR := hdet_sq0 R
      field_simp [hBQ_ne, h0]
      apply mul_left_cancel₀ hn01_ne
      calc
        N 0 1 * ((B R).det * (N.mulVec Q 0) ^ 2)
            = (N 0 1 * (B R).det) * (N.mulVec Q 0) ^ 2 := by ring
        _ = (N.mulVec R 0) ^ 2 * (N 0 1 * (B Q).det) := by rw [← hsqR, hsqQ]
        _ = N 0 1 * ((B Q).det * (N.mulVec R 0) ^ 2) := by ring
    · push Not at h0
      have h1 : N.mulVec Q 1 ≠ 0 := by
        intro h1z
        apply hQ
        ext i
        fin_cases i
        · exact h0
        · exact h1z
      have hn10_ne : -(N 1 0) ≠ 0 := by
        intro hz
        have hsq := hdet_sq1 Q
        rw [hz, zero_mul] at hsq
        exact h1 (sq_eq_zero_iff.mp hsq)
      refine ⟨N.mulVec R 1 / N.mulVec Q 1, ?_⟩
      have hsqQ := hdet_sq1 Q
      have hsqR := hdet_sq1 R
      field_simp [hBQ_ne, h1]
      apply mul_left_cancel₀ hn10_ne
      calc
        -(N 1 0) * ((B R).det * (N.mulVec Q 1) ^ 2)
            = (-(N 1 0) * (B R).det) * (N.mulVec Q 1) ^ 2 := by ring
        _ = (N.mulVec R 1) ^ 2 * (-(N 1 0) * (B Q).det) := by rw [← hsqR, hsqQ]
        _ = -(N 1 0) * ((B Q).det * (N.mulVec R 1) ^ 2) := by ring
  exact ⟨hN_ne, hN_sq, h_exists_Q, fun Q hQ => ⟨hdet_ne Q hQ, hFB Q⟩, hisSq⟩
