import Conjectures.Goldbach.R20MatrixHuWeiCriterion

theorem Conjectures.Goldbach.R20MatrixHuWeiScalar : (by
    classical
    exact ∀ (c p q : ℤ),
      (∃ X Y : Matrix (Fin 2) (Fin 2) ℤ,
        X + Y = c • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧ X.det = p ∧ Y.det = q) ↔
      c.natAbs ∣ (p - q).natAbs) := by
  classical
  intro c p q
  rw [Conjectures.Goldbach.R20MatrixHuWeiCriterion 2 (le_refl 2)
    (c • (1 : Matrix (Fin 2) (Fin 2) ℤ)) p q]
  have h1 : Finset.univ.gcd (fun x : Fin 2 × Fin 2 =>
      (c • (1 : Matrix (Fin 2) (Fin 2) ℤ)) x.1 x.2) ∣ c := by
    have h00 := Finset.gcd_dvd (f := fun x : Fin 2 × Fin 2 =>
      (c • (1 : Matrix (Fin 2) (Fin 2) ℤ)) x.1 x.2) (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2)))
    simpa [Matrix.smul_apply, Matrix.one_apply] using h00
  have h2 : c ∣ Finset.univ.gcd (fun x : Fin 2 × Fin 2 =>
      (c • (1 : Matrix (Fin 2) (Fin 2) ℤ)) x.1 x.2) := by
    refine Finset.dvd_gcd (fun x _ => ?_)
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hpow : p - (-1 : ℤ) ^ 2 * q = p - q := by ring
  rw [hpow, Int.natAbs_dvd_natAbs]
  exact ⟨fun h => dvd_trans h2 h, fun h => dvd_trans h1 h⟩
