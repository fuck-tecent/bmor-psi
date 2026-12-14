import Conjectures.Goldbach.R20MatrixHuWeiCriterion
import Mathlib.Data.Nat.Prime.Basic

-- The public Hu–Wei criterion reduces the scalar matrix to one divisibility.
-- The one-dimensional case instead follows by taking the only entry.
theorem Conjectures.Goldbach.AlgfMatrixOddDimScalarGoldbachEquiv : (by
  classical
  exact ∀ (k m : ℕ), 3 ≤ m →
    ((∃ (X Y : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℤ) (p q : ℕ),
      p.Prime ∧ q.Prime ∧ p + q < 4 * m ∧
      X + Y = ((2 * m : ℤ) • (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℤ)) ∧
      X.det = (p : ℤ) ∧ Y.det = (q : ℤ)) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m))) := by
  classical
  intro k m hm
  cases k with
  | zero =>
    constructor
    · rintro ⟨X, Y, p, q, hp, hq, _, hsum, hx, hy⟩
      refine ⟨p, q, hp, hq, ?_⟩
      change Matrix (Fin 1) (Fin 1) ℤ at X Y
      rw [Matrix.det_fin_one] at hx hy
      have he := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℤ => A 0 0) hsum
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, hx, hy] at he
      omega
    · rintro ⟨p, q, hp, hq, hpq⟩
      refine ⟨(p : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ), (q : ℤ) • 1, p, q,
        hp, hq, by omega, ?_, ?_, ?_⟩
      · rw [← add_smul, show (p : ℤ) + (q : ℤ) = 2 * (m : ℤ) by omega]
      · change ((p : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ)).det = (p : ℤ)
        rw [Matrix.det_fin_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      · change ((q : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ)).det = (q : ℤ)
        rw [Matrix.det_fin_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  | succ l =>
    let n := 2 * (l + 1) + 1
    let A := (2 * (m : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ)
    let g := Finset.univ.gcd (fun x : Fin n × Fin n => A x.1 x.2)
    have h1 : g ∣ 2 * (m : ℤ) := by
      let i : Fin n := ⟨0, by unfold n; omega⟩
      have h := Finset.gcd_dvd (f := fun x : Fin n × Fin n => A x.1 x.2)
        (Finset.mem_univ (i, i))
      change g ∣ A i i at h
      have he : A i i = 2 * (m : ℤ) := by
        simp only [A, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [he] at h
      exact h
    have h2 : 2 * (m : ℤ) ∣ g := by
      refine Finset.dvd_gcd (fun x _ => ?_)
      simp only [A, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      exact dvd_mul_right _ _
    have hn : (-1 : ℤ) ^ n = -1 := by
      rw [show n = 2 * (l + 1) + 1 from rfl, pow_succ, pow_mul]
      norm_num
    have hc := Conjectures.Goldbach.R20MatrixHuWeiCriterion n (by unfold n; omega) A
    constructor
    · rintro ⟨X, Y, p, q, hp, hq, hlt, hsum, hx, hy⟩
      have hd := (hc p q).mp ⟨X, Y, hsum, hx, hy⟩
      rw [hn, neg_one_mul, sub_neg_eq_add] at hd
      have hdiv : 2 * m ∣ p + q := by exact_mod_cast dvd_trans h2 hd
      have hlo := Nat.le_of_dvd (Nat.add_pos_left hp.pos q) hdiv
      have hmod : 2 * m ∣ (p + q) - 2 * m := Nat.dvd_sub hdiv (dvd_refl _)
      refine ⟨p, q, hp, hq, ?_⟩
      by_contra hne
      have := Nat.le_of_dvd (by omega) hmod
      omega
    · rintro ⟨p, q, hp, hq, hpq⟩
      have hd : g ∣ (p : ℤ) - (-1 : ℤ) ^ n * (q : ℤ) := by
        rw [hn, neg_one_mul, sub_neg_eq_add, show (p : ℤ) + (q : ℤ) = 2 * (m : ℤ) by omega]
        exact h1
      obtain ⟨X, Y, hsum, hx, hy⟩ := (hc p q).mpr hd
      exact ⟨X, Y, p, q, hp, hq, by omega, hsum, hx, hy⟩
