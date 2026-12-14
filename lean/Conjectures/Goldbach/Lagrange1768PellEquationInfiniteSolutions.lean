import Mathlib.NumberTheory.Pell

theorem Conjectures.Goldbach.Lagrange1768PellEquationInfiniteSolutions : (letI := Classical.propDecidable;
∀ (d : ℕ), (∀ k : ℕ, k ^ 2 ≠ d) →
  ∀ (M : ℕ), ∃ (x y : ℕ), M < y ∧ (x : ℤ) ^ 2 - (d : ℤ) * (y : ℤ) ^ 2 = 1) := by
  intro d hd M
  have hd0 : d ≠ 0 := by
    have h : 0 ≠ d := by simpa using hd 0
    exact h.symm
  have hd1 : d ≠ 1 := by
    have h : 1 ≠ d := by simpa using hd 1
    exact h.symm
  have hd2 : 2 ≤ d := by omega
  have hnsq : ¬ IsSquare (d : ℤ) := by
    rintro ⟨z, hz⟩
    have hk : (z.natAbs : ℤ) ^ 2 = (d : ℤ) := by
      rw [Int.natAbs_sq, pow_two]
      exact hz.symm
    exact hd z.natAbs (by exact_mod_cast hk)
  obtain ⟨x, y, hxy, hy⟩ := Pell.exists_of_not_isSquare (by omega : (0 : ℤ) < d) hnsq
  let X := x.natAbs
  let Y := y.natAbs
  have hXY : (X : ℤ) ^ 2 - (d : ℤ) * (Y : ℤ) ^ 2 = 1 := by
    rw [Int.natAbs_sq x, Int.natAbs_sq y]
    exact hxy
  have hY1 : 1 ≤ Y := Int.natAbs_pos.mpr hy
  have hX2 : 2 ≤ X := by
    have hYpos : (1 : ℤ) ≤ (Y : ℤ) := by exact_mod_cast hY1
    have hXgt : (1 : ℤ) < (X : ℤ) := by
      have hEq : (X : ℤ) ^ 2 = 1 + (d : ℤ) * (Y : ℤ) ^ 2 := by linarith [hXY]
      nlinarith
    exact_mod_cast hXgt
  let P : ℕ → ℕ × ℕ := fun n =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (1, 0)
      (fun _ q => (q.1 * X + d * q.2 * Y, q.1 * Y + q.2 * X)) n
  have hP0 : P 0 = (1, 0) := rfl
  have hPs : ∀ n, P (n + 1) =
      ((P n).1 * X + d * (P n).2 * Y, (P n).1 * Y + (P n).2 * X) := fun _ => rfl
  have hX1 : 1 ≤ X := by omega
  have hnorm : ∀ n, ((P n).1 : ℤ) ^ 2 - (d : ℤ) * ((P n).2 : ℤ) ^ 2 = 1 := by
    intro n
    induction n with
    | zero =>
      rw [hP0]
      norm_num
    | succ n ih =>
      rw [hPs n]
      have hcalc :
          (((P n).1 * X + d * (P n).2 * Y : ℕ) : ℤ) ^ 2 -
              (d : ℤ) * (((P n).1 * Y + (P n).2 * X : ℕ) : ℤ) ^ 2 =
            (((P n).1 : ℤ) ^ 2 - (d : ℤ) * ((P n).2 : ℤ) ^ 2) *
              ((X : ℤ) ^ 2 - (d : ℤ) * (Y : ℤ) ^ 2) := by
        push_cast
        ring
      rw [hcalc, ih, hXY]
      ring
  have hxpos : ∀ n, 1 ≤ (P n).1 := by
    intro n
    induction n with
    | zero => rw [hP0]
    | succ n ih =>
      rw [hPs n]
      have h1 : 1 ≤ (P n).1 * X :=
        le_trans ih (Nat.le_mul_of_pos_right _ hX1)
      omega
  have hygrow : ∀ n, n ≤ (P n).2 := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [hPs n]
      have ha : 1 ≤ (P n).1 := hxpos n
      have hstep : (P n).2 + 1 ≤ (P n).1 * Y + (P n).2 * X := by
        have h1 : 1 ≤ (P n).1 * Y := Nat.mul_pos ha hY1
        have h2 : (P n).2 ≤ (P n).2 * X := Nat.le_mul_of_pos_right _ hX1
        omega
      omega
  refine ⟨(P (M + 1)).1, (P (M + 1)).2, ?_, hnorm (M + 1)⟩
  have hgrowth := hygrow (M + 1)
  omega
