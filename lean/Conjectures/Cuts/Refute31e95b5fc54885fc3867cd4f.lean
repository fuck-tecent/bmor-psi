import Mathlib

-- A positive definite integral binary form has positive integral value at (1,-1).
private theorem value_pos (X : Matrix (Fin 2) (Fin 2) ℤ)
    (h : X.transpose = X) (hx : 0 < X 0 0) (hd : 0 < X.det) :
    0 < X 0 0 + X 1 1 - 2 * X 0 1 := by
  have hh : X 1 0 = X 0 1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
  rw [Matrix.det_fin_two,hh] at hd
  apply pos_of_mul_pos_right _ hx.le
  nlinarith only [hd,sq_nonneg (X 0 0 - X 0 1)]

theorem Conjectures.Cuts.Refute31e95b5fc54885fc3867cd4f : ¬ (by
  classical
  exact ∃ D₀ : ℕ, ∀ A : Matrix (Fin 2) (Fin 2) ℤ,
    A.transpose = A → 4 ≤ A 0 0 → 4 ≤ A 1 1 → (D₀ : ℤ) ≤ A.det →
    ∃ (X Y : Matrix (Fin 2) (Fin 2) ℤ) (p q : ℕ),
      X.transpose = X ∧ Y.transpose = Y ∧
      0 < X 0 0 ∧ 0 < Y 0 0 ∧
      p.Prime ∧ q.Prime ∧
      X.det = (p : ℤ) ∧ Y.det = (q : ℤ) ∧
      X + Y = A) := by
  classical
  rintro ⟨D,H⟩
  let t : ℤ := (D : ℤ) + 4
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![t+1,t;t,t]
  have ht : 4 ≤ t := by unfold t; omega
  have he : A.det = t := by simp [A,Matrix.det_fin_two];ring
  obtain ⟨X,Y,p,q,hX,hY,hx,hy,hp,hq,hpX,hqY,hs⟩ := H A (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (show 4 ≤ t+1 by omega) ht (by rw [he];unfold t;omega)
  have PX := value_pos X hX hx (by rw [hpX];exact_mod_cast hp.pos)
  have PY := value_pos Y hY hy (by rw [hqY];exact_mod_cast hq.pos)
  have v (i j : Fin 2) : X i j + Y i j = A i j :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M i j) hs
  have a : X 0 0 + Y 0 0 = t+1 := v 0 0
  have b : X 0 1 + Y 0 1 = t := v 0 1
  have c : X 1 1 + Y 1 1 = t := v 1 1
  omega
