import Mathlib

theorem Conjectures.Goldbach.AgocMatSlthreeZeroObstructionAndGcdSumLaw : (by
  classical
  exact
    (¬ ∃ X Y : Matrix (Fin 3) (Fin 3) ℤ,
      Matrix.trace X = 0 ∧ Matrix.trace Y = 0 ∧
      0 < X.det ∧ 0 < Y.det ∧ X + Y = 0) ∧
    (∀ (d : ℤ) (B X Y : Matrix (Fin 3) (Fin 3) ℤ),
      X + Y = d • B → d ∣ (X.det + Y.det))) := by
  constructor
  · rintro ⟨X, Y, _, _, hx, hy, h⟩
    have e : X = -Y := eq_neg_of_add_eq_zero_left h
    rw [e, Matrix.det_neg, Fintype.card_fin] at hx
    norm_num at hx
    omega
  · intro d B X Y h
    let I : Ideal ℤ := Ideal.span {d}
    let f := Ideal.Quotient.mk I
    have hd : f d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have e : X.map f = -Y.map f := by
      apply eq_neg_of_add_eq_zero_left
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M i j) h
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
      simp only [Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply, ← map_add, hij, map_mul, hd, zero_mul]
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
    change f (X.det + Y.det) = 0
    change f.mapMatrix X = -f.mapMatrix Y at e
    rw [map_add, f.map_det, f.map_det, e, Matrix.det_neg, Fintype.card_fin]
    norm_num
