import Mathlib

theorem Conjectures.Goldbach.AgfMatPosTwoByTwoBoundaryGoldbachEquiv : (
by
  classical
  exact ∀ m : ℕ, 2 ≤ m →
    ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m) ↔
      (∃ X Y : Matrix (Fin 2) (Fin 2) ℤ,
        (∀ i j : Fin 2, 1 ≤ X i j ∧ 1 ≤ Y i j) ∧
        0 < X.det ∧ 0 < Y.det ∧
        X.det.natAbs.Prime ∧ Y.det.natAbs.Prime ∧
        X + Y = Matrix.of ![![2, 2], ![2, 2 * (m : ℤ) + 2]]))
) := by
  intro m _hm
  constructor
  · rintro ⟨p,q,hp,hq,hs⟩
    let A (a : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![1,1;1,(a:ℤ)+1]
    have hdet (a : ℕ) : (A a).det = (a:ℤ) := by
      simp [A, Matrix.det_fin_two]
    refine ⟨A p,A q,?_,?_,?_,?_,?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [A]
    · rw [hdet]; exact_mod_cast hp.pos
    · rw [hdet]; exact_mod_cast hq.pos
    · simpa only [hdet,Int.natAbs_natCast] using hp
    · simpa only [hdet,Int.natAbs_natCast] using hq
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A] <;> omega
  · rintro ⟨X,Y,hpos,hx,hy,hxp,hyp,heq⟩
    refine ⟨X.det.natAbs,Y.det.natAbs,hxp,hyp,?_⟩
    have he (a b : Fin 2) := congrArg (fun Z : Matrix (Fin 2) (Fin 2) ℤ => Z a b) heq
    have hab (a b : Fin 2) (hab : a = 0 ∨ b = 0) : X a b = 1 ∧ Y a b = 1 := by
      have hv := he a b
      have hp := hpos a b
      fin_cases a <;> fin_cases b <;> simp at hv hab hp ⊢ <;> omega
    have hsum := he 1 1
    simp at hsum
    obtain ⟨a,b⟩ := hab 0 0 (Or.inl rfl)
    obtain ⟨c,d⟩ := hab 0 1 (Or.inl rfl)
    obtain ⟨e,f⟩ := hab 1 0 (Or.inr rfl)
    simp only [Matrix.det_fin_two,a,b,c,d,e,f,one_mul] at hx hy ⊢
    omega
