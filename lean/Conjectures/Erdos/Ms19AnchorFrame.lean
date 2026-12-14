import Mathlib

theorem Conjectures.Erdos.Ms19AnchorFrame : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    let v := fun x : Option K => Option.elim x (![1,0] : Fin 2 → K) (fun z => ![z,1])
    let D := fun x y : Option K => v x 0 * v y 1 - v x 1 * v y 0
    ∀ A B C : Option K, A ≠ B → A ≠ C → B ≠ C →
    let t := fun x => D x A * D B C / (D x C * D B A)
    let proj := fun u : Fin 2 → K => if u 1 = 0 then (none : Option K) else some (u 0 / u 1)
    ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧
      (∀ x, proj (M.mulVec (v x)) = if x = C then none else some (t x)) ∧
      t A = 0 ∧ t B = 1 ∧ Set.InjOn t {x | x ≠ C}) := by
  classical
  intro K _ _ v D A B C hAB hAC hBC t proj
  have hD (x y : Option K) : D x y = 0 ↔ x = y := by
    cases x <;> cases y <;> simp [D, v, Option.elim, sub_eq_zero]
  have hn (x y : Option K) (h : x ≠ y) : D x y ≠ 0 :=
    fun e => h ((hD x y).mp e)
  have hba := hn B A hAB.symm
  have hbc := hn B C hBC
  have hac := hn A C hAC
  let M : Matrix (Fin 2) (Fin 2) K :=
    !![v A 1 * D B C, -(v A 0 * D B C); v C 1 * D B A, -(v C 0 * D B A)]
  have hd (x : Option K) (hx : x ≠ C) : D x C * D B A ≠ 0 :=
    mul_ne_zero (hn x C hx) hba
  refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
  · have he : M.det = D A C * D B C * D B A := by
      simp [M, Matrix.det_fin_two, D]
      ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero hac hbc) hba
  · intro x
    have h0 : M.mulVec (v x) 0 = D x A * D B C := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, D]
      ring
    have h1 : M.mulVec (v x) 1 = D x C * D B A := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, D]
      ring
    dsimp only [proj]
    rw [h1, h0]
    by_cases hx : x = C
    · have hz : D x C * D B A = 0 := by rw [(hD x C).mpr hx, zero_mul]
      rw [ite_eq_left hz, ite_eq_left hx]
    · rw [ite_eq_right (hd x hx), ite_eq_right hx]
  · simp only [t, (hD A A).mpr rfl, zero_mul, zero_div]
  · change D B A * D B C / (D B C * D B A) = 1
    rw [mul_comm (D B A) (D B C), div_self (hd B hBC)]
  · intro x hx y hy hxy
    have he := (div_eq_div_iff (hd x hx) (hd y hy)).mp hxy
    by_contra hne
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (hn x y hne) hac) hbc) hba
    calc
      D x y * D A C * D B C * D B A =
          D x A * D B C * (D y C * D B A) -
          D y A * D B C * (D x C * D B A) := by
            dsimp only [D]
            ring
      _ = 0 := sub_eq_zero.mpr he
