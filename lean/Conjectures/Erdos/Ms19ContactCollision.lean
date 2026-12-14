import Mathlib

theorem Conjectures.Erdos.Ms19ContactCollision : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    let v := fun x : Option K => Option.elim x (![1,0] : Fin 2 → K) (fun z => ![z,1])
    let D := fun x y : Option K => v x 0 * v y 1 - v x 1 * v y 0
    let N := fun (w : NumberField.FinitePlace K) (x : Option K) => max (w (v x 0)) (w (v x 1))
    ∀ A B C : Option K, A ≠ B → A ≠ C → B ≠ C →
    let t := fun x => D x A * D B C / (D x C * D B A)
    ∀ P : Option K, P ≠ A → P ≠ B → P ≠ C →
    ∀ w : NumberField.FinitePlace K, w (t P) ≠ 1 ∨ w (t P - 1) < 1 →
    ∃ x ∈ ({A,B,C,P} : Finset (Option K)), ∃ y ∈ ({A,B,C,P} : Finset (Option K)),
      x ≠ y ∧ w (D x y) < N w x * N w y) := by
  classical
  intro K _ _ v D N A B C hAB hAC hBC t P hPA hPB hPC w hw
  by_contra bad
  let S : Finset (Option K) := {A,B,C,P}
  have ha : A ∈ S := by simp [S]
  have hb : B ∈ S := by simp [S]
  have hc : C ∈ S := by simp [S]
  have hp : P ∈ S := by simp [S]
  have hn (z : K) : 0 ≤ w z := by
    by_cases hz : z = 0
    · rw [hz, map_zero]
    · have h : 0 < w z := by simpa only [w.pos_iff] using hz
      exact h.le
  have hneg (z : K) : w (-z) ≤ w z := by
    have he : w (-z) * w (-z) = w z * w z := by
      rw [← map_mul, ← map_mul, neg_mul_neg]
    exact le_of_not_gt fun h => (mul_self_lt_mul_self (hn z) h).ne he.symm
  have npos (x : Option K) : 0 < N w x := by
    cases x with
    | none =>
      refine lt_of_lt_of_le ?_ (le_max_left _ _)
      change 0 < w (1 : K)
      rw [map_one]
      exact zero_lt_one
    | some z =>
      refine lt_of_lt_of_le ?_ (le_max_right _ _)
      change 0 < w (1 : K)
      rw [map_one]
      exact zero_lt_one
  have eqD (x y : Option K) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
      w (D x y) = N w x * N w y := by
    refine le_antisymm ?_ (le_of_not_gt fun h => bad ⟨x, hx, y, hy, hne, h⟩)
    dsimp only [D]
    rw [sub_eq_add_neg]
    refine le_trans (w.add_le _ _) (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (hn _) (npos x).le
    · refine le_trans (hneg _) ?_
      rw [map_mul]
      exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (hn _) (npos x).le
  have denpos : 0 < w (D P C * D B A) := by
    rw [map_mul, eqD P C hp hc hPC, eqD B A hb ha hAB.symm]
    exact mul_pos (mul_pos (npos P) (npos C)) (mul_pos (npos B) (npos A))
  have den : D P C * D B A ≠ 0 := by
    simpa only [w.pos_iff] using denpos
  have ht : w (t P) = 1 := by
    unfold t
    rw [map_div₀]
    apply (div_eq_one_iff_eq denpos.ne').2
    rw [map_mul, map_mul, eqD P A hp ha hPA, eqD B C hb hc hBC,
      eqD P C hp hc hPC, eqD B A hb ha hAB.symm]
    ring
  have hid : D P A * D B C - D P C * D B A = D P B * D A C := by
    dsimp only [D]
    ring
  have ht' : w (t P - 1) = 1 := by
    unfold t
    rw [div_sub_one den, hid, map_div₀]
    apply (div_eq_one_iff_eq denpos.ne').2
    rw [map_mul, map_mul, eqD P B hp hb hPB, eqD A C ha hc hAC,
      eqD P C hp hc hPC, eqD B A hb ha hAB.symm]
    ring
  exact hw.elim (fun h => h ht) (fun h => (ne_of_lt h) ht')
