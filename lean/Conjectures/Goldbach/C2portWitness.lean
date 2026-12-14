import Mathlib

theorem Conjectures.Goldbach.C2portWitness : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n
    let C := fun (n : ℕ) (h : Polynomial K) => (Set.ncard {Q : Polynomial K | M (n-1) Q ∧ Irreducible Q ∧ M n (Q+h) ∧ Irreducible (Q+h)} : ℝ)
    ∀ (n : ℕ) (h : Polynomial K), 0 < C n h → ∃ P Q : Polynomial K, P.Monic ∧ Q.Monic ∧ Irreducible P ∧ Irreducible Q ∧ P.natDegree=n ∧ Q.natDegree=n-1 ∧ h=P+Q) := by
  classical
  intro K _ _ _ q M C n h hpos
  dsimp only [C] at hpos
  have hnc : 0 < Set.ncard {Q : Polynomial K | M (n - 1) Q ∧ Irreducible Q ∧ M n (Q + h) ∧ Irreducible (Q + h)} := by
    exact_mod_cast hpos
  obtain ⟨Q, hQ⟩ := Set.nonempty_of_ncard_ne_zero hnc.ne'
  rcases hQ with ⟨⟨hQm, hQd⟩, hQi, ⟨hPm, hPd⟩, hPi⟩
  refine ⟨Q + h, Q, hPm, hQm, hPi, hQi, hPd, hQd, ?_⟩
  have hQQ : Q + Q = 0 := by
    ext i
    simp [CharTwo.add_self_eq_zero]
  calc
    h = 0 + h := (zero_add h).symm
    _ = (Q + Q) + h := by rw [hQQ]
    _ = (Q + h) + Q := by ring
