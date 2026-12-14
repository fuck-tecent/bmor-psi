import Mathlib

theorem Conjectures.Goldbach.ExploreB51AdditiveEnergyCauchySchwarzDuality :
    (letI := Classical.propDecidable
     ∀ {α : Type} (S : Finset α) (r : α → ℝ),
      let M : ℝ := S.sum r
      let E : ℝ := S.sum (fun x => (r x) ^ (2 : ℕ))
      ((S.card : ℝ) * E - M ^ (2 : ℕ) =
        (1 / 2 : ℝ) * S.sum (fun x => S.sum (fun y => (r x - r y) ^ (2 : ℕ)))) ∧
      (M ^ (2 : ℕ) ≤ (S.card : ℝ) * E) ∧
      ((S.card : ℝ) * E = M ^ (2 : ℕ) ↔ ∀ x ∈ S, ∀ y ∈ S, r x = r y)) := by
  classical
  intro α S r
  set M : ℝ := S.sum r with hM
  set E : ℝ := S.sum (fun x => (r x) ^ (2 : ℕ)) with hE
  have hinner : ∀ x : α, S.sum (fun y => (r x - r y) ^ (2 : ℕ))
      = (S.card : ℝ) * (r x) ^ (2 : ℕ) - 2 * (r x) * M + E := by
    intro x
    have hcongr : ∀ y : α, (r x - r y) ^ (2 : ℕ) =
        (r x) ^ (2 : ℕ) - 2 * (r x) * (r y) + (r y) ^ (2 : ℕ) := fun y => by ring
    rw [Finset.sum_congr rfl (fun y _ => hcongr y)]
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_sub_distrib]
    have hA : S.sum (fun y : α => (r x) ^ (2 : ℕ)) = (S.card : ℝ) * (r x) ^ (2 : ℕ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    have hB : S.sum (fun y : α => 2 * (r x) * (r y)) = 2 * (r x) * M := by
      rw [← Finset.mul_sum, hM]
    have hC : S.sum (fun y : α => (r y) ^ (2 : ℕ)) = E := by
      rw [hE]
    rw [hA, hB, hC]
  have hkey : S.sum (fun x => S.sum (fun y => (r x - r y) ^ (2 : ℕ)))
      = 2 * ((S.card : ℝ) * E - M ^ (2 : ℕ)) := by
    rw [Finset.sum_congr rfl (fun x _ => hinner x)]
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_sub_distrib]
    have hA : S.sum (fun x : α => (S.card : ℝ) * (r x) ^ (2 : ℕ)) = (S.card : ℝ) * E := by
      rw [← Finset.mul_sum, hE]
    have hB : S.sum (fun x : α => 2 * (r x) * M) = 2 * M * M := by
      have hf : (fun x : α => 2 * (r x) * M) = (fun x : α => (2 * M) * (r x)) := by
        funext x
        ring
      rw [hf, ← Finset.mul_sum, hM]
    have hC : S.sum (fun _ : α => E) = (S.card : ℝ) * E := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hA, hB, hC]
    ring
  have hnonneg : 0 ≤ S.sum (fun x => S.sum (fun y => (r x - r y) ^ (2 : ℕ))) :=
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => sq_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · rw [hkey]
    ring
  · linarith [hkey, hnonneg]
  · constructor
    · intro heq x hx y hy
      have hzero : S.sum (fun x => S.sum (fun y => (r x - r y) ^ (2 : ℕ))) = 0 := by
        rw [hkey]
        linarith
      have h1 : S.sum (fun y => (r x - r y) ^ (2 : ℕ)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun x _ => Finset.sum_nonneg (fun y _ => sq_nonneg _))).mp hzero x hx
      have h2 : (r x - r y) ^ (2 : ℕ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg _)).mp h1 y hy
      have h2' : (r x - r y) * (r x - r y) = 0 := by
        simpa [pow_two] using h2
      have h3 : r x - r y = 0 := by
        rcases mul_eq_zero.mp h2' with h | h
        · exact h
        · exact h
      linarith
    · intro hall
      have hzero : S.sum (fun x => S.sum (fun y => (r x - r y) ^ (2 : ℕ))) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        apply Finset.sum_eq_zero
        intro y hy
        rw [hall x hx y hy]
        ring
      rw [hkey] at hzero
      linarith
