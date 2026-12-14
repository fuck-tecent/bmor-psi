import Mathlib

theorem Conjectures.Goldbach.ExploreB52CharacterSumShiftDifferencingEnergyBound : (letI := Classical.propDecidable;
∀ (N : ℕ), 0 < N → ∀ (f : Fin N → ℝ),
  let S1 : ℝ := Finset.univ.sum (fun i : Fin N => |f i|)
  let S2 : ℝ := Finset.univ.sum (fun i : Fin N => (f i) ^ (2 : ℕ))
  let S4 : ℝ := Finset.univ.sum (fun i : Fin N => (f i) ^ (4 : ℕ))
  (S1 ^ (2 : ℕ) ≤ (N : ℝ) * S2) ∧
  (S2 ^ (2 : ℕ) ≤ (N : ℝ) * S4) ∧
  (S1 ^ (4 : ℕ) ≤ (N : ℝ) ^ (3 : ℕ) * S4)) := by
  intro N _hN f
  dsimp only
  have hcard : (∑ _i : Fin N, (1 : ℝ) ^ (2 : ℕ)) = (N : ℝ) := by simp
  have h1 : (∑ i : Fin N, |f i|) ^ (2 : ℕ) ≤ (N : ℝ) * ∑ i : Fin N, (f i) ^ (2 : ℕ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun i : Fin N => |f i|) (fun _ : Fin N => (1 : ℝ))
    have hsumabs : (∑ i : Fin N, |f i| ^ (2 : ℕ)) = ∑ i : Fin N, (f i) ^ (2 : ℕ) := by simp
    calc (∑ i : Fin N, |f i|) ^ (2 : ℕ)
        = (∑ i : Fin N, |f i| * 1) ^ (2 : ℕ) := by simp
      _ ≤ (∑ i : Fin N, |f i| ^ 2) * (∑ _i : Fin N, (1 : ℝ) ^ 2) := hcs
      _ = (∑ i : Fin N, (f i) ^ 2) * (N : ℝ) := by rw [hsumabs, hcard]
      _ = (N : ℝ) * ∑ i : Fin N, (f i) ^ 2 := by ring
  have h2 : (∑ i : Fin N, (f i) ^ (2 : ℕ)) ^ (2 : ℕ) ≤
      (N : ℝ) * ∑ i : Fin N, (f i) ^ (4 : ℕ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun i : Fin N => (f i) ^ (2 : ℕ)) (fun _ : Fin N => (1 : ℝ))
    have hpow : (∑ i : Fin N, ((f i) ^ (2 : ℕ)) ^ (2 : ℕ)) = ∑ i : Fin N, (f i) ^ (4 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    calc (∑ i : Fin N, (f i) ^ (2 : ℕ)) ^ (2 : ℕ)
        = (∑ i : Fin N, (f i) ^ (2 : ℕ) * 1) ^ (2 : ℕ) := by simp
      _ ≤ (∑ i : Fin N, ((f i) ^ (2 : ℕ)) ^ (2 : ℕ)) * (∑ _i : Fin N, (1 : ℝ) ^ 2) := hcs
      _ = (∑ i : Fin N, (f i) ^ (4 : ℕ)) * (N : ℝ) := by rw [hpow, hcard]
      _ = (N : ℝ) * ∑ i : Fin N, (f i) ^ (4 : ℕ) := by ring
  refine ⟨h1, h2, ?_⟩
  have hA : (0 : ℝ) ≤ (∑ i : Fin N, |f i|) ^ (2 : ℕ) := sq_nonneg _
  calc (∑ i : Fin N, |f i|) ^ (4 : ℕ)
      = ((∑ i : Fin N, |f i|) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
    _ ≤ ((N : ℝ) * ∑ i : Fin N, (f i) ^ (2 : ℕ)) ^ (2 : ℕ) := pow_le_pow_left₀ hA h1 2
    _ = (N : ℝ) ^ (2 : ℕ) * (∑ i : Fin N, (f i) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
    _ ≤ (N : ℝ) ^ (2 : ℕ) * ((N : ℝ) * ∑ i : Fin N, (f i) ^ (4 : ℕ)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg (N : ℝ))
    _ = (N : ℝ) ^ (3 : ℕ) * ∑ i : Fin N, (f i) ^ (4 : ℕ) := by ring
