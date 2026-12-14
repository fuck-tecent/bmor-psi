import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeTiltCenter : (by
  classical
  exact
    ∀ (N : ℕ) (w : ℕ → ℝ), (∀ x, 0 ≤ w x) →
    let S := Finset.range (N+1)
    let c : ℕ → ℝ := fun x => w x*w (N-x)
    let M : ℕ → ℝ := fun j => ∑ x ∈ S, c x*(2*(x:ℝ)-N)^j
    (Even N → 4*(M 0 - w (N/2)^2) ≤ M 2)) := by
  classical
  dsimp only
  intro N w hw hEven
  let S := Finset.range (N + 1)
  let c : ℕ → ℝ := fun x => w x * w (N - x)
  have hc_nonneg : ∀ x, 0 ≤ c x := fun x => mul_nonneg (hw x) (hw (N - x))
  have hmid_mem : N / 2 ∈ S := Finset.mem_range.mpr (by omega)
  have hmid_c : c (N / 2) = w (N / 2) ^ 2 := by
    dsimp only [c]
    have hsub : N - N / 2 = N / 2 := by rcases hEven with ⟨k, rfl⟩; omega
    rw [hsub, sq]
  have hM0 : (∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 0) - w (N / 2) ^ 2 =
      ∑ x ∈ S.erase (N / 2), c x := by
    have h0 : ∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 0 = ∑ x ∈ S, c x :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [h0, ← hmid_c, ← Finset.add_sum_erase S c hmid_mem]
    ring
  rw [hM0, Finset.mul_sum]
  have hsub_le : ∑ x ∈ S.erase (N / 2), 4 * c x ≤
      ∑ x ∈ S.erase (N / 2), c x * (2 * (x : ℝ) - (N : ℝ)) ^ 2 := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hne : x ≠ N / 2 := (Finset.mem_erase.mp hx).1
    rcases hEven with ⟨k, hk⟩
    have hne' : x ≠ k := by omega
    have hge : (4 : ℝ) ≤ (2 * (x : ℝ) - (N : ℝ)) ^ 2 := by
      have hNR : (N : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (show N = 2 * k by omega)
      rw [hNR]
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have : (x : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        nlinarith
      · have : (k : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hgt
        nlinarith
    nlinarith [hc_nonneg x]
  have hrest : ∑ x ∈ S.erase (N / 2), c x * (2 * (x : ℝ) - (N : ℝ)) ^ 2 ≤
      ∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun x _ _ => ?_
    exact mul_nonneg (hc_nonneg x) (sq_nonneg _)
  exact hsub_le.trans hrest
