import Mathlib

theorem Conjectures.Goldbach.ExploreB49KusminLandauAliasFreeZeta2Compression : (letI := Classical.propDecidable;
∀ (H : ℕ) (lam Lam : ℝ),
  1 ≤ H → 0 < lam → lam ≤ Lam → Lam < 1 / (2 * (H : ℝ)) →
  (∀ h ∈ Finset.Icc 1 H, (h : ℝ) * lam ≤ (h : ℝ) * Lam ∧ (h : ℝ) * Lam < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 ≤ 1 - (h : ℝ) * lam) ∧
  (Finset.sum (Finset.Icc 1 H) (fun h => (1 : ℝ) / ((h : ℝ) ^ 2)) ≤ 2 - (1 : ℝ) / (H : ℝ)) ∧
  (Finset.sum (Finset.Icc 1 H) (fun h => ((1 : ℝ) / (h : ℝ)) * (2 / ((h : ℝ) * lam))) ≤ 4 / lam)) := by
  intro H l L hH hl hL hcap
  have Hpos : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hsum : ∀ k : ℕ, 1 ≤ k → (∑ h ∈ Finset.Icc 1 k, (1:ℝ)/(h:ℝ)^2) ≤ 2-1/(k:ℝ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k+1)]
      push_cast
      have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hstep : 1/((k:ℝ)+1)^2 ≤ 1/(k:ℝ)-1/((k:ℝ)+1) := by
        field_simp
        <;> nlinarith
      linarith
  refine ⟨?_, hsum H hH, ?_⟩
  · intro h hh
    have hhH : (h:ℝ) ≤ H := by exact_mod_cast (Finset.mem_Icc.mp hh).2
    have h1 := mul_le_mul_of_nonneg_left hL (show 0 ≤ (h:ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right hhH (hl.trans_le hL).le
    have h3 := (lt_div_iff₀ (show 0 < 2*(H:ℝ) by positivity)).1 hcap
    exact ⟨h1, by nlinarith, by nlinarith⟩
  · calc
      _ = (∑ h ∈ Finset.Icc 1 H, (1:ℝ)/(h:ℝ)^2) * (2/l) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro h _
        ring
      _ ≤ 2*(2/l) := mul_le_mul_of_nonneg_right (by linarith [hsum H hH, (show 0 ≤ 1/(H:ℝ) by positivity)]) (by positivity)
      _ = _ := by ring
