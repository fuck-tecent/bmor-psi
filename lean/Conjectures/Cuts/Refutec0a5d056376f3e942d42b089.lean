import Mathlib
import Conjectures.Cuts.Refutec0a5d056376f3e942d42b089.Main

/-!
Refutation of `L-erdos-p170` (the conjecture that `F(N) / sqrt(N) -> sqrt(3)`).
Using `SparseRulers.restricted_rulers_73_25` (adapted from MIT-licensed
`lluiseriksson/erdos-170-sparse-rulers`, v1.0.0), for every `L` there exist
`N > L` and a complete restricted sparse ruler `A` of span `N` satisfying
`25 * A.card ^ 2 <= 73 * N`, forcing `F(N) / sqrt(N) <= sqrt(73 / 25) < 171 / 100 < sqrt(3)`
for arbitrarily large `N`, contradicting convergence to `sqrt(3)`.
-/

theorem Conjectures.Cuts.Refutec0a5d056376f3e942d42b089 : ¬ (
letI := Classical.propDecidable;
let PerfectRuler (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ k ∈ Finset.range (N + 1), ∃ a₀ ∈ A, ∃ a₁ ∈ A, k = a₁ - a₀;
let F (N : ℕ) : ℝ :=
  sInf { x : ℝ | ∃ A : Finset ℕ, A ⊆ Finset.range (N + 1) ∧ PerfectRuler N A ∧ x = (A.card : ℝ) };
Filter.Tendsto (fun N : ℕ => F N / Real.sqrt (N : ℝ)) Filter.atTop (nhds (Real.sqrt 3))
) := by
  intro hT
  have hc_lt : ((171 : ℝ) / 100) < Real.sqrt 3 := by
    have hsq : ((171 : ℝ) / 100) ^ 2 < 3 := by norm_num
    calc ((171 : ℝ) / 100) = Real.sqrt (((171 : ℝ) / 100) ^ 2) :=
            (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by positivity) hsq
  have hev := (tendsto_order.mp hT).1 ((171 : ℝ) / 100) hc_lt
  rw [Filter.eventually_atTop] at hev
  obtain ⟨L, hL⟩ := hev
  obtain ⟨N, hN_gt, A, hRuler, h25⟩ := SparseRulers.restricted_rulers_73_25 (max L 1)
  have hNL : L ≤ N := le_trans (le_max_left L 1) (le_of_lt hN_gt)
  have hN1 : 1 ≤ N := le_trans (le_max_right L 1) (le_of_lt hN_gt)
  have hF_gt : ((171 : ℝ) / 100) <
      sInf { x : ℝ | ∃ B : Finset ℕ, B ⊆ Finset.range (N + 1) ∧
        (∀ k ∈ Finset.range (N + 1), ∃ a₀ ∈ B, ∃ a₁ ∈ B, k = a₁ - a₀) ∧
        x = (B.card : ℝ) } / Real.sqrt (N : ℝ) := hL N hNL
  have hA_sub : A ⊆ Finset.range (N + 1) := by
    intro a ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hRuler.1 a ha))
  have hA_perf : ∀ k ∈ Finset.range (N + 1), ∃ a₀ ∈ A, ∃ a₁ ∈ A, k = a₁ - a₀ := by
    intro k hk
    have hk_le : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨a, ha, _⟩ := hRuler.2 1 (le_refl 1) hN1
      exact ⟨a, ha, a, ha, (Nat.sub_self a).symm⟩
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      obtain ⟨a, ha, had⟩ := hRuler.2 k hk1 hk_le
      exact ⟨a, ha, a + k, had, by omega⟩
  have hBdd : BddBelow { x : ℝ | ∃ B : Finset ℕ, B ⊆ Finset.range (N + 1) ∧
      (∀ k ∈ Finset.range (N + 1), ∃ a₀ ∈ B, ∃ a₁ ∈ B, k = a₁ - a₀) ∧
      x = (B.card : ℝ) } := by
    refine ⟨0, ?_⟩
    rintro x ⟨B, _, _, rfl⟩
    exact Nat.cast_nonneg B.card
  have hMem : (A.card : ℝ) ∈ { x : ℝ | ∃ B : Finset ℕ, B ⊆ Finset.range (N + 1) ∧
      (∀ k ∈ Finset.range (N + 1), ∃ a₀ ∈ B, ∃ a₁ ∈ B, k = a₁ - a₀) ∧
      x = (B.card : ℝ) } := ⟨A, hA_sub, hA_perf, rfl⟩
  have hF_le : sInf { x : ℝ | ∃ B : Finset ℕ, B ⊆ Finset.range (N + 1) ∧
      (∀ k ∈ Finset.range (N + 1), ∃ a₀ ∈ B, ∃ a₁ ∈ B, k = a₁ - a₀) ∧
      x = (B.card : ℝ) } ≤ (A.card : ℝ) := csInf_le hBdd hMem
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hdiv_le : sInf { x : ℝ | ∃ B : Finset ℕ, B ⊆ Finset.range (N + 1) ∧
      (∀ k ∈ Finset.range (N + 1), ∃ a₀ ∈ B, ∃ a₁ ∈ B, k = a₁ - a₀) ∧
      x = (B.card : ℝ) } / Real.sqrt (N : ℝ) ≤ (A.card : ℝ) / Real.sqrt (N : ℝ) :=
    div_le_div_of_nonneg_right hF_le hsqrt_pos.le
  have hA_gt : ((171 : ℝ) / 100) * Real.sqrt (N : ℝ) < (A.card : ℝ) :=
    (lt_div_iff₀ hsqrt_pos).mp (lt_of_lt_of_le hF_gt hdiv_le)
  have hA_sq_gt : (((171 : ℝ) / 100) * Real.sqrt (N : ℝ)) ^ 2 < (A.card : ℝ) ^ 2 := by
    have hnn : 0 ≤ ((171 : ℝ) / 100) * Real.sqrt (N : ℝ) := by positivity
    nlinarith
  rw [mul_pow, Real.sq_sqrt hN_pos.le] at hA_sq_gt
  have h25_r : (25 : ℝ) * (A.card : ℝ) ^ 2 ≤ 73 * (N : ℝ) := by exact_mod_cast h25
  nlinarith
