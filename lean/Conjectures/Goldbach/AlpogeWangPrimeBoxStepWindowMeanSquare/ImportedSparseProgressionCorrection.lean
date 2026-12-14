import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Upstream source: AlpogeWangPrimeBoxSparseProgressionCorrection
-- Goldbach-Proofs main commit 023310a1bd75ffefcae8714019cdbb4166d188a8; author rruixi.
-- Original source SHA256 cbb53588993a0cc0686bb0baadb65394dc534add35aa199743ce175315af6024.
-- Adapted with task-local names.

theorem Conjectures.Goldbach.StepWindowOwnedSparseProgressionCorrection : (by
  classical
  exact
    ∀ (S : Finset ℤ) (a : ℤ → ℂ) (d H : ℕ) (B : ℝ),
      0 < d → 0 ≤ B → (∀ n, n ∉ S → a n = 0) → (∀ n ∈ S, ‖a n‖ ≤ B) →
      let starts := S.biUnion (fun n => (Finset.range H).image (fun j : ℕ => n-(d : ℤ)*(j : ℤ)))
      (∑ s ∈ starts, ‖∑ j ∈ Finset.range H, a (s+(d : ℤ)*(j : ℤ))‖^2) ≤
        (H : ℝ)*(min H S.card : ℝ)*(S.card : ℝ)*B^2) := by
  classical
  intro S a d H B hd hB hsupp hbound starts
  have hrow : ∀ s ∈ starts,
      ‖∑ j ∈ Finset.range H, a (s + (d : ℤ) * (j : ℤ))‖ ^ 2 ≤
        (min H S.card : ℝ) * ∑ j ∈ Finset.range H, ‖a (s + (d : ℤ) * (j : ℤ))‖ ^ 2 := by
    intro s _
    let hit : Finset ℕ := (Finset.range H).filter (fun j => s + (d : ℤ) * (j : ℤ) ∈ S)
    have hsum_eq : (∑ j ∈ Finset.range H, a (s + (d : ℤ) * (j : ℤ))) =
        ∑ j ∈ hit, a (s + (d : ℤ) * (j : ℤ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases hmem : s + (d : ℤ) * (j : ℤ) ∈ S
      · simp [hmem]
      · simp [hmem, hsupp _ hmem]
    have hnorm_sum_eq : (∑ j ∈ Finset.range H, ‖a (s + (d : ℤ) * (j : ℤ))‖ ^ 2) =
        ∑ j ∈ hit, ‖a (s + (d : ℤ) * (j : ℤ))‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases hmem : s + (d : ℤ) * (j : ℤ) ∈ S
      · simp [hmem]
      · simp [hmem, hsupp _ hmem]
    have hcard_le_H : hit.card ≤ H := by
      calc
        hit.card ≤ (Finset.range H).card := Finset.card_filter_le _ _
        _ = H := Finset.card_range H
    have hcard_le_S : hit.card ≤ S.card := by
      have hinj : Set.InjOn (fun j : ℕ => s + (d : ℤ) * (j : ℤ)) (hit : Set ℕ) := by
        intro j₁ _ j₂ _ hEq
        have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
        have h1 : (d : ℤ) * (j₁ : ℤ) = (d : ℤ) * (j₂ : ℤ) := by linarith
        have h2 : (j₁ : ℤ) = (j₂ : ℤ) := mul_left_cancel₀ hd0 h1
        exact_mod_cast h2
      have himg : hit.image (fun j : ℕ => s + (d : ℤ) * (j : ℤ)) ⊆ S := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        exact (Finset.mem_filter.mp hj).2
      calc
        hit.card = (hit.image (fun j : ℕ => s + (d : ℤ) * (j : ℤ))).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ S.card := Finset.card_le_card himg
    have hcard_min : (hit.card : ℝ) ≤ (min H S.card : ℝ) := by
      exact_mod_cast le_min hcard_le_H hcard_le_S
    have hcs : ‖∑ j ∈ hit, a (s + (d : ℤ) * (j : ℤ))‖ ^ 2 ≤
        (hit.card : ℝ) * ∑ j ∈ hit, ‖a (s + (d : ℤ) * (j : ℤ))‖ ^ 2 := by
      have htri : ‖∑ j ∈ hit, a (s + (d : ℤ) * (j : ℤ))‖ ≤
          ∑ j ∈ hit, ‖a (s + (d : ℤ) * (j : ℤ))‖ := norm_sum_le _ _
      have hsq : ‖∑ j ∈ hit, a (s + (d : ℤ) * (j : ℤ))‖ ^ 2 ≤
          (∑ j ∈ hit, ‖a (s + (d : ℤ) * (j : ℤ))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs' := sq_sum_le_card_mul_sum_sq (s := hit) (f := fun j => ‖a (s + (d : ℤ) * (j : ℤ))‖)
      exact hsq.trans (by simpa using hcs')
    rw [hsum_eq, hnorm_sum_eq]
    exact hcs.trans (mul_le_mul_of_nonneg_right hcard_min
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hswap : (∑ s ∈ starts, ∑ j ∈ Finset.range H, ‖a (s + (d : ℤ) * (j : ℤ))‖ ^ 2) ≤
      (H : ℝ) * (S.card : ℝ) * B ^ 2 := by
    rw [Finset.sum_comm]
    calc
      (∑ j ∈ Finset.range H, ∑ s ∈ starts, ‖a (s + (d : ℤ) * (j : ℤ))‖ ^ 2)
          ≤ ∑ j ∈ Finset.range H, (S.card : ℝ) * B ^ 2 := by
            refine Finset.sum_le_sum ?_
            intro j hj
            let hitS : Finset ℤ := starts.filter (fun s => s + (d : ℤ) * (j : ℤ) ∈ S)
            have hsum_eq : (∑ s ∈ starts, ‖a (s + (d : ℤ) * (j : ℤ))‖ ^ 2) =
                ∑ s ∈ hitS, ‖a (s + (d : ℤ) * (j : ℤ))‖ ^ 2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl ?_
              intro s _
              by_cases hmem : s + (d : ℤ) * (j : ℤ) ∈ S
              · simp [hmem]
              · simp [hmem, hsupp _ hmem]
            have hcard_le : hitS.card ≤ S.card := by
              have hinj : Set.InjOn (fun s : ℤ => s + (d : ℤ) * (j : ℤ)) (hitS : Set ℤ) := by
                intro s₁ _ s₂ _ hEq; linarith
              have himg : hitS.image (fun s : ℤ => s + (d : ℤ) * (j : ℤ)) ⊆ S := by
                intro x hx
                rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
                exact (Finset.mem_filter.mp hs).2
              calc
                hitS.card = (hitS.image (fun s : ℤ => s + (d : ℤ) * (j : ℤ))).card :=
                  (Finset.card_image_of_injOn hinj).symm
                _ ≤ S.card := Finset.card_le_card himg
            rw [hsum_eq]
            calc
              (∑ s ∈ hitS, ‖a (s + (d : ℤ) * (j : ℤ))‖ ^ 2)
                  ≤ ∑ _s ∈ hitS, B ^ 2 := by
                    refine Finset.sum_le_sum ?_
                    intro s hs
                    exact pow_le_pow_left₀ (norm_nonneg _)
                      (hbound _ (Finset.mem_filter.mp hs).2) 2
              _ = (hitS.card : ℝ) * B ^ 2 := by simp
              _ ≤ (S.card : ℝ) * B ^ 2 :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (sq_nonneg B)
      _ = (H : ℝ) * (S.card : ℝ) * B ^ 2 := by
            simp [mul_assoc]
  calc
    (∑ s ∈ starts, ‖∑ j ∈ Finset.range H, a (s + (d : ℤ) * (j : ℤ))‖ ^ 2)
        ≤ ∑ s ∈ starts, (min H S.card : ℝ) * ∑ j ∈ Finset.range H, ‖a (s + (d : ℤ) * (j : ℤ))‖ ^ 2 :=
          Finset.sum_le_sum hrow
    _ = (min H S.card : ℝ) * ∑ s ∈ starts, ∑ j ∈ Finset.range H, ‖a (s + (d : ℤ) * (j : ℤ))‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (min H S.card : ℝ) * ((H : ℝ) * (S.card : ℝ) * B ^ 2) :=
          mul_le_mul_of_nonneg_left hswap (by positivity)
    _ = (H : ℝ) * (min H S.card : ℝ) * (S.card : ℝ) * B ^ 2 := by ring
