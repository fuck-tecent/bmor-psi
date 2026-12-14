import Mathlib

theorem Conjectures.Goldbach.C2portProduct : (by
  classical
  exact
    let sigma := fun (x : ℝ) (b : Prop) => if b then x/(x-1) else 1-1/(x-1)^2
    let loss := fun x : ℝ => if 2 < x then 1/(x-1)^2 else 0
    ∀ (ι : Type) (s : Finset ι) (x : ι → ℝ) (b : ι → Prop), (∀ i ∈ s, 2 ≤ x i ∧ (x i = 2 → b i)) → 1-(∑ i ∈ s, loss (x i)) ≤ ∏ i ∈ s, sigma (x i) (b i)) := by
  intro sigma loss ι s x b hs
  classical
  have localBounds (i : ι) (hi : i ∈ s) :
      0 ≤ loss (x i) ∧ 0 ≤ sigma (x i) (b i) ∧ 1 - loss (x i) ≤ sigma (x i) (b i) := by
    obtain ⟨hx, hb₂⟩ := hs i hi
    have hden : 0 < x i - 1 := by linarith
    by_cases hlt : 2 < x i
    · have hl0 : 0 ≤ loss (x i) := by simp only [loss, ite_eq_left hlt]; positivity
      have hl1 : loss (x i) ≤ 1 := by
        simp only [loss, ite_eq_left hlt]
        apply (div_le_iff₀ (sq_pos_of_pos hden)).mpr
        nlinarith [sq_nonneg (x i - 2)]
      have hprod : 1 - loss (x i) ≤ sigma (x i) (b i) := by
        by_cases hb : b i
        · simp only [sigma, ite_eq_left hb]
          exact (by linarith : 1 - loss (x i) ≤ 1).trans
            ((le_div_iff₀ hden).mpr (by linarith))
        · simp only [sigma, loss, ite_eq_right hb, ite_eq_left hlt, le_refl]
      exact ⟨hl0, (sub_nonneg.mpr hl1).trans hprod, hprod⟩
    · have he : x i = 2 := le_antisymm (le_of_not_gt hlt) hx
      have hb := hb₂ he
      norm_num [sigma, loss, he, hb]
  suffices bound : ∀ t : Finset ι, t ⊆ s →
      1 - (∑ i ∈ t, loss (x i)) ≤ ∏ i ∈ t, sigma (x i) (b i) by
    exact bound s (fun _ hi => hi)
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hit ih =>
      intro hsub
      have hst : t ⊆ s := fun j hj => hsub (Finset.mem_insert_of_mem hj)
      obtain ⟨hli, hsi, hbound⟩ := localBounds i (hsub (Finset.mem_insert_self i t))
      have hsum : 0 ≤ ∑ j ∈ t, loss (x j) :=
        Finset.sum_nonneg fun j hj => (localBounds j (hst hj)).1
      have hprod : 0 ≤ ∏ j ∈ t, sigma (x j) (b j) :=
        Finset.prod_nonneg fun j hj => (localBounds j (hst hj)).2.1
      rw [Finset.sum_insert hit, Finset.prod_insert hit]
      by_cases hnonneg : 0 ≤ 1 - ∑ j ∈ t, loss (x j)
      · have hmul := mul_le_mul hbound (ih hst) hnonneg hsi
        nlinarith only [hmul, mul_nonneg hli hsum]
      · have hmul := mul_nonneg hsi hprod
        linarith only [hmul, hli, hnonneg]
