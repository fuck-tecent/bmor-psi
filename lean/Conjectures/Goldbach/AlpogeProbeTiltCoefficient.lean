import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeTiltCoefficient : (by
  classical
  exact
    ∀ (N : ℕ) (w : ℕ → ℝ), (∀ x, 0 ≤ w x) →
    let S := Finset.range (N+1)
    let c : ℕ → ℝ := fun x => w x*w (N-x)
    let Z : ℝ → ℝ := fun t => ∑ x ∈ S, c x*t^x
    (∀ v : ℕ → ℝ, (∀ k ∈ S, Z k = ∑ x ∈ S, v x*(k:ℝ)^x) → ∀ x ∈ S, c x = v x)) := by
  classical
  dsimp only
  intro N w _ v hv x hx
  let P : Polynomial ℝ := ∑ i ∈ Finset.range (N + 1), Polynomial.C (w i * w (N - i) - v i) * Polynomial.X ^ i
  have hP_coeff : ∀ i ∈ Finset.range (N + 1), P.coeff i = w i * w (N - i) - v i := by
    intro i hi
    have h1 : P.coeff i = ∑ j ∈ Finset.range (N + 1),
        (Polynomial.C (w j * w (N - j) - v j) * Polynomial.X ^ j).coeff i := by
      simpa only [P, Polynomial.lcoeff_apply] using (map_sum (Polynomial.lcoeff ℝ i)
        (fun j => Polynomial.C (w j * w (N - j) - v j) * Polynomial.X ^ j) (Finset.range (N + 1)))
    rw [h1]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hi, ↓reduceIte]
  have hP_eval : ∀ k ∈ Finset.range (N + 1), P.eval (k : ℝ) = 0 := by
    intro k hk
    have h1 : P.eval (k : ℝ) = ∑ j ∈ Finset.range (N + 1),
        (Polynomial.C (w j * w (N - j) - v j) * Polynomial.X ^ j).eval (k : ℝ) := by
      simpa only [P, Polynomial.coe_evalRingHom] using (map_sum (Polynomial.evalRingHom (k : ℝ))
        (fun j => Polynomial.C (w j * w (N - j) - v j) * Polynomial.X ^ j) (Finset.range (N + 1)))
    rw [h1]
    simp only [Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hv k hk)
  have hP_zero : P = 0 := by
    by_contra hne
    have hdeg : P.natDegree ≤ N := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le N, fun i hi => ?_⟩
      have h1 : (Polynomial.C (w i * w (N - i) - v i) * Polynomial.X ^ i).natDegree ≤ i :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact h1.trans hi'
    let pts : Finset ℝ := (Finset.range (N + 1)).image (fun k : ℕ => (k : ℝ))
    have hpts_card : pts.card = N + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hsub : pts ⊆ P.roots.toFinset := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hP_eval k hk
    have hle1 : N + 1 ≤ P.roots.toFinset.card := by
      rw [← hpts_card]; exact Finset.card_le_card hsub
    have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
    have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  have hc := hP_coeff x hx
  rw [hP_zero, Polynomial.coeff_zero] at hc
  linarith
