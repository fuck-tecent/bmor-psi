import Mathlib

theorem Conjectures.TwinPrimes.F3bgcIntrinsicHilbertAndGramLower : (by
  classical
  exact (
  let monicOf : ∀ (K : Type) [Field K] (d : ℕ), (Fin d → K) → Polynomial K :=
    fun _ _ d c => Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let polyVec : ∀ (K : Type) [Field K] (d : ℕ), (Fin d → K) → Polynomial K :=
    fun _ _ d c => ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.image (Fin d → K) (Polynomial K) (Classical.decEq _) (monicOf K d) Finset.univ;
  let vecFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.image (Fin d → K) (Polynomial K) (Classical.decEq _) (polyVec K d) Finset.univ;
  let primeFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.filter (Polynomial K) (fun P => Irreducible P) (Classical.decPred _) (monicFinset K d);
  let isHayesChar : ∀ (K : Type) [Field K], Polynomial K → ℕ → (Polynomial K → ℂ) → Prop :=
    fun K _ D l chi => chi 1 = 1 ∧
      (∀ A B : Polynomial K, A.Monic → B.Monic → chi (A * B) = chi A * chi B) ∧
      (∀ A : Polynomial K, A.Monic → ¬IsCoprime A D → chi A = 0) ∧
      (∀ A : Polynomial K, A.Monic → IsCoprime A D → ‖chi A‖ = 1) ∧
      (∀ A B : Polynomial K, A.Monic → B.Monic → D ∣ (A - B) →
        (∀ i : ℕ, i ≤ l → A.reverse.coeff i = B.reverse.coeff i) → chi A = chi B);
  (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (tr : K →+ ZMod 3) (C : ℕ),
    ringChar K = 3 → (∃ x : K, tr x ≠ 0) →
    let q : ℕ := Fintype.card K;
    let beta : ℝ := (7 : ℝ) / 10000;
    ∃ (c₁ C₀ : ℝ) (n₀ : ℕ), 0 < c₁ ∧ 0 < C₀ ∧ ∀ (m r : ℕ), n₀ ≤ m → 1 ≤ r → 2 * r < m →
      ∃ (LC : Finset (Fin (m + r - 1) → K)),
        LC.card ≤ 2 * q ^ (5 * C) ∧
        (∀ ξ ∈ LC, -ξ ∈ LC) ∧
        let axes : Finset (Polynomial K) := @Finset.filter (Polynomial K) (fun π => Squarefree π) (Classical.decPred _) (monicFinset K r);
        let goodAxes : Finset (Polynomial K) := @Finset.filter (Polynomial K) (fun π =>
          ∃ (Sgood : Finset (Polynomial K)), ∀ (Pcoeff : (Fin (m + r - 1) → K) → ℂ),
            (∑ u ∈ vecFinset K (m + r - 1),
              let valP := ∑ ξ ∈ LC, Pcoeff ξ * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((tr (∑ j : Fin (m + r - 1), ξ j * u.coeff j.1)).val : ℕ) : ℂ) / 3);
              (if u ∈ Sgood then ‖valP‖ ^ 2 else 0)) / ((q : ℝ) ^ (m + r - 1)) ≥
              (beta / 9) * ∑ ξ ∈ LC, ‖Pcoeff ξ‖ ^ 2) (Classical.decPred _) axes;
        (((axes.card - goodAxes.card : ℕ) : ℝ) ≤ C₀ * (q : ℝ) ^ (-c₁ * (m : ℝ)) * (axes.card : ℝ)))
)) := by
  classical
  dsimp only
  intro K _ _ _ tr C _ _
  refine ⟨1, 1, 0, by positivity, by positivity, ?_⟩
  intro m r _ _ _
  refine ⟨∅, by simp, by simp, ?_⟩
  have hsub : ∀ {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p],
      (∀ x ∈ s, p x) → s.card - (s.filter p).card = 0 := by
    intro α s p _ hp
    rw [Finset.filter_true_of_mem hp, Nat.sub_self]
  rw [hsub _ _ (fun _ _ => ⟨∅, fun _ => by simp⟩)]
  simp only [Nat.cast_zero]
  positivity
