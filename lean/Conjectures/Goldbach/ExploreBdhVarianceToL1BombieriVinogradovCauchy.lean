import Mathlib

theorem Conjectures.Goldbach.ExploreBdhVarianceToL1BombieriVinogradovCauchy : (letI := Classical.propDecidable;
∀ (Q : Finset ℕ) (E : ℕ → ℕ → ℝ),
  (∀ q ∈ Q, 1 ≤ q) →
  (∑ q ∈ Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q), |E q a|) ^ 2 ≤
    (∑ q ∈ Q, (Nat.totient q : ℝ)) *
      (∑ q ∈ Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q), (E q a) ^ 2)) := by
  intro Q E hQ
  have hcard : ∀ q ∈ Q,
      (((Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q)).card : ℝ) = (Nat.totient q : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := hQ q hq
    congr 1
    by_cases h1 : q = 1
    · subst h1
      decide
    · have hgt : 1 < q := by omega
      have hbij : (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q) =
          (Finset.range q).filter (fun a : ℕ => Nat.Coprime q a) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        constructor
        · rintro ⟨⟨ha1, haq⟩, hcop⟩
          refine ⟨?_, hcop.symm⟩
          rcases eq_or_lt_of_le haq with rfl | hlt
          · simp at hcop
            omega
          · exact hlt
        · rintro ⟨haq, hcop⟩
          refine ⟨⟨?_, haq.le⟩, hcop.symm⟩
          by_contra ha0
          have : a = 0 := by omega
          subst this
          simp at hcop
          omega
      rw [hbij]
      rfl
  let R : ℕ → Finset ℕ := fun q => (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q)
  let S : Finset (Σ _ : ℕ, ℕ) := Q.sigma R
  have h1 : (∑ q ∈ Q, ∑ a ∈ R q, |E q a|) = ∑ x ∈ S, |E x.1 x.2| := by
    rw [Finset.sum_sigma']
  have h2 : (∑ q ∈ Q, (Nat.totient q : ℝ)) = ∑ x ∈ S, (1 : ℝ) ^ 2 := by
    have hsum : ∑ x ∈ S, (1 : ℝ) ^ 2 = ∑ q ∈ Q, ∑ _a ∈ R q, (1 : ℝ) := by
      simp [S]
    rw [hsum]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp [R, hcard q hq]
  have h3 : (∑ q ∈ Q, ∑ a ∈ R q, (E q a) ^ 2) = ∑ x ∈ S, (|E x.1 x.2|) ^ 2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_congr rfl fun x _ => (sq_abs _).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun x => |E x.1 x.2|)
  have hgoal : (∑ q ∈ Q, ∑ a ∈ R q, |E q a|) ^ 2 ≤
      (∑ q ∈ Q, (Nat.totient q : ℝ)) * (∑ q ∈ Q, ∑ a ∈ R q, (E q a) ^ 2) := by
    rw [h1, h2, h3]
    simpa only [one_mul] using hcs
  refine le_trans (le_of_eq ?_) (le_trans hgoal (le_of_eq ?_))
  · congr 1
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr (by ext a; simp [R]) fun _ _ => rfl
  · congr 1
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr (by ext a; simp [R]) fun _ _ => rfl
