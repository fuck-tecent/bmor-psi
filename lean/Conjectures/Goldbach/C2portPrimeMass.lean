import Mathlib

theorem Conjectures.Goldbach.C2portPrimeMass : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n
    let B := fun (n : ℕ) (h : Polynomial K) (J : Polynomial K → Prop) (f g : Polynomial K → ℝ) => ∑ᶠ P : Polynomial K, if M n P ∧ J P then f P * g (P+h) else 0
    let U := fun (n : ℕ) (P : Polynomial K) => if Irreducible P then (n:ℝ) else 0
    let T := fun (n : ℕ) (h : Polynomial K) => (Set.ncard {P : Polynomial K | M n P ∧ Irreducible P ∧ Irreducible (P+h)} : ℝ)
    ∀ (n : ℕ) (h : Polynomial K), ∀ J : Polynomial K → Prop, (∀ P, M n P → Irreducible P → J P) → B n h J (U n) (U n) = (n:ℝ)^2*T n h) := by
  intro K _ _ _ q M B U T n h J hJ
  classical
  simp only [B, U, T, M]
  set S : Set (Polynomial K) := {P | (P.Monic ∧ P.natDegree = n) ∧ Irreducible P ∧ Irreducible (P+h)} with hSdef
  have key : ∀ P : Polynomial K, (if (P.Monic ∧ P.natDegree = n) ∧ J P then (if Irreducible P then (n:ℝ) else 0) * (if Irreducible (P+h) then (n:ℝ) else 0) else 0) = if P ∈ S then (n:ℝ)^2 else 0 := by
    intro P
    by_cases h1 : P.Monic ∧ P.natDegree = n
    · by_cases h2 : Irreducible P
      · have h3 := hJ P h1 h2
        by_cases h4 : Irreducible (P+h)
        · have : P ∈ S := ⟨h1, h2, h4⟩
          simp [h1, h2, h3, h4, this, pow_two]
        · have : P ∉ S := fun hh => h4 hh.2.2
          simp [h1, h2, h3, h4, this]
      · have : P ∉ S := fun hh => h2 hh.2.1
        simp [h2, this]
    · have : P ∉ S := fun hh => h1 hh.1
      simp [h1, this]
  rw [finsum_congr key]
  rcases S.infinite_or_finite with hs | hs
  · rw [hs.ncard]
    by_cases hn : (n:ℝ) ^ 2 = 0
    · simp [hn]
    · rw [Nat.cast_zero, mul_zero]
      apply finsum_of_infinite_support
      have : Function.support (fun P : Polynomial K => if P ∈ S then (n:ℝ)^2 else 0) = S := by
        ext P
        by_cases hP : P ∈ S
        · simp [hP, hn]
        · simp [hP]
      rw [this]
      exact hs
  · rw [finsum_eq_sum_of_support_subset (s := hs.toFinset)]
    · rw [Finset.sum_congr rfl (g := fun _ => (n:ℝ)^2)]
      · rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card S hs, mul_comm]
      · intro P hP
        rw [Set.Finite.mem_toFinset] at hP
        simp [hP]
    · intro P hP
      rw [Set.Finite.coe_toFinset]
      by_contra hc
      exact hP (by simp [hc])
