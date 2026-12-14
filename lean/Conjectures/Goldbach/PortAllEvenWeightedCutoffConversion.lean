import Mathlib

theorem Conjectures.Goldbach.PortAllEvenWeightedCutoffConversion : (by
  classical
  exact
    ∀ (b : ℝ) (N : ℕ) (f : ℝ → ℝ) (s : ℝ),
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ f x ∧ f x ≤ s) →
      let available := fun m : ℕ =>
        m.Prime ∨ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ m = r * q
      let admissible := fun m : ℕ =>
        m.Prime ∨ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ m = r * q ∧ (r : ℝ) ≤ (q : ℝ) ^ b
      let excluded := fun m : ℕ =>
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ m = r * q ∧ (q : ℝ) ^ b < (r : ℝ)
      let primesFor := fun P : ℕ → Prop => (Finset.range N).filter (fun p => p.Prime ∧ P (N - p))
      let weight := fun p : ℕ => Real.log (p : ℝ) * f (((N - p : ℕ) : ℝ) / (N : ℝ))
      (∑ p ∈ primesFor available, weight p) ≤
        ((primesFor admissible).card : ℝ) * (Real.log (N : ℝ) * s) +
          ∑ p ∈ primesFor excluded, weight p) := by
  intro b N f s hf available admissible excluded primesFor weight
  have hmem : ∀ (P : ℕ → Prop) (p : ℕ), p ∈ primesFor P ↔ p < N ∧ p.Prime ∧ P (N - p) := by
    intro P p
    simp only [primesFor, Finset.mem_filter, Finset.mem_range]
  have hs : 0 ≤ s := by
    obtain ⟨h0, h0s⟩ := hf 0 (by norm_num) (by norm_num)
    linarith
  have hx : ∀ p : ℕ, p < N →
      0 ≤ ((N - p : ℕ) : ℝ) / (N : ℝ) ∧ ((N - p : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
    intro p hpN
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := by omega
      exact_mod_cast this
    refine ⟨div_nonneg (by positivity) (le_of_lt hNpos), ?_⟩
    rw [div_le_one hNpos]
    have hle : ((N - p : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.sub_le N p
    linarith
  have hlogp : ∀ p : ℕ, p.Prime → 0 ≤ Real.log (p : ℝ) := by
    intro p hpp
    apply Real.log_nonneg
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    linarith
  have hw_nn : ∀ p : ℕ, p < N → p.Prime → 0 ≤ weight p := by
    intro p hpN hpp
    obtain ⟨hx0, hx1⟩ := hx p hpN
    obtain ⟨hf0, _⟩ := hf _ hx0 hx1
    dsimp only [weight]
    exact mul_nonneg (hlogp p hpp) hf0
  have hbound : ∀ p : ℕ, p < N → p.Prime → weight p ≤ Real.log (N : ℝ) * s := by
    intro p hpN hpp
    obtain ⟨hx0, hx1⟩ := hx p hpN
    obtain ⟨_, hfs⟩ := hf _ hx0 hx1
    have hlogle : Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
      have hp0 : 0 < p := by have := hpp.two_le; omega
      apply Real.log_le_log (by exact_mod_cast hp0)
      exact_mod_cast Nat.le_of_lt hpN
    dsimp only [weight]
    have h1 : Real.log (p : ℝ) * f (((N - p : ℕ) : ℝ) / (N : ℝ)) ≤
        Real.log (p : ℝ) * s :=
      mul_le_mul_of_nonneg_left hfs (hlogp p hpp)
    have h2 : Real.log (p : ℝ) * s ≤ Real.log (N : ℝ) * s :=
      mul_le_mul_of_nonneg_right hlogle hs
    linarith
  have hsub : primesFor available ⊆ primesFor admissible ∪ primesFor excluded := by
    intro p hp
    rw [hmem] at hp
    obtain ⟨hpN, hpprime, hpav⟩ := hp
    rw [Finset.mem_union, hmem, hmem]
    rcases hpav with hprime | ⟨r, q, hr, hq, hrq, hm⟩
    · exact Or.inl ⟨hpN, hpprime, Or.inl hprime⟩
    · by_cases hcase : ((r : ℝ)) ≤ ((q : ℝ) ^ b)
      · exact Or.inl ⟨hpN, hpprime, Or.inr ⟨r, q, hr, hq, le_of_lt hrq, hm, hcase⟩⟩
      · push_neg at hcase
        exact Or.inr ⟨hpN, hpprime, ⟨r, q, hr, hq, hrq, hm, hcase⟩⟩
  have hsum_sub : ∑ p ∈ primesFor available, weight p ≤
      ∑ p ∈ primesFor admissible ∪ primesFor excluded, weight p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp
    · obtain ⟨h1, h2, _⟩ := (hmem admissible p).mp hp
      exact hw_nn p h1 h2
    · obtain ⟨h1, h2, _⟩ := (hmem excluded p).mp hp
      exact hw_nn p h1 h2
  have hsplit : ∑ p ∈ primesFor admissible ∪ primesFor excluded, weight p ≤
      ∑ p ∈ primesFor admissible, weight p + ∑ p ∈ primesFor excluded, weight p := by
    have hdisj : Disjoint (primesFor admissible) (primesFor excluded \ primesFor admissible) :=
      Finset.disjoint_sdiff
    have hun : primesFor admissible ∪ (primesFor excluded \ primesFor admissible) =
        primesFor admissible ∪ primesFor excluded := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hPEle : ∑ p ∈ primesFor excluded \ primesFor admissible, weight p ≤
        ∑ p ∈ primesFor excluded, weight p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      intro p hp _
      obtain ⟨h1, h2, _⟩ := (hmem excluded p).mp hp
      exact hw_nn p h1 h2
    rw [← hun, Finset.sum_union hdisj]
    linarith
  have hsum_PA : ∑ p ∈ primesFor admissible, weight p ≤
      ((primesFor admissible).card : ℝ) * (Real.log (N : ℝ) * s) := by
    have h := Finset.sum_le_sum
      (fun p hp =>
        let hh := (hmem admissible p).mp hp
        hbound p hh.1 hh.2.1)
    calc ∑ p ∈ primesFor admissible, weight p
        ≤ ∑ p ∈ primesFor admissible, (Real.log (N : ℝ) * s) := h
      _ = ((primesFor admissible).card : ℝ) * (Real.log (N : ℝ) * s) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc ∑ p ∈ primesFor available, weight p
      ≤ ∑ p ∈ primesFor admissible ∪ primesFor excluded, weight p := hsum_sub
    _ ≤ ∑ p ∈ primesFor admissible, weight p + ∑ p ∈ primesFor excluded, weight p := hsplit
    _ ≤ ((primesFor admissible).card : ℝ) * (Real.log (N : ℝ) * s) +
          ∑ p ∈ primesFor excluded, weight p := by linarith
