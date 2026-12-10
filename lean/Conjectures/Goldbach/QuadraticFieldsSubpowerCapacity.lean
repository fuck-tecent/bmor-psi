import Mathlib

private lemma prod_rpow_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (r : ℝ) : ∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))]

private lemma subpower_aux (ε : ℝ) (hε : 0 < ε) (M : ℕ) (hM : 0 < M) :
    (2 : ℝ) ^ M.primeFactors.card ≤ (2 : ℝ) ^ (⌈(2 : ℝ) ^ (1 / ε)⌉₊) * (M : ℝ) ^ ε := by
  set t : ℝ := (2 : ℝ) ^ (1 / ε) with ht
  set S := M.primeFactors with hS
  have ht2 : ∀ p : ℕ, t ≤ (p : ℝ) → 2 ≤ (p : ℝ) ^ ε := by
    intro p hp
    have h0 : 0 ≤ t := by positivity
    calc (2 : ℝ) = t ^ ε := by
          rw [ht, ← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hε.ne']
          simp
      _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow h0 hp hε.le
  have hcard : (S.filter (fun p : ℕ => (p : ℝ) < t)).card ≤ ⌈t⌉₊ := by
    calc _ ≤ (Finset.range ⌈t⌉₊).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_range]
          exact Nat.lt_ceil.mpr hp.2
      _ = ⌈t⌉₊ := Finset.card_range _
  have hsplit : S.card = (S.filter (fun p : ℕ => (p : ℝ) < t)).card
      + (S.filter (fun p : ℕ => ¬ (p : ℝ) < t)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hlarge : (2 : ℝ) ^ (S.filter (fun p : ℕ => ¬ (p : ℝ) < t)).card
      ≤ ∏ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) < t), (p : ℝ) ^ ε := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro _ _
      norm_num
    · intro p hp
      exact ht2 p (not_lt.mp (Finset.mem_filter.mp hp).2)
  have hsmall1 : 1 ≤ ∏ p ∈ S.filter (fun p : ℕ => (p : ℝ) < t), (p : ℝ) ^ ε := by
    calc (1 : ℝ) = ∏ _p ∈ S.filter (fun p : ℕ => (p : ℝ) < t), (1 : ℝ) := by simp
      _ ≤ _ := by
        refine Finset.prod_le_prod₀ ?_ ?_
        · intro _ _
          exact zero_le_one
        · intro p hp
          have hpS := (Finset.mem_filter.mp hp).1
          exact Real.one_le_rpow
            (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hpS).one_lt.le) hε.le
  have hprod : ∏ p ∈ S, (p : ℝ) ^ ε ≤ (M : ℝ) ^ ε := by
    rw [prod_rpow_aux S (fun p : ℕ => (p : ℝ)) (fun _ _ => Nat.cast_nonneg _) ε,
      ← Nat.cast_prod]
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hε.le
    exact_mod_cast Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M)
  have hnn : 0 ≤ ∏ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) < t), (p : ℝ) ^ ε :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have hsub : (2 : ℝ) ^ (S.filter (fun p : ℕ => (p : ℝ) < t)).card ≤ (2 : ℝ) ^ ⌈t⌉₊ :=
    pow_le_pow_right₀ (by norm_num) hcard
  calc (2 : ℝ) ^ S.card
      = (2 : ℝ) ^ (S.filter (fun p : ℕ => (p : ℝ) < t)).card
        * (2 : ℝ) ^ (S.filter (fun p : ℕ => ¬ (p : ℝ) < t)).card := by rw [hsplit, pow_add]
    _ ≤ (2 : ℝ) ^ ⌈t⌉₊ * ∏ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) < t), (p : ℝ) ^ ε :=
        mul_le_mul hsub hlarge (by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ ⌈t⌉₊ * ∏ p ∈ S, (p : ℝ) ^ ε := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← Finset.prod_filter_mul_prod_filter_not S (fun p : ℕ => (p : ℝ) < t)]
        exact le_mul_of_one_le_left hnn hsmall1
    _ ≤ (2 : ℝ) ^ ⌈t⌉₊ * (M : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left hprod (by positivity)

theorem Conjectures.Goldbach.QuadraticFieldsSubpowerCapacity :
∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 0 < M →
      (2 : ℝ)^M.primeFactors.card ≤ C * (M : ℝ)^ε := by
  intro ε hε
  exact ⟨(2 : ℝ) ^ (⌈(2 : ℝ) ^ (1 / ε)⌉₊), by positivity,
    fun M hM => subpower_aux ε hε M hM⟩
