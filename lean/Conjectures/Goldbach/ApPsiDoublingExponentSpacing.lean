import Mathlib

theorem Conjectures.Goldbach.ApPsiDoublingExponentSpacing : (by
  classical
  exact
    let psi := fun m a x : ℕ =>
      ∑ n ∈ (Finset.range (x+1)).filter (fun n => n % m = a % m),
        ArithmeticFunction.vonMangoldt n
    ∀ m a x d : ℕ, Odd m → Odd a → 0 < d →
      (∀ t : ℕ, 0 < t → t < d → ¬ Nat.ModEq m (2^t) 1) →
      let J := Nat.log 2 x
      let hits := (Finset.Icc 1 J).filter (fun j => Nat.ModEq m (2^j) a)
      psi m a x - psi (2*m) a x = Real.log 2 * (hits.card : ℝ) ∧
        hits.card ≤ (J+d-1)/d) := by
  intro psi m a x d hm ha hd hgap J H
  let s := (Finset.range (x+1)).filter (fun n => n % m = a % m)
  let t := (Finset.range (x+1)).filter (fun n => n % (2*m) = a % (2*m))
  change (∑ n ∈ s, ArithmeticFunction.vonMangoldt n) -
      (∑ n ∈ t, ArithmeticFunction.vonMangoldt n) = Real.log 2 * (H.card : ℝ) ∧
    H.card ≤ (J+d-1)/d
  have hit {j : ℕ} (hj : j ∈ H) : (1 ≤ j ∧ j ≤ J) ∧ Nat.ModEq m (2^j) a :=
    ⟨Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
  constructor
  -- The removed terms of nonzero weight are exactly the indicated powers of two.
  · have sub : t ⊆ s := by
      intro n hn
      obtain ⟨hx, eq⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hx, Nat.ModEq.of_dvd (dvd_mul_left m 2) eq⟩
    have ha2 := Nat.odd_iff.mp ha
    rw [← Finset.sum_sdiff_eq_sub sub, ← Finset.sum_filter_ne_zero]
    symm
    calc
      _ = ∑ _j ∈ H, Real.log 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = _ := by
        refine Finset.sum_bij (fun j _ => 2^j) ?_ ?_ ?_ ?_
        · intro j hj
          obtain ⟨⟨h1, hJ⟩, eq⟩ := hit hj
          have hx : x ≠ 0 := by
            rintro rfl
            simp [J] at hJ
            omega
          have hu := Nat.pow_le_of_le_log hx hJ
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hu), eq⟩, ?_⟩, ?_⟩
          · intro ht
            have e : 2^j % 2 = a % 2 :=
              Nat.ModEq.of_dvd (dvd_mul_right 2 m) (Finset.mem_filter.mp ht).2
            have even : Even (2^j : ℕ) := Nat.even_pow.mpr ⟨even_two, by omega⟩
            rw [Nat.even_iff.mp even, ha2] at e
            contradiction
          · exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mpr
              ((isPrimePow_nat_iff _).mpr ⟨2, j, Nat.prime_two, h1, rfl⟩)
        · intro j _ k _ he
          exact Nat.pow_right_injective (by decide : 2 ≤ 2) he
        · intro n hn
          obtain ⟨hn,hΛ⟩ := Finset.mem_filter.mp hn
          obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hn
          obtain ⟨hnx,eq⟩ := Finset.mem_filter.mp hs
          have even : Even n := by
            by_contra h
            rw [Nat.even_iff] at h
            have e : n % 2 = a % 2 := by omega
            exact ht (Finset.mem_filter.mpr ⟨hnx,
              (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr hm)).mp ⟨e,eq⟩⟩)
          obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp
            (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
          have pe : p = 2 := (hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp
            (Nat.prime_two.dvd_of_dvd_pow (even_iff_two_dvd.mp even))
          subst p
          have hkJ : k ≤ J := Nat.le_log_of_pow_le (by decide : 1 < 2)
            (Nat.le_of_lt_succ (Finset.mem_range.mp hnx))
          exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk,hkJ⟩,eq⟩,rfl⟩
        · intro j hj
          have hp := (hit hj).1.1
          rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : j ≠ 0),
              ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat]
  -- Cancelling the earlier power forces distinct hits into distinct blocks.
  · have blocks {i j : ℕ} (hi : i ∈ H) (hj : j ∈ H) (hij : i < j) :
        (i-1)/d < (j-1)/d := by
      have sep : d ≤ j-i := by
        by_contra! h
        apply hgap (j-i) (by omega) h
        apply Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr hm).pow_right i)
        rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one]
        exact (hit hj).2.trans (hit hi).2.symm
      apply (Nat.lt_div_iff_mul_lt hd).mpr
      have h := Nat.div_mul_le_self (i-1) d
      have pos := (hit hi).1.1
      omega
    rw [← Finset.card_range ((J+d-1)/d)]
    refine Finset.card_le_card_of_injOn (fun j => (j-1)/d) ?_ ?_
    · intro j hj
      have bounds := (hit hj).1
      exact Finset.mem_range.mpr ((Nat.lt_div_iff_mul_lt hd).mpr (by
        change (j-1)/d * d < J+d-1-(d-1)
        have h := Nat.div_mul_le_self (j-1) d
        omega))
    · intro i hi j hj he
      rcases lt_trichotomy i j with h|h|h
      · exact ((blocks hi hj h).ne he).elim
      · exact h
      · exact ((blocks hj hi h).ne he.symm).elim
