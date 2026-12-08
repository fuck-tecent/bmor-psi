import Mathlib

open Finset
open scoped BigOperators

theorem Conjectures.Cuts.Refute394943b9398a82a42a07ddd5 : ¬ (by
  classical
  exact
    ∀ (b : ℤ) (x lam ζ : ℝ) (B k j : ℕ), b ≠ 0 → (Int.natAbs b : ℝ) ≤ x → 1 ≤ lam → 1 ≤ k → k ≤ B → 0 < x → 0 < ζ → ζ < 1 → 1 ≤ j →
      Real.exp (((2 : ℕ) ^ B : ℝ) * lam) ≤ Real.exp ((Real.log x) ^ ζ) →
      (Real.exp ((Real.log x) ^ ζ)) ^ 2 * x ^ (1 / 5 : ℝ) < x ^ (1 / 2 : ℝ) →
      let P : ℕ → Finset ℕ := fun i => (Finset.range (Nat.floor (Real.exp (((2 : ℕ) ^ i : ℝ) * lam)) + 1)).filter (fun p => Nat.Prime p ∧ Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lam) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lam) ∧ ¬ ((p : ℤ) ∣ b))
      let omega : ℕ → ℕ → ℕ := fun i n => ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lam) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lam) ∧ ¬ ((p : ℤ) ∣ b) ∧ p ∣ n)).card
      let Hn : ℕ → Finset ℕ := fun n => (Finset.Icc 1 B).filter (fun i => 1 ≤ omega i n)
      let gr : ℕ → ℕ → ℕ := fun n t => Nat.rec (motive := fun _ => ℕ) (sInf {h : ℕ | h ∈ Hn n}) (fun t' gt => sInf {h : ℕ | h ∈ Hn n ∧ gt + 3 ≤ h}) t
      let chains : Finset (Finset ℕ) := (Finset.powersetCard k (Finset.Icc 1 B)).filter (fun J => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 3 ≤ i - j ∨ 3 ≤ j - i)
      let AJ : Finset ℕ → Finset ℕ := fun J => (Fintype.piFinset (fun i : J => P i)).image (fun f => ∏ i : J, f i)
      let ZJ : Finset ℕ → Finset ℕ := fun J => (Finset.Icc 1 B).filter (fun i => (∀ j ∈ J, i < j ∨ j + 3 ≤ i) ∧ ∃ j ∈ J, i < j)
      let cstar : Finset ℕ → ℕ → ℝ := fun J d => if Squarefree d ∧ d.primeFactors.card = j - 1 - k ∧ Nat.Coprime d (Int.natAbs b) ∧ (d : ℝ) ≤ x ^ (1 / 5 : ℝ) ∧ (∀ i ∈ J ∪ ZJ J, omega i d = 0) then 1 else 0
      let cJ : Finset ℕ → ℕ → ℝ := fun J m => ∑ d ∈ Finset.range (m + 1), if 1 ≤ d ∧ (d : ℝ) ≤ x ^ (1 / 5 : ℝ) ∧ d ∣ m ∧ Nat.Prime (m / d) ∧ x ^ (1 / 2 : ℝ) < ((m / d : ℕ) : ℝ) then cstar J d else 0
      let W : ℕ → ℝ := fun n => ∑ J ∈ chains, ∑ a ∈ (AJ J).filter (fun a => a ∣ n), cJ J (n / a)
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 3 * x →
        ((W n = 0 ∨ W n = 1) ∧ (W n ≠ 0 → Squarefree n ∧ n.primeFactors.card = j)) ∧
        (∀ d0 q : ℕ, n = d0 * q → Nat.Prime q → x ^ (1 / 2 : ℝ) < (q : ℝ) → (d0 : ℝ) ≤ x ^ (1 / 5 : ℝ) → Nat.Coprime d0 (Int.natAbs b) → Squarefree d0 → d0.primeFactors.card = j - 1 → (∀ i ∈ Finset.range k, gr d0 i ∈ Hn d0) → (∀ i ∈ Finset.Icc 1 B, omega i d0 ≤ 1) → W n = 1)) := by
  intro h
  have hlog100 : Real.log (Real.exp 100) = 100 := Real.log_exp 100
  have h100_half : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
    rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hexp50 : (Real.exp 100) ^ (1 / 2 : ℝ) = Real.exp 50 := by
    rw [← Real.exp_mul]; norm_num
  have hexp20 : (Real.exp 100) ^ (1 / 5 : ℝ) = Real.exp 20 := by
    rw [← Real.exp_mul]; norm_num
  have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have hexp1_lt3 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hexp2_gt3 : (3 : ℝ) < Real.exp 2 := by
    have h1 : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    rw [← Real.exp_add] at h1
    norm_num at h1
    linarith
  have hexp50_gt4 : (4 : ℝ) < Real.exp 50 := by
    have h1 : Real.exp 2 < Real.exp 50 := Real.exp_lt_exp.mpr (by norm_num)
    have h2 : (4 : ℝ) < Real.exp 2 := by
      have := mul_lt_mul hexp1_gt2 hexp1_gt2.le (by norm_num) (by linarith)
      rw [← Real.exp_add] at this
      norm_num at this
      linarith
    linarith
  have hspec := h 1 (Real.exp 100) 1 (1 / 2) 1 1 1
    (by norm_num)
    (by simp)
    (by norm_num) (by norm_num) (by norm_num)
    (Real.exp_pos 100) (by norm_num) (by norm_num) (by norm_num)
    (by
      rw [hlog100, h100_half]
      apply Real.exp_le_exp.mpr
      norm_num)
    (by
      rw [hlog100, h100_half, hexp20, hexp50]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_lt_exp.mpr
      norm_num)
  let M : ℕ := Nat.floor (Real.exp 50) + 1
  obtain ⟨q, hq_prime, hM_lt_q, hq_le_2M⟩ := Nat.exists_prime_lt_and_le_two_mul M (by dsimp [M]; omega)
  have hq_gt_e50 : Real.exp 50 < (q : ℝ) := by
    have h1 : Real.exp 50 < (M : ℝ) := by
      dsimp [M]; push_cast; exact Nat.lt_floor_add_one (Real.exp 50)
    have h2 : (M : ℝ) < (q : ℝ) := by exact_mod_cast hM_lt_q
    linarith
  have hq_le_e100 : (q : ℝ) ≤ Real.exp 100 := by
    have h1 : (M : ℝ) ≤ Real.exp 50 + 1 := by
      dsimp [M]; push_cast
      linarith [Nat.floor_le (Real.exp_pos 50).le]
    have h2 : (q : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hq_le_2M
    have h3 : (2 : ℝ) * (Real.exp 50 + 1) ≤ Real.exp 50 * Real.exp 50 := by nlinarith
    rw [← Real.exp_add] at h3
    norm_num at h3
    linarith
  have hn1 : 1 ≤ 3 * q := by have := hq_prime.two_le; omega
  have hn3x : ((3 * q : ℕ) : ℝ) ≤ 3 * Real.exp 100 := by
    push_cast; linarith
  have hmain := (hspec (3 * q) hn1 hn3x).1.2
  have hcard1 : (3 * q).primeFactors.card = 1 := by
    refine (hmain ?_).2
    apply ne_of_gt
    apply lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    dsimp only
    refine le_trans ?_ (Finset.single_le_sum (a := ({1} : Finset ℕ)) ?_ ?_)
    · refine le_trans ?_ (Finset.single_le_sum (a := 3) ?_ ?_)
      · refine le_trans ?_ (Finset.single_le_sum (a := 1) ?_ ?_)
        · have hdiv : 3 * q / 3 = q := Nat.mul_div_right q (by norm_num)
          rw [hdiv, Nat.div_one]
          have hcond_cJ : 1 ≤ (1 : ℕ) ∧ ((1 : ℕ) : ℝ) ≤ (Real.exp 100) ^ (1 / 5 : ℝ) ∧
              1 ∣ q ∧ Nat.Prime q ∧ (Real.exp 100) ^ (1 / 2 : ℝ) < (q : ℝ) := by
            refine ⟨le_refl 1, ?_, one_dvd q, hq_prime, ?_⟩
            · rw [hexp20]; norm_num
            · rw [hexp50]; exact hq_gt_e50
          rw [if_pos hcond_cJ]
          have hcond_cstar : Squarefree (1 : ℕ) ∧ (1 : ℕ).primeFactors.card = 1 - 1 - 1 ∧
              Nat.Coprime 1 (Int.natAbs 1) ∧ ((1 : ℕ) : ℝ) ≤ (Real.exp 100) ^ (1 / 5 : ℝ) ∧
              (∀ i ∈ ({1} : Finset ℕ) ∪
                (Finset.Icc 1 1).filter (fun i => (∀ j ∈ ({1} : Finset ℕ), i < j ∨ j + 3 ≤ i) ∧ ∃ j ∈ ({1} : Finset ℕ), i < j),
                ((Finset.range (1 + 1)).filter (fun p => Nat.Prime p ∧
                  Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * 1) < (p : ℝ) ∧
                  (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * 1) ∧ ¬ ((p : ℤ) ∣ 1) ∧ p ∣ 1)).card = 0) := by
            refine ⟨squarefree_one, by simp, by decide, ?_, ?_⟩
            · rw [hexp20]; norm_num
            · intro i _
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro p _ hpp
              exact hpp.1.not_dvd_one hpp.2.2.2.2
          rw [if_pos hcond_cstar]
        · intro d _
          split_ifs <;> norm_num
        · exact Finset.mem_range.mpr (by have := hq_prime.two_le; omega)
      · intro a _
        apply Finset.sum_nonneg
        intro d _
        split_ifs <;> norm_num
      · rw [Finset.mem_filter]
        refine ⟨?_, dvd_mul_right 3 q⟩
        rw [Finset.mem_image]
        refine ⟨fun _ => 3, ?_, by simp⟩
        rw [Fintype.mem_piFinset]
        intro ⟨i, hi⟩
        have hi1 : i = 1 := Finset.mem_singleton.mp hi
        subst hi1
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, Nat.prime_three, ?_, ?_, by decide⟩
        · dsimp only
          have : 3 ≤ Nat.floor (Real.exp (((2 : ℕ) ^ 1 : ℝ) * 1)) := by
            apply Nat.le_floor
            norm_num
            exact hexp2_gt3.le
          omega
        · norm_num; exact hexp1_lt3
        · norm_num; exact hexp2_gt3.le
    · intro J _
      apply Finset.sum_nonneg
      intro a _
      apply Finset.sum_nonneg
      intro d _
      split_ifs <;> norm_num
    · rw [Finset.mem_filter]
      refine ⟨by decide, ?_⟩
      intro i hi j hj hij
      rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj] at hij
      exact absurd rfl hij
  have h3_ne_q : 3 ≠ q := by
    intro heq
    subst heq
    norm_num at hq_gt_e50
    linarith
  have hsub : ({3, q} : Finset ℕ) ⊆ (3 * q).primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | hEq
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, dvd_mul_right 3 q, by omega⟩
    · rw [hEq]; exact Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_mul_left q 3, by omega⟩
  have hge2 : 2 ≤ (3 * q).primeFactors.card := by
    calc 2 = ({3, q} : Finset ℕ).card := (Finset.card_pair h3_ne_q).symm
      _ ≤ (3 * q).primeFactors.card := Finset.card_le_card hsub
  omega
