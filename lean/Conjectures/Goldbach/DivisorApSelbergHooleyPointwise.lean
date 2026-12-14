import Mathlib
import Conjectures.Goldbach.DivisorApSelbergHooleyPointwise.Bounds

open DivisorApSelbergHooley

theorem Conjectures.Goldbach.DivisorApSelbergHooleyPointwise : (by
  classical
  exact
    ∀ (ε : ℝ), 0 < ε →
      ∃ (C : ℝ), 0 < C ∧
        ∀ (X q : ℕ) (a : ℤ),
          2 ≤ X → 1 ≤ q → Nat.Coprime a.natAbs q →
          |(∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
              (n.divisors.card : ℝ)) -
           (1 / (Nat.totient q : ℝ)) *
             (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
               (n.divisors.card : ℝ))| ≤
            C * (X : ℝ)^ε * (Real.sqrt (q : ℝ) + (X : ℝ)^(1/3 : ℝ))) := by
  classical
  intro ε hε
  obtain ⟨Cs1, hCs1, hS1⟩ := S1_uniform_bound
  obtain ⟨Cd, hCd, hdiv⟩ := divisor_card_rpow_bound (δ := ε / 5) (by positivity)
  obtain ⟨Cl, hCl, hlog⟩ := one_add_log_le_rpow (δ := ε / 5) (by positivity)
  let C : ℝ := max ((4 * Cs1 + 80) * Cd ^ 2 * Cl ^ 3) (Cd + Real.sqrt 2 * Cl)
  have hC : 0 < C := by
    have h1 : 0 < (4 * Cs1 + 80) * Cd ^ 2 * Cl ^ 3 := by positivity
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro X q a hX hq ha
  change |D_ap X q a - (1 / (Nat.totient q : ℝ)) * D_cop X q| ≤
    C * (X : ℝ) ^ ε * (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ))
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hrpow_pos : 0 < (X : ℝ) ^ ε := by positivity
  by_cases hq1 : q = 1
  · subst hq1
    rw [D_ap_sub_avg_q_one, abs_zero]
    positivity
  · have hq2 : 2 ≤ q := by omega
    by_cases hqX : q ≤ X
    · have : NeZero q := ⟨by omega⟩
      have hlogq : 1 + Real.log (q : ℝ) ≤ 1 + Real.log (X : ℝ) := by
        linarith [Real.log_le_log (by exact_mod_cast hq : (0 : ℝ) < q) (by exact_mod_cast hqX : (q : ℝ) ≤ X)]
      have hlogX1 : 1 ≤ 1 + Real.log (X : ℝ) := by linarith [Real.log_nonneg hX1]
      have hlogq_cube : (1 + Real.log (q : ℝ)) ^ 2 ≤ (1 + Real.log (X : ℝ)) ^ 3 := by
        have hlogq0 : 0 ≤ 1 + Real.log (q : ℝ) := by
          linarith [Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ q)]
        have hsq : (1 + Real.log (q : ℝ)) ^ 2 ≤ (1 + Real.log (X : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlogq0 hlogq 2
        nlinarith
      let B1 : ℝ := Cs1 * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 3 *
        (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ))
      let B2 : ℝ := 20 * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 3 *
        (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ))
      have hB1 : ∀ a' : ℤ, Nat.Coprime a'.natAbs q → |S1 X q a'| ≤ B1 := fun a' ha' =>
        hS1 hX hq2 hqX ha'
      have hB2 : ∀ a' : ℤ, Nat.Coprime a'.natAbs q → |S2_tail X q a'| ≤ B2 := by
        intro a' ha'
        have ht := tail_saw_uniform_bound (X := X) hq2 ha' ((X.sqrt : ℝ) / (q : ℝ))
        have hsum_ge : Real.sqrt (q : ℝ) ≤ Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ) :=
          le_add_of_nonneg_right (by positivity)
        calc |S2_tail X q a'|
            ≤ 20 * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (q : ℝ)) ^ 2 * Real.sqrt (q : ℝ) := ht
          _ ≤ 20 * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 3 *
                (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by
              have h1 := mul_le_mul hlogq_cube hsum_ge (Real.sqrt_nonneg _) (by positivity)
              have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 20 * (((Nat.divisors q).card : ℝ) ^ 2))
              linarith
      have hB3 : ∀ a' : ℤ, Nat.Coprime a'.natAbs q → |S3_tail X q a'| ≤ B2 := by
        intro a' ha'
        have ht := tail_saw_uniform_bound (X := X) hq2 ha' 0
        have hrew : S3_tail X q a' =
            ∑ u ∈ (Finset.Ioc (q * (X.sqrt / q)) X.sqrt).filter (fun u => Nat.Coprime u q),
              VoronoiDivisorProof.saw (0 - (resInv q a' u : ℝ) / (q : ℝ)) := by
          unfold S3_tail
          refine Finset.sum_congr rfl fun u _ => by congr 1; ring
        rw [hrew]
        have hsum_ge : Real.sqrt (q : ℝ) ≤ Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ) :=
          le_add_of_nonneg_right (by positivity)
        calc |∑ u ∈ _, VoronoiDivisorProof.saw _|
            ≤ 20 * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (q : ℝ)) ^ 2 * Real.sqrt (q : ℝ) := ht
          _ ≤ 20 * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 3 *
                (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by
              have h1 := mul_le_mul hlogq_cube hsum_ge (Real.sqrt_nonneg _) (by positivity)
              have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 20 * (((Nat.divisors q).card : ℝ) ^ 2))
              linarith
      have hmain := D_ap_sub_avg_abs_le hX hq2 ha hB1 hB2 hB3
      have hdq : ((Nat.divisors q).card : ℝ) ≤ Cd * (X : ℝ) ^ (ε / 5) := by
        calc ((Nat.divisors q).card : ℝ) ≤ Cd * (q : ℝ) ^ (ε / 5) := hdiv q hq
          _ ≤ Cd * (X : ℝ) ^ (ε / 5) := by gcongr
      have hdq2 : (((Nat.divisors q).card : ℝ) ^ 2) ≤ Cd ^ 2 * ((X : ℝ) ^ (ε / 5)) ^ 2 := by
        calc (((Nat.divisors q).card : ℝ) ^ 2) ≤ (Cd * (X : ℝ) ^ (ε / 5)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hdq 2
          _ = Cd ^ 2 * ((X : ℝ) ^ (ε / 5)) ^ 2 := by ring
      have hlog3 : (1 + Real.log (X : ℝ)) ^ 3 ≤ Cl ^ 3 * ((X : ℝ) ^ (ε / 5)) ^ 3 := by
        calc (1 + Real.log (X : ℝ)) ^ 3 ≤ (Cl * (X : ℝ) ^ (ε / 5)) ^ 3 :=
              pow_le_pow_left₀ (by linarith) (hlog (X : ℝ) hX1) 3
          _ = Cl ^ 3 * ((X : ℝ) ^ (ε / 5)) ^ 3 := by ring
      have hpow5 : ((X : ℝ) ^ (ε / 5)) ^ 2 * ((X : ℝ) ^ (ε / 5)) ^ 3 = (X : ℝ) ^ ε := by
        calc ((X : ℝ) ^ (ε / 5)) ^ 2 * ((X : ℝ) ^ (ε / 5)) ^ 3
            = ((X : ℝ) ^ (ε / 5)) ^ (5 : ℕ) := by ring
          _ = (X : ℝ) ^ ((ε / 5) * (5 : ℕ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
          _ = (X : ℝ) ^ ε := by push_cast; congr 1; ring
      have hprod : (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 3 ≤
          (Cd ^ 2 * Cl ^ 3) * (X : ℝ) ^ ε := by
        calc (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 3
            ≤ (Cd ^ 2 * ((X : ℝ) ^ (ε / 5)) ^ 2) * (Cl ^ 3 * ((X : ℝ) ^ (ε / 5)) ^ 3) :=
              mul_le_mul hdq2 hlog3 (by positivity) (by positivity)
          _ = (Cd ^ 2 * Cl ^ 3) * (((X : ℝ) ^ (ε / 5)) ^ 2 * ((X : ℝ) ^ (ε / 5)) ^ 3) := by ring
          _ = (Cd ^ 2 * Cl ^ 3) * (X : ℝ) ^ ε := by rw [hpow5]
      calc |D_ap X q a - (1 / (Nat.totient q : ℝ)) * D_cop X q|
          ≤ 4 * B1 + 2 * B2 + 2 * B2 := hmain
        _ = (4 * Cs1 + 80) * ((((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 3) *
              (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by dsimp only [B1, B2]; ring
        _ ≤ (4 * Cs1 + 80) * ((Cd ^ 2 * Cl ^ 3) * (X : ℝ) ^ ε) *
              (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by
            gcongr
        _ = ((4 * Cs1 + 80) * Cd ^ 2 * Cl ^ 3) * (X : ℝ) ^ ε *
              (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by ring
        _ ≤ C * (X : ℝ) ^ ε * (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by
            gcongr
            exact le_max_left _ _
    · have hXltq : X < q := by omega
      obtain ⟨D0, hD0case, hlarge⟩ := D_ap_sub_avg_large_q hX hXltq ha
      have hXpow : (X : ℝ) ^ (ε / 5) ≤ (X : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      have hD0_le : D0 ≤ Cd * (X : ℝ) ^ ε := by
        rcases hD0case with rfl | ⟨n, hn, rfl⟩
        · positivity
        · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnX : n ≤ X := (Finset.mem_Icc.mp hn).2
          calc ((Nat.divisors n).card : ℝ) ≤ Cd * (n : ℝ) ^ (ε / 5) := hdiv n hn1
            _ ≤ Cd * (X : ℝ) ^ (ε / 5) := by gcongr
            _ ≤ Cd * (X : ℝ) ^ ε := by gcongr
      have hlog_le : 1 + Real.log (X : ℝ) ≤ Cl * (X : ℝ) ^ ε :=
        (hlog (X : ℝ) hX1).trans (mul_le_mul_of_nonneg_left hXpow hCl.le)
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hq)
      have hsum_ge : Real.sqrt (q : ℝ) ≤ Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ) :=
        le_add_of_nonneg_right (by positivity)
      calc |D_ap X q a - (1 / (Nat.totient q : ℝ)) * D_cop X q|
          ≤ D0 + Real.sqrt 2 * (1 + Real.log (X : ℝ)) * Real.sqrt (q : ℝ) := hlarge
        _ ≤ Cd * (X : ℝ) ^ ε * Real.sqrt (q : ℝ) +
              Real.sqrt 2 * (Cl * (X : ℝ) ^ ε) * Real.sqrt (q : ℝ) := by
            refine add_le_add ?_ (by gcongr)
            exact hD0_le.trans (le_mul_of_one_le_right (by positivity) hsq1)
        _ = (Cd + Real.sqrt 2 * Cl) * (X : ℝ) ^ ε * Real.sqrt (q : ℝ) := by ring
        _ ≤ C * (X : ℝ) ^ ε * (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_pos.le)
              hsum_ge (Real.sqrt_nonneg _) (by positivity)
