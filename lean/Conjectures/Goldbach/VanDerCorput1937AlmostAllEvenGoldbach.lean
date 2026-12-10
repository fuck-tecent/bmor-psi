import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

namespace Conjectures.Goldbach.VanDerCorput1937AlmostAllEvenGoldbachAux

theorem log_rpow_le (A : ℝ) (hA : 0 < A) (N : ℝ) (hN : 4 ≤ N) :
    (Real.log N) ^ A ≤ (4 * A) ^ A * N ^ (1 / 4 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have h := Real.log_le_rpow_div hN0.le (by positivity : (0 : ℝ) < 1 / (4 * A))
  have h' : Real.log N ≤ (4 * A) * N ^ (1 / (4 * A)) := by
    have e : N ^ (1 / (4 * A)) / (1 / (4 * A)) = (4 * A) * N ^ (1 / (4 * A)) := by
      field_simp
    linarith
  have h2 := Real.rpow_le_rpow hlog0 h' hA.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hN0.le _), ← Real.rpow_mul hN0.le] at h2
  have e2 : 1 / (4 * A) * A = 1 / 4 := by
    field_simp
  rwa [e2] at h2

theorem main (hE : ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ X : ℕ, X₀ ≤ X →
      ((((Finset.range (X + 1)).filter (fun n =>
        4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
          Nat.Prime p ∧ Nat.Prime (n - p))).card = 0)).card : ℕ) : ℝ) ≤
        C * (X : ℝ) ^ ((1 / 2 : ℝ) + 1 / 4))
    (inst : DecidablePred (fun n : ℕ =>
      n % 2 = 0 ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n))
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
      ((@Finset.filter ℕ (fun n : ℕ =>
        n % 2 = 0 ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n) inst
          (Finset.Icc 4 N)).card : ℝ) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
  obtain ⟨C₀, X₀, hC₀, hb⟩ := hE
  have hpow : 0 < (4 * A) ^ A := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨(C₀ + X₀) * (4 * A) ^ A, by positivity, ?_⟩
  intro N hN
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlogA : 0 < (Real.log (N : ℝ)) ^ A := Real.rpow_pos_of_pos hlogpos _
  have h34 : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = @Finset.filter ℕ (fun n : ℕ =>
        n % 2 = 0 ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n) inst
          (Finset.Icc 4 N) := ⟨_, rfl⟩
  rw [← hS]
  have hcount : (S.card : ℝ) ≤ (C₀ + X₀) * (N : ℝ) ^ (3 / 4 : ℝ) := by
    by_cases hX : X₀ ≤ N
    · have hsub : S ⊆ (Finset.range (N + 1)).filter (fun n =>
          4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
            Nat.Prime p ∧ Nat.Prime (n - p))).card = 0) := by
        intro n hn
        rw [hS, Finset.mem_filter, Finset.mem_Icc] at hn
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, hn.1.1, hn.2.1, ?_⟩
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hpp
        rw [Finset.mem_range] at hp
        exact hn.2.2 p (n - p) hpp.1 hpp.2 (by omega)
      have h1 := hb N hX
      have h2 : (S.card : ℝ) ≤ ((((Finset.range (N + 1)).filter (fun n =>
          4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
            Nat.Prime p ∧ Nat.Prime (n - p))).card = 0)).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have e : (1 / 2 : ℝ) + 1 / 4 = 3 / 4 := by norm_num
      rw [e] at h1
      have h3 : 0 ≤ (X₀ : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by positivity
      linarith
    · have h1 : S.card ≤ N := by
        calc S.card ≤ (Finset.Icc 4 N).card := by
              rw [hS]
              exact Finset.card_filter_le _ _
          _ = N + 1 - 4 := Nat.card_Icc 4 N
          _ ≤ N := by omega
      have h2 : (S.card : ℝ) ≤ (X₀ : ℝ) := by
        have h : S.card ≤ X₀ := by omega
        exact_mod_cast h
      have h3 : (X₀ : ℝ) ≤ (X₀ : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) h34
      have h4 : 0 ≤ C₀ * (N : ℝ) ^ (3 / 4 : ℝ) := by positivity
      linarith
  have hl := log_rpow_le A hA (N : ℝ) hN4
  have hsplit : (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_add hN0]
    norm_num
  have key : (N : ℝ) ^ (3 / 4 : ℝ) ≤ (4 * A) ^ A * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
    rw [le_div_iff₀ hlogA]
    calc (N : ℝ) ^ (3 / 4 : ℝ) * (Real.log (N : ℝ)) ^ A
        ≤ (N : ℝ) ^ (3 / 4 : ℝ) * ((4 * A) ^ A * (N : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (4 * A) ^ A * ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = (4 * A) ^ A * (N : ℝ) := by rw [hsplit]
  calc (S.card : ℝ) ≤ (C₀ + X₀) * (N : ℝ) ^ (3 / 4 : ℝ) := hcount
    _ ≤ (C₀ + X₀) * ((4 * A) ^ A * (N : ℝ) / (Real.log (N : ℝ)) ^ A) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (C₀ + X₀) * (4 * A) ^ A * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by ring

end Conjectures.Goldbach.VanDerCorput1937AlmostAllEvenGoldbachAux

theorem Conjectures.Goldbach.VanDerCorput1937AlmostAllEvenGoldbach : (letI := Classical.propDecidable;
∀ A : ℝ, 0 < A →
  ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 4 ≤ N →
      (((Finset.Icc 4 N).filter (fun n : ℕ =>
        n % 2 = 0 ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n)).card : ℝ) ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ A) := by
  intro A hA
  exact Conjectures.Goldbach.VanDerCorput1937AlmostAllEvenGoldbachAux.main
    (Conjectures.Goldbach.GrhGoldbachExceptionDensity LFunction_eq_zero_re (1 / 4) (by norm_num))
    _ A hA
