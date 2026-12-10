import Mathlib
import Conjectures.Goldbach.Chen1973BinaryGoldbachPrimePlusP2

/-!
# Rényi (1948): Prime plus bounded almost-prime (`1 + K`)

Follows directly with `K = 2` from Chen's `1 + 2` theorem
(`Conjectures.Goldbach.Chen1973BinaryGoldbachPrimePlusP2`).
-/

theorem Conjectures.Goldbach.Renyi1948PrimePlusBoundedAlmostPrime : (letI := Classical.propDecidable;
∃ K : ℕ, 1 ≤ K ∧ ∃ N0 : ℕ, 4 ≤ N0 ∧
  ∀ N : ℕ, N0 ≤ N → N % 2 = 0 →
    ∃ p m : ℕ, Nat.Prime p ∧ 1 ≤ m ∧ p + m = N ∧
      ∃ r : ℕ, r ≤ K ∧ ∃ qs : Fin r → ℕ,
        (∀ i : Fin r, Nat.Prime (qs i)) ∧ Finset.prod Finset.univ qs = m) := by
  classical
  obtain ⟨c_ch, N₀, hc_pos, hN₀6, hChen⟩ := Conjectures.Goldbach.Chen1973BinaryGoldbachPrimePlusP2
  refine ⟨2, by norm_num, N₀, by omega, fun N hN hEven => ?_⟩
  have hbound := hChen N hN hEven
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlhs_pos : 0 < c_ch *
      (∏ r ∈ @Finset.filter ℕ (fun r : ℕ => r.Prime ∧ (r ∣ N)) (fun _ => Classical.propDecidable _) (Finset.Icc 3 N),
        (((r : ℝ) - 1) / ((r : ℝ) - 2))) *
      (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by
    refine div_pos (mul_pos (mul_pos hc_pos (Finset.prod_pos fun r hr => ?_)) hNpos) (sq_pos_of_pos hlog_pos)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1.1
    exact div_pos (by linarith) (by linarith)
  have hcard_pos := Nat.cast_pos.mp (lt_of_lt_of_le hlhs_pos hbound)
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  refine ⟨p, N - p, hp.2.1, by omega, by omega, ?_⟩
  rcases hp.2.2 with hq | ⟨q₁, q₂, hq₁, hq₂, hmul⟩
  · refine ⟨1, by norm_num, fun _ => N - p, fun _ => hq, by simp⟩
  · refine ⟨2, le_rfl, fun i => if i = 0 then q₁ else q₂, fun i => ?_, ?_⟩
    · fin_cases i
      · simpa using hq₁
      · simpa using hq₂
    · simp [Fin.prod_univ_two, hmul]
