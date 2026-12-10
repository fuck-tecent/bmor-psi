import Mathlib
import Conjectures.Goldbach.RedAMovingCutBoundaryDyadicExperiment

theorem Conjectures.Goldbach.RedAMovingCutBoundaryTotal : (by
  classical
  exact
    let singularSeries := fun N : ℕ => (2 : ℝ) *
      (∏' p : ℕ, if p.Prime ∧ 2 < p then
        (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ ((Finset.Icc 3 N).filter (fun p : ℕ => p.Prime ∧ p ∣ N)),
        ((p : ℝ) - 1) / ((p : ℝ) - 2))
    let discrepancy := fun (N : ℕ) =>
      ∑ q ∈ ((Finset.Ico 1 N).filter (fun q => Nat.Coprime q N)),
        ∑ n ∈ ((Finset.Ico 1 N).filter (fun n =>
          N ^ (98 : ℕ) * q ^ (200 : ℕ) < (N - n) ^ (200 : ℕ) ∧
          (N - n) ^ (200 : ℕ) ≤ N ^ (99 : ℕ) * q ^ (200 : ℕ))),
          let m := N - n
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) *
            ArithmeticFunction.vonMangoldt n *
            ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
            Real.log ((q : ℝ) / (m : ℝ)) *
            ((if n % q = N % q then (1 : ℝ) else 0) - 1 / (Nat.totient q : ℝ))

    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      |discrepancy N| ≤ ε * (N : ℝ)) := by
  classical
  intro _singularSeries discrepancy ε hε
  obtain ⟨N₀, hdyad⟩ := Conjectures.Goldbach.RedAMovingCutBoundaryDyadicExperiment ε hε
  refine ⟨N₀, ?_⟩
  intro N hN hEven
  let F : ℕ → ℝ := fun q =>
    ∑ n ∈ ((Finset.Ico 1 N).filter (fun n =>
      N ^ (98 : ℕ) * q ^ (200 : ℕ) < (N - n) ^ (200 : ℕ) ∧
      (N - n) ^ (200 : ℕ) ≤ N ^ (99 : ℕ) * q ^ (200 : ℕ))),
      let m := N - n
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) *
        ArithmeticFunction.vonMangoldt n *
        ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
        Real.log ((q : ℝ) / (m : ℝ)) *
        ((if n % q = N % q then (1 : ℝ) else 0) - 1 / (Nat.totient q : ℝ))
  let Q : Finset ℕ := (Finset.Ico 1 N).filter (fun q => Nat.Coprime q N)
  let T : Finset ℕ := Finset.range (Nat.log 2 N + 1)
  have hmaps : ∀ q ∈ Q, Nat.log 2 q ∈ T := by
    intro q hq
    have hq_ico : q ∈ Finset.Ico 1 N := (Finset.mem_filter.mp hq).1
    have hq_lt : q < N := (Finset.mem_Ico.mp hq_ico).2
    have hlog_le : Nat.log 2 q ≤ Nat.log 2 N := Nat.log_mono_right (Nat.le_of_lt hq_lt)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hlog_le)
  have hfiber : ∑ j ∈ T, ∑ q ∈ Q.filter (fun q => Nat.log 2 q = j), F q = ∑ q ∈ Q, F q :=
    Finset.sum_fiberwise_of_maps_to hmaps F
  have hband_set : ∀ j : ℕ,
      Q.filter (fun q => Nat.log 2 q = j) =
        (Finset.Ico 1 N).filter (fun q => Nat.Coprime q N ∧ 2 ^ j ≤ q ∧ q < 2 ^ (j + 1)) := by
    intro j
    apply Finset.ext
    intro q
    simp only [Q, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨⟨hq1, hqN⟩, hcop⟩, hlog⟩
      have hqne : q ≠ 0 := by omega
      have hiff := (Nat.log_eq_iff (Or.inr ⟨by omega, hqne⟩)).mp hlog
      exact ⟨⟨hq1, hqN⟩, hcop, hiff.1, hiff.2⟩
    · rintro ⟨⟨hq1, hqN⟩, hcop, hlo, hhi⟩
      have hqne : q ≠ 0 := by omega
      have hlog := (Nat.log_eq_iff (Or.inr ⟨by omega, hqne⟩)).mpr ⟨hlo, hhi⟩
      exact ⟨⟨⟨hq1, hqN⟩, hcop⟩, hlog⟩
  have hband_bound : ∀ j : ℕ,
      |∑ q ∈ Q.filter (fun q => Nat.log 2 q = j), F q| ≤
        ε * (N : ℝ) / (Nat.log 2 N + 1 : ℝ) := by
    intro j
    have h := hdyad N hN hEven j
    rw [hband_set j]
    exact h
  have htot_eq : discrepancy N = ∑ q ∈ Q, F q := rfl
  have hpos : (0 : ℝ) < (Nat.log 2 N + 1 : ℝ) := by positivity
  calc
    |discrepancy N| = |∑ q ∈ Q, F q| := by rw [htot_eq]
    _ = |∑ j ∈ T, ∑ q ∈ Q.filter (fun q => Nat.log 2 q = j), F q| := by rw [← hfiber]
    _ ≤ ∑ j ∈ T, |∑ q ∈ Q.filter (fun q => Nat.log 2 q = j), F q| :=
      Finset.abs_sum_le_sum_abs (fun j => ∑ q ∈ Q.filter (fun q => Nat.log 2 q = j), F q) T
    _ ≤ ∑ _j ∈ T, (ε * (N : ℝ) / (Nat.log 2 N + 1 : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro j _
      exact hband_bound j
    _ = (T.card : ℝ) * (ε * (N : ℝ) / (Nat.log 2 N + 1 : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.log 2 N + 1 : ℝ) * (ε * (N : ℝ) / (Nat.log 2 N + 1 : ℝ)) := by
      have hTcard : (T.card : ℝ) = (Nat.log 2 N + 1 : ℝ) := by
        dsimp only [T]
        rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
      rw [hTcard]
    _ = ε * (N : ℝ) := by
      rw [mul_comm, div_mul_cancel₀ (ε * (N : ℝ)) hpos.ne']
