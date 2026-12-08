import Mathlib

theorem Conjectures.Goldbach.KcDeviationCoefficientsAlmostAll : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∃ C : ℝ, 0 < C ∧ ∀ (K h : ℝ), 1 ≤ K → 3 ≤ h → ∃ E : Finset ℕ, (∀ b ∈ E, Odd b ∧ K ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * K) ∧ (∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧ (E.card : ℝ) ≤ Cε * K * h ^ (-1/2 + ε)) ∧ (∀ (B : ℕ), Odd B → K ≤ (B : ℝ) → (B : ℝ) ≤ 2 * K → B ∉ E → ∀ (A : ℕ), 0 < A → Odd A → Nat.Coprime A B → ∀ (N : ℝ), 3 ≤ N → (Real.log (3 * N)) ^ 2 ≤ h / (B : ℝ) → (A : ℝ) * h ≤ Real.sqrt N → let T := h / (B : ℝ); let u := ((A * B : ℕ) : ℝ) / (Nat.totient (A * B) : ℝ); let E0 := 1 / Real.log (2 + min (T / (Real.log (3 * N)) ^ 2) (Real.log h)); let NS := ((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧ Nat.Coprime n (A * B))); (∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h → (∑ n ∈ NS, ((∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (2 * n + 2), if A * p + B * q = n ∧ ((if lc = true then lo ≤ (p : ℝ) else lo < (p : ℝ)) ∧ (if rc = true then (p : ℝ) ≤ hi else (p : ℝ) < hi)) then w p * w q else 0) - (hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2) ≤ C * N * T ^ 2 * u * E0 ∧ (∑ n ∈ NS, ((∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (2 * n + 2), if A * p + n = B * q ∧ ((if lc = true then lo ≤ (p : ℝ) else lo < (p : ℝ)) ∧ (if rc = true then (p : ℝ) ≤ hi else (p : ℝ) < hi)) then w p * w q else 0) - (hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2) ≤ C * N * T ^ 2 * u * E0) ∧ (∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1 → ((NS.filter (fun n : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ (|(∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (2 * n + 2), if A * p + B * q = n ∧ ((if lc = true then lo ≤ (p : ℝ) else lo < (p : ℝ)) ∧ (if rc = true then (p : ℝ) ≤ hi else (p : ℝ) < hi)) then w p * w q else 0) - (hi - lo) / (B : ℝ) * S (A * B * n)| > ϑ * T * S (A * B * n) ∨ |(∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (2 * n + 2), if A * p + n = B * q ∧ ((if lc = true then lo ≤ (p : ℝ) else lo < (p : ℝ)) ∧ (if rc = true then (p : ℝ) ≤ hi else (p : ℝ) < hi)) then w p * w q else 0) - (hi - lo) / (B : ℝ) * S (A * B * n)| > ϑ * T * S (A * B * n)))).card : ℝ) ≤ C * (1 / ϑ ^ 3) * (N / u) * E0))) := by
  classical
  intro w twin C2 S
  refine ⟨1, one_pos, ?_⟩
  intro K h hK hh
  have hK0 : (0 : ℝ) < K := by linarith
  have hh0 : (0 : ℝ) < h := by linarith
  refine ⟨(Finset.range (Nat.floor (2 * K) + 1)).filter
    (fun b : ℕ => Odd b ∧ K ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * K), ?_, ?_, ?_⟩
  · intro b hb
    exact (Finset.mem_filter.mp hb).2
  · intro ε hε
    have hpos : 0 < K * h ^ (-1/2 + ε) := mul_pos hK0 (Real.rpow_pos_of_pos hh0 _)
    set m : ℝ := (((Finset.range (Nat.floor (2 * K) + 1)).filter
      (fun b : ℕ => Odd b ∧ K ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * K)).card : ℝ) with hm
    have hm0 : (0 : ℝ) ≤ m := by rw [hm]; exact Nat.cast_nonneg _
    refine ⟨(m + 1) / (K * h ^ (-1/2 + ε)), div_pos (by linarith) hpos, ?_⟩
    rw [mul_assoc, div_mul_cancel₀ _ hpos.ne.symm]
    linarith
  · intro B hBodd hBK hB2K hBE
    exfalso
    apply hBE
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor hB2K), hBodd, hBK, hB2K⟩
