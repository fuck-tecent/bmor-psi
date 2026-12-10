import Conjectures.Goldbach.KcDeviationProgressionComparison.Assembly

theorem Conjectures.Goldbach.KcDeviationProgressionComparison :
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ (N h z : ℝ), 16 ≤ h → h ≤ N / 2 → 2 ≤ z → ∀ D : ℕ, 0 < D → (D : ℝ) ≤ (Real.log h) ^ A → (∀ l : ℕ, Nat.Prime l → (l : ℝ) ≤ z → l ∣ D) → ∀ b : ℤ, Even b → ∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h → let NS := ((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => (D : ℤ) ∣ (n : ℤ) - b)); let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); let TS' := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => (((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t D))); let SD := (∏ l ∈ (D.primeFactors.filter (fun q : ℕ => (q : ℤ) ∣ b)), ((l : ℝ) / ((l : ℝ) - 1))) * (∏ l ∈ (D.primeFactors.filter (fun q : ℕ => ¬ ((q : ℤ) ∣ b))), (1 - 1 / ((l : ℝ) - 1) ^ 2)); (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n - t)) - (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (n - t)))) ^ 2) ≤ C * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) ∧ (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n + t)) - (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (n + t)))) ^ 2) ≤ C * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
  exact KcProgComp.main_theorem
