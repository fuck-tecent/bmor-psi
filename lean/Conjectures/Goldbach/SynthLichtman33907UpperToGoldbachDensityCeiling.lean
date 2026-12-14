import Mathlib

/-!
# From a pointwise Lichtman-type upper bound to a Goldbach density ceiling

Summing the pointwise bound over the even integers `N` in `(X/2, X]` and using
`N / log(N)^2 ≤ X / log(X/2)^2` (valid because `X/2 < N ≤ X` and `log` is monotone
and positive there) turns a per-`N` Goldbach upper bound into the corresponding
summed ceiling.
-/

theorem Conjectures.Goldbach.SynthLichtman33907UpperToGoldbachDensityCeiling : (letI := Classical.propDecidable;
∀ (X : ℕ) (sing : ℕ → ℝ),
  16 ≤ X →
  let evens : Finset ℕ := (Finset.Ioc (X / 2) X).filter (fun N : ℕ => 2 ∣ N);
  (∀ N ∈ evens, 0 ≤ sing N) →
  (∀ N ∈ evens,
    (((Finset.Ico 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ) ≤
      ((33907 : ℝ) / 10000) * sing N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) →
  (∑ N ∈ evens,
    (((Finset.Ico 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ)) ≤
    ((33907 : ℝ) / 10000) * ((X : ℝ) / ((Real.log ((X : ℝ) / 2)) ^ 2)) *
      (∑ N ∈ evens, sing N)) := by
  classical
  intro X sing hX evens hpos hbd
  refine (Finset.sum_le_sum fun N hN => hbd N hN).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun N hN => ?_
  have hs : 0 ≤ sing N := hpos N hN
  have hNIoc : N ∈ Finset.Ioc (X / 2) X := by
    have h := hN
    simp only [evens, Finset.mem_filter] at h
    exact h.1
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hNIoc
  have hX16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX2N : X ≤ 2 * N := by omega
  have hhalfN : (X : ℝ) / 2 ≤ (N : ℝ) := by
    have : (X : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hX2N
    linarith
  have hhalfpos : (0 : ℝ) < (X : ℝ) / 2 := by linarith
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    have h8 : (8 : ℝ) ≤ (N : ℝ) := by linarith
    linarith
  have hMpos : 0 < Real.log ((X : ℝ) / 2) := Real.log_pos (by linarith)
  have hlogmono : Real.log ((X : ℝ) / 2) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hhalfpos hhalfN
  have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hMpos hlogmono
  have hsq : ((Real.log ((X : ℝ) / 2)) ^ 2) ≤ ((Real.log (N : ℝ)) ^ 2) :=
    pow_le_pow_left₀ (le_of_lt hMpos) hlogmono 2
  have hNle : (N : ℝ) ≤ (X : ℝ) := by exact_mod_cast hhi
  have hdiv : (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤ (X : ℝ) / ((Real.log ((X : ℝ) / 2)) ^ 2) := by
    gcongr
  have e1 : ((33907 : ℝ) / 10000) * sing N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)
      = (((33907 : ℝ) / 10000) * sing N) * ((N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) := by ring
  have e2 : ((33907 : ℝ) / 10000) * ((X : ℝ) / ((Real.log ((X : ℝ) / 2)) ^ 2)) * sing N
      = (((33907 : ℝ) / 10000) * sing N) * ((X : ℝ) / ((Real.log ((X : ℝ) / 2)) ^ 2)) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hdiv (by positivity)
