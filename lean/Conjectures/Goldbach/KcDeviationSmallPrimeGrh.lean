import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSmallPrimeComparison
import Conjectures.Goldbach.KcDeviationSmallPrimeGrh.Assembly

theorem Conjectures.Goldbach.KcDeviationSmallPrimeGrh : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∃ C : ℝ, 0 < C ∧ ∀ (N h : ℝ), 3 ≤ N → (Real.log (3 * N)) ^ 2 ≤ h → h ≤ Real.sqrt N → let E := 1 / Real.log (2 + min (h / (Real.log (3 * N)) ^ 2) (Real.log h)); let NS := ((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n)); (∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h → let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n) ^ 2) ≤ C * N * h ^ 2 * E ∧ (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n) ^ 2) ≤ C * N * h ^ 2 * E) ∧ (∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1 → ((NS.filter (fun n : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); (|(∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n| > ϑ * h * S n ∨ |(∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n| > ϑ * h * S n)))).card : ℝ) ≤ C * (1 / ϑ ^ 3) * N * E)) := by
  exact KcDeviationSmallPrimeGrh.kc_deviation_small_prime_grh_main
    (fun d _ ψ _ s h0 h1 hz => LFunction_eq_zero_re d ψ s h0 h1 hz)
    Conjectures.Goldbach.KcDeviationSmallPrimeComparison
