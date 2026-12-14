import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Conjectures.Goldbach.Baker1966LinearFormsInLogarithms.Proof5

/- Specializes the quantified number-field lower bound of jcobosmeta to rational integer coefficients.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Theorem31.lean -/

open Finset

theorem Conjectures.Goldbach.Baker1966LinearFormsInLogarithms : (letI := Classical.propDecidable;
∀ n : ℕ, n ≥ 1 → ∀ α : Fin n → ℕ, (∀ i, α i ≥ 2) →
  ∃ C : ℝ, C > 0 ∧ ∀ b : Fin n → ℤ,
    (∑ i : Fin n, (b i : ℝ) * Real.log (α i : ℝ)) ≠ 0 →
    ∀ B : ℕ, B ≥ 2 → (∀ i, Int.natAbs (b i) ≤ B) →
    |∑ i : Fin n, (b i : ℝ) * Real.log (α i : ℝ)| ≥ (B : ℝ) ^ (-C)) := by
  classical
  intro n hn α hα
  let σ : ℚ →+* ℂ := algebraMap ℚ ℂ
  let a : Fin n → ℚ := fun i => (α i : ℚ)
  let L : Fin n → ℂ := fun i => (Real.log (α i : ℝ) : ℂ)
  have hL (i : Fin n) : Complex.exp (L i) = σ (a i) := by
    have hp : 0 < α i := by have := hα i; omega
    change Complex.exp (Real.log (α i : ℝ) : ℂ) = σ ((α i : ℕ) : ℚ)
    rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hp)]
    simp
  obtain ⟨C, hC, hlower⟩ := Matveev.Baker.baker_effective σ a L hL
  refine ⟨C, hC, ?_⟩
  intro b hne B hB hb
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hBOne : (1 : ℝ) ≤ B := le_trans (by norm_num) hBr
  let β : Fin n → ℚ := fun i => (b i : ℚ)
  have hbsize (i : Fin n) : Matveev.Sized 1 (B : ℝ) (β i) := by
    have habs : |(b i : ℝ)| ≤ (B : ℝ) := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast hb i
    exact (Matveev.Sized.intCast (K := ℚ) (b i)).mono
      (max_le (by linarith) habs)
  have h0size : Matveev.Sized 1 (B : ℝ) (0 : ℚ) :=
    Matveev.Sized.zero.mono hBOne
  have h := hlower (B : ℝ) hBr 1 (0 : ℚ) β (by decide) (by simpa using hBOne)
    h0size.2.2.1 h0size.2.2.2 (fun i => (hbsize i).2.2)
  let r : ℝ := ∑ i : Fin n, (b i : ℝ) * Real.log (α i : ℝ)
  have hsum : σ 0 + ∑ i, σ (β i) * L i = (r : ℂ) := by
    dsimp [r]
    push_cast
    simp [β, L]
  have hr : (r : ℂ) = 0 ∨ (B : ℝ)^(-C) < ‖(r : ℂ)‖ := by
    rw [← hsum]
    exact h
  rcases hr with hzero | hbound
  · exact (hne (Complex.ofReal_eq_zero.mp hzero)).elim
  · simpa only [r, Complex.norm_real, Real.norm_eq_abs] using hbound.le
