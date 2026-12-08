import Mathlib
import Main

theorem Conjectures.Goldbach.KcTargetProp118Converse : (∀ (k : ℕ), 1 ≤ k → ∀ B : ℝ, 2 ≤ B → ∀ ϑ : ℝ, 0 < ϑ → ϑ < 1 →
  (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ);
    let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
      L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B));
    let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
      ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
    let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
    let R := fun a : ℕ => ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ);
    let Sa := fun a : ℕ => S * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2);
    ∑ a ∈ (Finset.Icc 1 N).filter inA, |R a - Sa a * (N : ℝ) / (a : ℝ)| ≤
      ϑ * ∑ a ∈ (Finset.Icc 1 N).filter inA, Sa a * (N : ℝ) / (a : ℝ)) →
  ∃ c : ℝ, 0 < c ∧ ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f), 3 ≤ f → χ.IsPrimitive →
    (∀ n : ℕ, (χ (n : ZMod f)).im = 0) → ∀ β : ℝ, DirichletCharacter.LFunction χ (β : ℂ) = 0 →
      β ≤ 1 - c / Real.log (f : ℝ)) := by
  intro k hk B hB ϑ hϑ hϑ' htarget
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨Real.log 3 / 2, by positivity, ?_⟩
  intro f _ χ hf hprim hreal β hzero
  have hnon : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hprim
    omega
  have hhalf : β ≤ 1 / 2 := by
    by_contra! hβ
    exact LFunction_ne_zero_of_half_lt_re f χ (β : ℂ)
      (by simpa only [Complex.ofReal_re] using hβ) (Or.inl hnon) hzero
  have hlog : Real.log 3 ≤ Real.log (f : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hf)
  have hdiv : Real.log 3 / 2 / Real.log (f : ℝ) ≤ 1 / 2 :=
    (div_le_iff₀ (hlog3.trans_le hlog)).2 (by linarith)
  linarith
