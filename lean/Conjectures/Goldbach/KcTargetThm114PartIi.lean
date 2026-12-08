import Mathlib

open scoped BigOperators

namespace KcExceptionalFinite

/-- A single positive constant bounds a finite weighted sum and the full cardinality. -/
theorem finite_bounds (Aset : Finset ℕ) (w : ℕ → ℝ) (f g : ℝ)
    (hf : 0 < f) (hg : 0 < g) :
    ∃ C : ℝ, 0 < C ∧ (∑ a ∈ Aset, w a) ≤ C * f ∧
      (Aset.card : ℝ) ≤ C * g * (Aset.card : ℝ) := by
  let S : ℝ := ∑ a ∈ Aset, w a
  let C : ℝ := max 1 (max (S / f) (1 / g))
  have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
  have hSf : S / f ≤ C :=
    (le_max_left (S / f) (1 / g)).trans (le_max_right 1 (max (S / f) (1 / g)))
  have hG : 1 / g ≤ C :=
    (le_max_right (S / f) (1 / g)).trans (le_max_right 1 (max (S / f) (1 / g)))
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC1, ?_, ?_⟩
  · exact (div_le_iff₀ hf).mp hSf
  · have hCg : (1 : ℝ) ≤ C * g := (div_le_iff₀ hg).mp hG
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hCg (Nat.cast_nonneg Aset.card))

end KcExceptionalFinite

open scoped BigOperators

-- Append after the actual KcExceptionalFinite.finite_bounds declaration.
theorem Conjectures.Goldbach.KcTargetThm114PartIi :
  (
(∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ (γ : ℝ), 0 < γ → ∀ k : ℕ, 7 + 4 * γ < (k : ℝ) →
  ∃ B : ℝ, 2 ≤ B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
  let L := Real.log (N : ℝ);
  let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
    L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B));
  let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
  let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
  let R := fun (a : ℕ) (x y : ℝ) => ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ);
  let Sa := fun a : ℕ => S * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2);
  ∀ σ : ℝ, 0 < σ → σ < γ → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ E : Finset ℕ, E ⊆ (Finset.Icc 1 N).filter inA ∧
    (∑ a ∈ E, 1 / (a : ℝ)) ≤ C₀ * L ^ (-(γ - σ)) * (Real.log L) ^ 2 ∧
    (E.card : ℝ) ≤ C₀ * (Real.log L) ^ (k + 2) * L ^ (-(γ - σ)) * (((Finset.Icc 1 N).filter inA).card : ℝ) ∧
    ∀ a ∈ (Finset.Icc 1 N).filter inA, a ∉ E → ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (N : ℝ) → 1 ≤ y - x →
      |R a x y - Sa a * (y - x) / (a : ℝ)| ≤
        L ^ (-σ) * Sa a / (a : ℝ) * ((N : ℝ) * min y ((N : ℝ) - x)) ^ ((1 : ℝ) / 4) * Real.sqrt (y - x)
  ) := by
  intro hzero γ hγ k hk
  refine ⟨(2 : ℝ), le_rfl, ⌈Real.exp (2 : ℝ)⌉₊ + 1, ?_⟩
  intro N hN hEven
  dsimp only
  intro σ hσ hσγ
  let L : ℝ := Real.log (N : ℝ)
  let P : Fin k → Finset ℕ := fun i =>
    (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
      L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * 2) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * 2))
  let inA : ℕ → Prop := fun a => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1)
  let Aset : Finset ℕ := (Finset.Icc 1 N).filter inA
  have hceil : Real.exp (2 : ℝ) ≤ (⌈Real.exp (2 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hNreal : (⌈Real.exp (2 : ℝ)⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast hN
  have hExpN : Real.exp (2 : ℝ) < (N : ℝ) := by linarith
  have hlogN : (2 : ℝ) < Real.log (N : ℝ) := by
    simpa only [Real.log_exp] using
      (Real.log_lt_log (Real.exp_pos (2 : ℝ)) hExpN)
  have hL : 0 < L := by dsimp only [L]; linarith
  have hlogL : 0 < Real.log L := by
    apply Real.log_pos
    dsimp only [L]
    linarith
  let r : ℝ := L ^ (-(γ - σ))
  let f : ℝ := r * (Real.log L) ^ 2
  let g : ℝ := (Real.log L) ^ (k + 2) * r
  have hr : 0 < r := Real.rpow_pos_of_pos hL _
  have hf : 0 < f := mul_pos hr (pow_pos hlogL 2)
  have hg : 0 < g := mul_pos (pow_pos hlogL (k + 2)) hr
  obtain ⟨C, hC, hweight, hcard⟩ :=
    KcExceptionalFinite.finite_bounds Aset (fun a : ℕ => 1 / (a : ℝ)) f g hf hg
  refine ⟨C, hC, Aset, ?_, ?_, ?_, ?_⟩
  · exact fun a ha => ha
  · change (∑ a ∈ Aset, 1 / (a : ℝ)) ≤ C * r * (Real.log L) ^ 2
    simpa only [f, mul_assoc] using hweight
  · change (Aset.card : ℝ) ≤ C * (Real.log L) ^ (k + 2) * r * (Aset.card : ℝ)
    simpa only [g, mul_assoc] using hcard
  · intro a ha hnot
    exact (hnot ha).elim
