import Mathlib
import Conjectures.Goldbach.PerelliPintz1993ExceptionalSet7over36

theorem Conjectures.Goldbach.ExploreShortIntervalStructuredSubsetGoldbachDensityBarrier : (letI := Classical.propDecidable;
∀ (A ε : ℝ), 0 < A → 0 < ε →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (X H : ℕ) (S : Finset ℕ),
      16 ≤ X → ((X : ℝ) ^ ((1 : ℝ) / 3 + ε)) ≤ (H : ℝ) → H ≤ X →
      (∀ k ∈ S, X < k ∧ k ≤ X + H ∧ 2 ∣ k) →
      C * (H : ℝ) * ((Real.log (X : ℝ)) ^ (-A)) < (S.card : ℝ) →
      ∃ k ∈ S, ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k) := by
  classical
  intro A ε hA hε
  obtain ⟨C0, hC0, hbound⟩ :=
    Conjectures.Goldbach.PerelliPintz1993ExceptionalSet7over36 A ε hA hε
  refine ⟨C0, hC0, ?_⟩
  intro X H S hX hlen hHX hSmem hcard
  have hX4 : 4 ≤ X := by omega
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hexp : ((7 : ℝ) / 36 + ε) ≤ ((1 : ℝ) / 3 + ε) := by linarith
  have hlen' : (X : ℝ) ^ ((7 : ℝ) / 36 + ε) ≤ (H : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hX1 hexp).trans hlen
  let Q : ℕ → Prop := fun k =>
    2 ∣ k ∧ ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k
  let F : Finset ℕ := (Finset.Ioc X (X + H)).filter Q
  have hEb := hbound X H hX4 hlen' hHX
  have hFbound : (F.card : ℝ) ≤ C0 * (H : ℝ) * (Real.log (X : ℝ)) ^ (-A) := by
    convert hEb using 2
    congr 1
    ext k
    simp only [F, Q, Finset.mem_filter, Finset.mem_Ioc]
  by_contra hno
  have hSnot : ∀ k ∈ S, ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k := by
    intro k hk hg
    exact hno ⟨k, hk, hg⟩
  have hsub : S ⊆ F := by
    intro k hk
    obtain ⟨hlo, hhi, heven⟩ := hSmem k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, heven, hSnot k hk⟩
  have hcardle : (S.card : ℝ) ≤ (F.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith
