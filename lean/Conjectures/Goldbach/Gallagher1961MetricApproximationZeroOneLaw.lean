import Conjectures.Goldbach.KoukoulopoulosMaynard2020DuffinSchaefferConjecture

open MeasureTheory

theorem Conjectures.Goldbach.Gallagher1961MetricApproximationZeroOneLaw : (letI := Classical.propDecidable;
∀ (ψ : ℕ → ℝ), (∀ q : ℕ, 0 ≤ ψ q) →
  let W : Set ℝ := {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
    Set.Infinite {q : ℕ | 1 ≤ q ∧
      ∃ a : ℤ, Nat.Coprime a.natAbs q ∧ |α - (a : ℝ) / (q : ℝ)| ≤ ψ q / (q : ℝ)}};
  MeasureTheory.volume W = 0 ∨ MeasureTheory.volume W = 1) := by
  classical
  intro ψ hψ
  let den (α : ℝ) : Set ℕ := {q | 1 ≤ q ∧ ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
    |α - (a : ℝ) / (q : ℝ)| ≤ ψ q / (q : ℝ)}
  let W := {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧ (den α).Infinite}
  change volume W = 0 ∨ volume W = 1
  by_cases hdiv : DuffinSchaeffer.DSSeriesDiverges ψ
  · right
    have hshift : ¬ Summable (fun q : ℕ => (Nat.totient (q + 1) : ℝ) *
        ψ (q + 1) / ((q + 1 : ℕ) : ℝ)) := by
      intro hs
      apply hdiv
      exact (summable_nat_add_iff 1).mp hs
    have hfull := Conjectures.Goldbach.KoukoulopoulosMaynard2020DuffinSchaefferConjecture
      ψ hψ hshift
    convert hfull using 2
    ext α
    change (0 ≤ α ∧ α ≤ 1 ∧ (den α).Infinite) ↔ (0 ≤ α ∧ α ≤ 1 ∧ _)
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    rw [Set.infinite_iff_exists_gt]
    constructor
    · intro h Q
      obtain ⟨q, hq, hQ⟩ := h Q
      obtain ⟨hq1, a, hc, herr⟩ := hq
      exact ⟨q, hQ.le, hq1, a, hc, herr⟩
    · intro h Q
      obtain ⟨q, hQ, hq1, a, hc, herr⟩ := h (Q + 1)
      exact ⟨q, ⟨hq1, a, hc, herr⟩, hQ⟩
  · left
    have hfin := (DuffinSchaeffer.duffin_schaeffer ψ hψ).2.2.2 hdiv
    have heq : W =ᵐ[volume] (∅ : Set ℝ) := by
      filter_upwards [hfin] with α hα
      change (0 ≤ α ∧ α ≤ 1 ∧ (den α).Infinite) ↔ False
      refine ⟨fun h => h.2.2 ((hα.image Prod.snd).subset ?_), False.elim⟩
      rintro q ⟨hq, a, hc, herr⟩
      exact ⟨(a, q), ⟨hq, hc, herr⟩, rfl⟩
    rw [measure_congr heq, measure_empty]
