import Mathlib
import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple

private lemma bounded_gaps_of_4tuple
    (h4 : ∀ β : Fin 4 → ℝ, (∀ i j : Fin 4, i < j → β i < β j) →
      ∃ i j : Fin 4, i < j ∧
        ∀ (ε : ℝ) (X₀ : ℕ), 0 < ε →
          ∃ (p q : ℕ), max X₀ 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
            (∀ m ∈ Finset.Ioc p (q - 1), ¬m.Prime) ∧
            |(((q - p : ℕ) : ℝ) / Real.log (p : ℝ)) - (β j - β i)| < ε) :
    ∃ C_lim : ℝ, 0 < C_lim ∧
      ∀ T : ℝ, 0 ≤ T →
        ∃ lam : ℝ, T ≤ lam ∧ lam ≤ T + C_lim ∧
          ∀ (ε : ℝ) (X₀ : ℕ), 0 < ε →
            ∃ (p q : ℕ), max X₀ 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
              (∀ m ∈ Finset.Ioc p (q - 1), ¬m.Prime) ∧
              |(((q - p : ℕ) : ℝ) / Real.log (p : ℝ)) - lam| < ε := by
  let isLim : ℝ → Prop := fun lam =>
    ∀ (ε : ℝ) (X₀ : ℕ), 0 < ε →
      ∃ (p q : ℕ), max X₀ 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
        (∀ m ∈ Finset.Ioc p (q - 1), ¬m.Prime) ∧
        |(((q - p : ℕ) : ℝ) / Real.log (p : ℝ)) - lam| < ε
  by_contra hno
  have hgap : ∀ C : ℝ, 0 < C → ∃ T : ℝ, 0 ≤ T ∧ ∀ lam : ℝ, T ≤ lam → lam ≤ T + C → ¬ isLim lam := by
    intro C hC
    by_contra h
    push Not at h
    exact hno ⟨C, hC, h⟩
  obtain ⟨T₁, hT₁, hno₁⟩ := hgap 1 (by norm_num)
  set β₁ : ℝ := T₁ + 1 / 2
  obtain ⟨T₂, hT₂, hno₂⟩ := hgap (2 * T₁ + 2) (by linarith only [hT₁])
  set β₂ : ℝ := T₂ + T₁ + 1
  obtain ⟨T₃, hT₃, hno₃⟩ := hgap (2 * β₂ + 2) (by dsimp only [β₂]; linarith only [hT₁, hT₂])
  set β₃ : ℝ := T₃ + β₂ + 1
  let β : Fin 4 → ℝ := fun k =>
    match k.1 with
    | 0 => 0
    | 1 => β₁
    | 2 => β₂
    | _ => β₃
  have hβ01 : (0 : ℝ) < β₁ := by dsimp only [β₁]; linarith only [hT₁]
  have hβ12 : β₁ < β₂ := by dsimp only [β₁, β₂]; linarith only [hT₁, hT₂]
  have hβ23 : β₂ < β₃ := by dsimp only [β₂, β₃]; linarith only [hT₃]
  have hβ_mono : ∀ i j : Fin 4, i < j → β i < β j := by
    intro ⟨iv, hi⟩ ⟨jv, hj⟩ hij
    have hlt : iv < jv := hij
    match iv, jv with
    | 0, 1 => exact hβ01
    | 0, 2 => exact hβ01.trans hβ12
    | 0, 3 => exact hβ01.trans (hβ12.trans hβ23)
    | 1, 2 => exact hβ12
    | 1, 3 => exact hβ12.trans hβ23
    | 2, 3 => exact hβ23
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      exfalso; exact absurd hlt (by decide)
    | _ + 4, _ => exfalso; omega
    | _, _ + 4 => exfalso; omega
  obtain ⟨⟨iv, hi⟩, ⟨jv, hj⟩, hij, hlim⟩ := h4 β hβ_mono
  have hlt : iv < jv := hij
  have hlim' : isLim (β ⟨jv, hj⟩ - β ⟨iv, hi⟩) := hlim
  have hcases : (iv = 0 ∧ jv = 1) ∨ (iv = 0 ∧ jv = 2) ∨ (iv = 0 ∧ jv = 3) ∨
      (iv = 1 ∧ jv = 2) ∨ (iv = 1 ∧ jv = 3) ∨ (iv = 2 ∧ jv = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hno₁ (β₁ - 0) (by dsimp only [β₁]; linarith only [hT₁]) (by dsimp only [β₁]; linarith only [hT₁]) hlim'
  · exact hno₂ (β₂ - 0) (by dsimp only [β₂]; linarith only [hT₁, hT₂]) (by dsimp only [β₂]; linarith only [hT₁, hT₂]) hlim'
  · exact hno₃ (β₃ - 0) (by dsimp only [β₃, β₂]; linarith only [hT₁, hT₂, hT₃]) (by dsimp only [β₃, β₂]; linarith only [hT₁, hT₂, hT₃]) hlim'
  · exact hno₂ (β₂ - β₁) (by dsimp only [β₁, β₂]; linarith only [hT₁, hT₂]) (by dsimp only [β₁, β₂]; linarith only [hT₁, hT₂]) hlim'
  · exact hno₃ (β₃ - β₁) (by dsimp only [β₁, β₂, β₃]; linarith only [hT₁, hT₂, hT₃]) (by dsimp only [β₁, β₂, β₃]; linarith only [hT₁, hT₂, hT₃]) hlim'
  · exact hno₃ (β₃ - β₂) (by dsimp only [β₂, β₃]; linarith only [hT₁, hT₂, hT₃]) (by dsimp only [β₂, β₃]; linarith only [hT₁, hT₂, hT₃]) hlim'

theorem Conjectures.Goldbach.Merikoski2020BoundedGapsBetweenPrimeGapLimitPoints : (letI := Classical.propDecidable;
∃ C_lim : ℝ, 0 < C_lim ∧
  ∀ T : ℝ, 0 ≤ T →
    ∃ lam : ℝ,
      T ≤ lam ∧ lam ≤ T + C_lim ∧
      ∀ (ε : ℝ) (X₀ : ℕ),
        0 < ε →
        ∃ (p q : ℕ),
          max X₀ 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
          (∀ m ∈ Finset.Ioc p (q - 1), ¬m.Prime) ∧
          |(((q - p : ℕ) : ℝ) / Real.log (p : ℝ)) - lam| < ε) :=
  bounded_gaps_of_4tuple Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple
