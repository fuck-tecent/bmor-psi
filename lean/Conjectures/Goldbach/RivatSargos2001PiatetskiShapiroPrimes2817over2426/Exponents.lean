import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Exponent comparisons in the Rivat–Sargos prime number theorem

Source: J. Rivat and P. Sargos, *Nombres premiers de la forme* ⌊nᶜ⌋,
Canadian Journal of Mathematics 53 (2001), 414–433, doi:10.4153/CJM-2001-017-0,
sections 4, 7 and 11. We write γ = 1/c. Lowercase letters for scale
parameters denote logarithms to base x. The exponential-sum estimates
preceding these comparisons are separate analytic inputs.
-/

namespace RivatSargos2001

/-- The two constraints before the improvement in section 11 give Theorem 2. -/
theorem theorem_two_exponent_range (γ : ℝ) :
    ((1 / 3 : ℝ) < (147 * γ - 119) / 23 ∧ 1 / 3 < (597 * γ - 469) / 133) ↔
      380 / 441 < γ := by
  constructor
  · rintro ⟨h, _⟩
    linarith
  · intro h
    constructor <;> linarith

/-- The improved fifth derivative bound in Lemma 10 gives the endpoint in Theorem 1. -/
theorem theorem_one_exponent_range (γ : ℝ) :
    ((1 / 3 : ℝ) < (5 * γ + 9) / 33 ∧ 1 / 3 < (939 * γ - 761) / 143) ↔
      2426 / 2817 < γ := by
  constructor
  · rintro ⟨_, h⟩
    linarith
  · intro h
    constructor <;> linarith

theorem reciprocal_exponent_range {c : ℝ} (hc : 0 < c) :
    2426 / 2817 < 1 / c ↔ c < 2817 / 2426 := by
  rw [lt_div_iff₀ hc]
  constructor <;> intro h <;> linarith

/-- Coverage of the Type I and Type II intervals in section 4 with α = 1 - γ + η.
The paper uses this reduction for c > 10/9. -/
theorem type_ranges {γ η : ℝ} (hupper : γ ≤ 9 / 10)
    (hη : 0 < η) (hsmall : η ≤ (γ - 2426 / 2817) / 10000) :
    1 / 10 ≤ 1 - γ + η ∧ 1 - γ + η < 1 / 6 ∧
      2 * (1 - γ + η) < 5 * γ - 4 - η ∧
      3 * (1 - γ) + η < (1 - (1 - γ + η)) / 2 ∧
      1 / 3 < γ - 1 / 2 - η ∧ 1 / 3 < 3 * γ - 2 - η := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Base-x exponent of the last error term on page 432.
The coordinates n, h, d and t correspond respectively to N, H, δ and Δ. -/
noncomputable def fifthDerivativeTermExponent (γ n h d t : ℝ) : ℝ :=
  (1 - n) - d + t / 2 + h / 2 + γ / 2 +
    t + 2 * n + 2 * h + 7 * t / 192 + 7 / 192 - 35 * t / 384 - 35 * n / 192

/-- Use Δ ≤ δ, H ≤ x^(1-γ+κ), and
δ = x^(4κ) log(2HN) H/N with log(2HN) ≤ x^κ. -/
theorem fifthDerivativeTermExponent_le {γ n h d t κ : ℝ}
    (ht : t ≤ d) (hh : h ≤ 1 - γ + κ) (hd : d ≤ h - n + 5 * κ) :
    fifthDerivativeTermExponent γ n h d t ≤
      2 + (761 - 939 * γ + 143 * n) / 384 + (331 / 64) * κ := by
  unfold fifthDerivativeTermExponent
  linarith only [ht, hh, hd]

/-- One positive κ works throughout N ≤ x^(1/3).
The first conclusion makes the main term of Lemma 10 dominate its
remainder, using the lower bound for the exponent of |I| λ₅^(7/16)
on page 432. The second gives a margin in the squared exponential sum. -/
theorem final_exponent_savings {γ : ℝ} (hγ : 2426 / 2817 < γ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n h d t : ℝ,
      n ≤ 1 / 3 → t ≤ d → h ≤ 1 - γ + κ → d ≤ h - n + 5 * κ →
      0 < -5 * d / 32 + 7 / 16 - 19 * n / 16 ∧
      fifthDerivativeTermExponent γ n h d t < 2 - 5 * κ := by
  let κ : ℝ := (γ - 2426 / 2817) / 10000
  refine ⟨κ, by dsimp [κ]; linarith, ?_⟩
  intro n h d t hn ht hh hd
  have hterm := fifthDerivativeTermExponent_le ht hh hd
  dsimp [κ] at hh hd hterm ⊢
  constructor
  · linarith only [hγ, hn, hh, hd]
  · linarith only [hγ, hn, hterm]


/-! ## Keeping the frequency H in the dual phase

Write s = logₓ b for a denominator block. In section 11
the common prefactor is M δ⁻¹ Δ^(1/2) H^(1/2) x^(γ/2) · Δ N² H².
The phase computation gives λ₅ of size Δ H x^γ (b/N)^5. All exponents
below use this scale for each H block. Fixed comparability constants are
omitted in exponent coordinates. -/

noncomputable def rowWeightExponent (γ n h d t : ℝ) : ℝ :=
  (1 - n) - d + t / 2 + h / 2 + γ / 2 + t + 2 * n + 2 * h

noncomputable def rowLambdaExponent (γ n h t s : ℝ) : ℝ :=
  t + h + γ + 5 * (s - n)

/-- After dividing the bound in Lemma 10 by |I|, its two terms are
λ₅^(7/192) and λ₅^(-77/192)/|I|, with |I| of size N/b. -/
noncomputable def weightedFifthMain (γ n h d t s : ℝ) : ℝ :=
  rowWeightExponent γ n h d t + 7 / 192 * rowLambdaExponent γ n h t s

noncomputable def weightedFifthError (γ n h d t s : ℝ) : ℝ :=
  rowWeightExponent γ n h d t - (n - s) - 77 / 192 * rowLambdaExponent γ n h t s

/-- Both pieces of the normalized count K⁻¹ #{k : bₖ ≥ B} in section 11
are bounded by the contribution of the smallest block B of size Δ^(-1/2).
The two exponents of that count are -2s-t and -s. -/
theorem weightedFifth_denominator_block {γ n h d t s : ℝ} (ht : t ≤ 0) (hs : -t / 2 ≤ s) :
    let s₀ := -t / 2
    weightedFifthMain γ n h d t s + (-2 * s - t) ≤ weightedFifthMain γ n h d t s₀ ∧
    weightedFifthMain γ n h d t s - s ≤ weightedFifthMain γ n h d t s₀ ∧
    weightedFifthError γ n h d t s ≤ weightedFifthError γ n h d t s₀ := by
  dsimp [weightedFifthMain, weightedFifthError, rowLambdaExponent]
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [ht, hs]

/-- Apply Δ ≤ δ first. Each resulting coefficient of logₓ δ and then
logₓ H is positive, including for the negative power of λ₅. -/
theorem weightedFifth_block_bounds {γ n h d t κ : ℝ}
    (ht : t ≤ d) (hd : d ≤ h - n + 5 * κ) (hh : h ≤ 1 - γ + κ) :
    weightedFifthMain γ n h d t (-t / 2) ≤
        2 + (761 - 939 * γ + 143 * n) / 384 + 125 / 24 * κ ∧
    weightedFifthError γ n h d t (-t / 2) ≤
        2 + (653 - 999 * γ + 539 * n) / 384 + 137 / 24 * κ := by
  unfold weightedFifthMain weightedFifthError rowWeightExponent rowLambdaExponent
  constructor <;> linarith only [ht, hd, hh]

/-- One may also absorb the second term pointwise. Even the least frequency
H = 1 gives a positive exponent of |I| λ₅^(7/16) in the required range. -/
theorem rowLambda_dominance {γ n h d t s κ : ℝ}
    (hs : -t / 2 ≤ s) (ht : t ≤ d) (hd : d ≤ h - n + 5 * κ) :
    (9 * h + 14 * γ - 33 * n - 25 * κ) / 32 ≤
      (n - s) + 7 / 16 * rowLambdaExponent γ n h t s := by
  unfold rowLambdaExponent
  linarith only [hs, ht, hd]

/-- The exponent conditions from the two independently weighted Lemma 10
terms, at N = x^(1/3). -/
theorem weightedFifth_threshold (γ : ℝ) :
    (761 - 939 * γ + 143 * (1 / 3) < 0 ∧ 653 - 999 * γ + 539 * (1 / 3) < 0) ↔
      2426 / 2817 < γ := by
  constructor
  · rintro ⟨hm, _⟩
    linarith
  · intro hγ
    constructor <;> linarith

/-- Both terms of the improved fifth derivative test save a fixed power
in the squared sum, uniformly for all 1 ≤ H ≤ x^(1-γ+κ). -/
theorem weightedFifth_uniform_savings {γ : ℝ} (hγ : 2426 / 2817 < γ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n h d t s : ℝ,
      n ≤ 1 / 3 → 0 ≤ h → h ≤ 1 - γ + κ → t ≤ d → d ≤ h - n + 5 * κ →
      -t / 2 ≤ s →
      weightedFifthMain γ n h d t (-t / 2) < 2 - 5 * κ ∧
      weightedFifthError γ n h d t s < 2 - 5 * κ ∧
      0 < (n - s) + 7 / 16 * rowLambdaExponent γ n h t s := by
  let κ := (γ - 2426 / 2817) / 10000
  refine ⟨κ, by dsimp [κ]; linarith, ?_⟩
  intro n h d t s hn h0h hh ht hd hs
  obtain ⟨hm, he⟩ := weightedFifth_block_bounds ht hd hh
  have hmono : weightedFifthError γ n h d t s ≤ weightedFifthError γ n h d t (-t / 2) := by
    unfold weightedFifthError rowLambdaExponent
    linarith only [hs]
  have hratio := rowLambda_dominance (γ := γ) hs ht hd
  dsimp [κ] at hm he hratio ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [hγ, hn, h0h, hm, he, hmono, hratio]

/-- For comparison, the two normalized terms of Lemma 9 are λ₅^(1/30)
and |I|^(-1/8) λ₅^(-1/30). With the same frequency correction, they
recover the two exponents used for Theorem 2 on pp. 430–431. -/
theorem classical_fifth_block_bounds {γ n h d t κ : ℝ}
    (ht : t ≤ d) (hd : d ≤ h - n + 5 * κ) (hh : h ≤ 1 - γ + κ) :
    let s₀ := -t / 2
    rowWeightExponent γ n h d t + rowLambdaExponent γ n h t s₀ / 30 ≤
        2 + (119 - 147 * γ + 23 * n) / 60 + 157 / 30 * κ ∧
    rowWeightExponent γ n h d t - (n - s₀) / 8 - rowLambdaExponent γ n h t s₀ / 30 ≤
        2 + (469 - 597 * γ + 133 * n) / 240 + 647 / 120 * κ := by
  dsimp [rowWeightExponent, rowLambdaExponent]
  constructor <;> linarith only [ht, hd, hh]

/-- On every denominator block both counting contributions to the main term
and the entire error term have the same saving. -/
theorem weightedFifth_all_blocks {γ : ℝ} (hγ : 2426 / 2817 < γ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n h d t s : ℝ,
      n ≤ 1 / 3 → 0 ≤ h → h ≤ 1 - γ + κ → t ≤ 0 → t ≤ d → d ≤ h - n + 5 * κ →
      -t / 2 ≤ s →
      weightedFifthMain γ n h d t s + (-2 * s - t) < 2 - 5 * κ ∧
      weightedFifthMain γ n h d t s - s < 2 - 5 * κ ∧
      weightedFifthError γ n h d t s < 2 - 5 * κ := by
  obtain ⟨κ, hκ, hall⟩ := weightedFifth_uniform_savings hγ
  refine ⟨κ, hκ, ?_⟩
  intro n h d t s hn h0h hh ht0 ht hd hs
  obtain ⟨hm, he, _⟩ := hall n h d t s hn h0h hh ht hd hs
  obtain ⟨hcount₁, hcount₂, _⟩ :=
    weightedFifth_denominator_block (γ := γ) (n := n) (h := h) (d := d) ht0 hs
  exact ⟨hcount₁.trans_lt hm, hcount₂.trans_lt hm, he⟩


end RivatSargos2001
