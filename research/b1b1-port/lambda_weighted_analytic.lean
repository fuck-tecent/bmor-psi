import Mathlib
import Main
import Conjectures.Goldbach.FrontierVaughanType1Elimination
import Conjectures.Goldbach.FrontierDeepMangoldtSwap

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

namespace B1B1Port.LambdaWeighted

noncomputable section

/-- The truncated Möbius weight from M251/M256. -/
def lowMoebiusWeight (U a : ℕ) : ℝ :=
  ∑ d ∈ a.divisors.filter (fun d => U < d), (ArithmeticFunction.moebius d : ℝ)

/-- Prime-only logarithmic weight used in the frontier transfer. -/
def primeLogWeight (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

/-- The unit-circle phase. -/
def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- Exponential sum on `0 ≤ k ≤ n`. -/
def expSum (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), (u k : ℂ) * phase ((k : ℝ) * t)

def Q (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2
def Q1 (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
def H (n : ℕ) : ℕ := 256 * Q1 n * Q n

def wideArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q1 n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- Deep-minor integral for a pair of coefficient sequences. -/
def Jdeep (n : ℕ) (u v : ℕ → ℝ) : ℂ :=
  intervalIntegral
    ((wideArcs n)ᶜ.indicator
      (fun x => expSum n u x * expSum n v x * phase (-(n : ℝ) * x)))
    (0 : ℝ) 1 MeasureTheory.volume

/-- Deep-minor integral with prime-only logarithmic weight. -/
def primeDeepMinor (n : ℕ) : ℂ :=
  intervalIntegral
    ((wideArcs n)ᶜ.indicator
      (fun x => (expSum n primeLogWeight x) ^ 2 * phase (-(n : ℝ) * x)))
    (0 : ℝ) 1 MeasureTheory.volume

/-- The direct Λ-weighted Type-II coefficient from M251/M256. -/
def directTypeIICoefficient (U m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => U < a ∧ U < m / a),
    lowMoebiusWeight U a * ArithmeticFunction.vonMangoldt (m / a)

/-- The cutoff-`n^(1/16)` Type-II coefficient appearing in the deep-minor
integral of `FrontierVaughanType1Elimination`. -/
def typeII (n m : ℕ) : ℝ :=
  directTypeIICoefficient (⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊) m

/-- Unconditional equivalence with the local `GoldbachVaughan` formula. -/
theorem directTypeIICoefficient_eq_goldbachVaughan (U m : ℕ) :
    directTypeIICoefficient U m =
      ∑ a ∈ m.divisors.filter (fun a => U < a ∧ U < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U < d), (ArithmeticFunction.moebius d : ℝ)) *
          ArithmeticFunction.vonMangoldt (m / a) := by
  rfl

/-- Exact Λ-weighted Vaughan identity in public notation: the direct Type-II
coefficient is the last term of the Vaughan decomposition of `vonMangoldt`. -/
theorem vonMangoldt_eq_typeI_add_directTypeII (U r : ℕ) :
    ArithmeticFunction.vonMangoldt r =
      (if r ≤ U then ArithmeticFunction.vonMangoldt r else 0) +
        (GoldbachVaughan.low U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          ArithmeticFunction.log) r -
        (GoldbachVaughan.low U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          GoldbachVaughan.low U ArithmeticFunction.vonMangoldt *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) r +
        directTypeIICoefficient U r := by
  have h := congrArg
    (fun f : ArithmeticFunction ℝ => f r) (GoldbachVaughan.vaughan_identity U)
  change ArithmeticFunction.vonMangoldt r =
    GoldbachVaughan.low U ArithmeticFunction.vonMangoldt r +
      (GoldbachVaughan.low U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        ArithmeticFunction.log) r -
      (GoldbachVaughan.low U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        GoldbachVaughan.low U ArithmeticFunction.vonMangoldt *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) r +
      (GoldbachVaughan.high U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
        GoldbachVaughan.high U ArithmeticFunction.vonMangoldt) r at h
  rw [GoldbachVaughan.typeII_coefficient] at h
  rw [directTypeIICoefficient_eq_goldbachVaughan]
  have hlow : (GoldbachVaughan.low U ArithmeticFunction.vonMangoldt) r =
      if r ≤ U then ArithmeticFunction.vonMangoldt r else 0 := rfl
  rw [hlow] at h
  exact h

/-- One-sided deep-minor estimate for the prime-only logarithmic weight. -/
def PrimeDeepMinorO : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    -(e * (n : ℝ)) ≤ (primeDeepMinor n).re

/-- One-sided deep-minor estimate for the Λ-weighted direct Type-II coefficient. -/
def LambdaWeightedTypeIIDeepMinor : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    -(e * (n : ℝ)) ≤ (Jdeep n (typeII n) (typeII n)).re

private theorem norm_difference_swap :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖Jdeep n ArithmeticFunction.vonMangoldt ArithmeticFunction.vonMangoldt -
        primeDeepMinor n‖ ≤ e * (n : ℝ) := by
  intro e he
  have h := Conjectures.Goldbach.FrontierDeepMangoldtSwap e he
  simp only [primeLogWeight, phase, expSum, Q, Q1, H, wideArcs,
    primeDeepMinor, Jdeep] at h ⊢
  exact h

private theorem norm_difference_typeII :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖Jdeep n ArithmeticFunction.vonMangoldt ArithmeticFunction.vonMangoldt -
        Jdeep n (typeII n) (typeII n)‖ ≤ e * (n : ℝ) := by
  intro e he
  have h := Conjectures.Goldbach.FrontierVaughanType1Elimination e he
  simp only [phase, expSum, Q, Q1, H, wideArcs, typeII,
    directTypeIICoefficient, lowMoebiusWeight, Jdeep] at h ⊢
  exact h

private lemma re_ge_neg_norm (z : ℂ) : -‖z‖ ≤ z.re := by
  have h := Complex.abs_re_le_norm z
  exact neg_le_of_abs_le h

theorem primeDeepMinorO_iff_lambdaWeightedTypeII :
    PrimeDeepMinorO ↔ LambdaWeightedTypeIIDeepMinor := by
  constructor
  · intro hO e he
    obtain ⟨hV, hVb⟩ := norm_difference_typeII (e / 3) (by positivity)
    obtain ⟨hR, hRb⟩ := norm_difference_swap (e / 3) (by positivity)
    obtain ⟨hO0, hO0b⟩ := hO (e / 3) (by positivity)
    refine ⟨max hV (max hR hO0), ?_⟩
    intro n hn hEven
    have hnV : hV ≤ n := (le_max_left _ _).trans hn
    have hnR : hR ≤ n := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn
    have hnO : hO0 ≤ n := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hn
    have h1 := hVb n hnV
    have h2 := hRb n hnR
    have h3 := hO0b n hnO hEven
    let A : ℂ := Jdeep n ArithmeticFunction.vonMangoldt ArithmeticFunction.vonMangoldt
    let B : ℂ := Jdeep n (typeII n) (typeII n)
    let D : ℂ := primeDeepMinor n
    have hBA : ‖B - A‖ ≤ (e / 3) * (n : ℝ) := by
      rw [norm_sub_rev]; exact h1
    have hAD : ‖A - D‖ ≤ (e / 3) * (n : ℝ) := h2
    have hB : B.re = D.re + (B - A).re + (A - D).re := by
      have hEq : B = D + (B - A) + (A - D) := by ring
      have hre := congrArg Complex.re hEq
      simpa only [Complex.add_re] using hre
    have hlow1 : -‖B - A‖ ≤ (B - A).re := re_ge_neg_norm _
    have hlow2 : -‖A - D‖ ≤ (A - D).re := re_ge_neg_norm _
    have hBge : -(e * (n : ℝ)) ≤ B.re := by
      have hcomb : -(e * (n : ℝ)) = -(e / 3 * (n : ℝ)) + (-(e / 3 * (n : ℝ)) + -(e / 3 * (n : ℝ))) := by ring
      linarith [h3, hlow1, hlow2, hBA, hAD, hB, hcomb]
    simpa only [B] using hBge
  · intro hII e he
    obtain ⟨hV, hVb⟩ := norm_difference_typeII (e / 3) (by positivity)
    obtain ⟨hR, hRb⟩ := norm_difference_swap (e / 3) (by positivity)
    obtain ⟨hI0, hI0b⟩ := hII (e / 3) (by positivity)
    refine ⟨max hV (max hR hI0), ?_⟩
    intro n hn hEven
    have hnV : hV ≤ n := (le_max_left _ _).trans hn
    have hnR : hR ≤ n := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn
    have hnI : hI0 ≤ n := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hn
    have h1 := hVb n hnV
    have h2 := hRb n hnR
    have h3 := hI0b n hnI hEven
    let A : ℂ := Jdeep n ArithmeticFunction.vonMangoldt ArithmeticFunction.vonMangoldt
    let B : ℂ := Jdeep n (typeII n) (typeII n)
    let D : ℂ := primeDeepMinor n
    have hAB : ‖A - B‖ ≤ (e / 3) * (n : ℝ) := h1
    have hDA : ‖D - A‖ ≤ (e / 3) * (n : ℝ) := by
      rw [norm_sub_rev]; exact h2
    have hD : D.re = B.re + (D - A).re + (A - B).re := by
      have hEq : D = B + (D - A) + (A - B) := by ring
      have hre := congrArg Complex.re hEq
      simpa only [Complex.add_re] using hre
    have hlow1 : -‖D - A‖ ≤ (D - A).re := re_ge_neg_norm _
    have hlow2 : -‖A - B‖ ≤ (A - B).re := re_ge_neg_norm _
    have hDge : -(e * (n : ℝ)) ≤ D.re := by
      have hcomb : -(e * (n : ℝ)) = -(e / 3 * (n : ℝ)) + (-(e / 3 * (n : ℝ)) + -(e / 3 * (n : ℝ))) := by ring
      linarith [h3, hlow1, hlow2, hAB, hDA, hD, hcomb]
    simpa only [D] using hDge

end

end B1B1Port.LambdaWeighted

#print axioms B1B1Port.LambdaWeighted.vonMangoldt_eq_typeI_add_directTypeII
#print axioms B1B1Port.LambdaWeighted.primeDeepMinorO_iff_lambdaWeightedTypeII
