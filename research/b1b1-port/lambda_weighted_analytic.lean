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


/-! ### Raw Type-II convolution and the deep-minor bridge interface -/

/-- Uncurried direct Type-II coefficient in the `2r < N` convolution sum. -/
noncomputable def directConvolutionAt (U N : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (N + 1),
    if 2 * r < N then
      directTypeIICoefficient U r * ArithmeticFunction.vonMangoldt (N - r)
    else 0

/-- The raw Type-II sum of `answer.md` at cutoff `U` and target `N`. -/
noncomputable def rawTypeIIAt (U N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
    if U < m ∧ U < n ∧ 2 * (m * n) < N then
      lowMoebiusWeight U m * ArithmeticFunction.vonMangoldt n *
        ArithmeticFunction.vonMangoldt (N - m * n)
    else 0

/-- Raw Type-II sum with `answer.md` cutoff `U = floor(N^(1/5))`. -/
noncomputable def rawTypeII (N : ℕ) : ℝ :=
  rawTypeIIAt (⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊) N

/-- Little-o form of the raw Type-II estimate. -/
def RawTypeIILittleO : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    |rawTypeII N| ≤ ε * (N : ℝ)

lemma directTypeIICoefficient_eq_antidiagonal (U r : ℕ) :
    directTypeIICoefficient U r =
      ∑ p ∈ r.divisorsAntidiagonal.filter (fun p => U < p.1 ∧ U < p.2),
        lowMoebiusWeight U p.1 * ArithmeticFunction.vonMangoldt p.2 := by
  by_cases hr : r = 0
  · subst hr
    simp [directTypeIICoefficient, Nat.divisorsAntidiagonal_zero]
  · unfold directTypeIICoefficient
    refine Finset.sum_bij (fun a ha => (a, r / a)) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha ⊢
      obtain ⟨⟨hadvd, _⟩, hUa, hUr⟩ := ha
      have hapos : 0 < a := Nat.pos_of_dvd_of_pos hadvd (Nat.pos_of_ne_zero hr)
      refine ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hadvd, hr⟩, hUa, ?_⟩
      simpa [Nat.div_div_eq_div_mul] using hUr
    · intro a1 ha1 a2 ha2 h
      exact congrArg Prod.fst h
    · intro p hp
      simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hp
      obtain ⟨⟨hp1p2, _⟩, hU1, hU2⟩ := hp
      have hp1dvd : p.1 ∣ r := ⟨p.2, hp1p2.symm⟩
      have hp1pos : 0 < p.1 := by
        by_contra h0
        have : p.1 = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, zero_mul] at hp1p2
        exact hr hp1p2.symm
      have hdiv : r / p.1 = p.2 := by
        rw [← hp1p2]
        exact Nat.mul_div_cancel_left p.2 hp1pos
      refine ⟨p.1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨hp1dvd, hr⟩, hU1, by rw [hdiv]; exact hU2⟩
      · ext <;> simp [hdiv]
    · intro a ha
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha
      obtain ⟨⟨hadvd, _⟩, _, _⟩ := ha
      simp

theorem rawTypeIIAt_eq_directConvolution (U N : ℕ) :
    rawTypeIIAt U N = directConvolutionAt U N := by
  let S := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      (fun p : ℕ × ℕ => U < p.1 ∧ U < p.2 ∧ 2 * (p.1 * p.2) < N)
  have hL : rawTypeIIAt U N =
      ∑ p ∈ S, lowMoebiusWeight U p.1 * ArithmeticFunction.vonMangoldt p.2 *
        ArithmeticFunction.vonMangoldt (N - p.1 * p.2) := by
    unfold rawTypeIIAt
    rw [← Finset.sum_product']
    rw [← Finset.sum_filter]
  have hR : directConvolutionAt U N =
      ∑ r ∈ Finset.range (N + 1),
        ∑ p ∈ (S.filter (fun p => p.1 * p.2 = r)),
          lowMoebiusWeight U p.1 * ArithmeticFunction.vonMangoldt p.2 *
            ArithmeticFunction.vonMangoldt (N - p.1 * p.2) := by
    unfold directConvolutionAt
    apply Finset.sum_congr rfl
    intro r hr
    by_cases h2r : 2 * r < N
    · rw [ite_eq_left h2r]
      rw [directTypeIICoefficient_eq_antidiagonal]
      have hfilter :
          (S.filter (fun p : ℕ × ℕ => p.1 * p.2 = r)) =
            r.divisorsAntidiagonal.filter (fun p : ℕ × ℕ => U < p.1 ∧ U < p.2) := by
        ext p
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Nat.mem_divisorsAntidiagonal]
        constructor
        · rintro ⟨⟨⟨hp1, hp2⟩, hU1, hU2, h2p⟩, hpr⟩
          have hp1pos : 0 < p.1 := by omega
          have hp2pos : 0 < p.2 := by omega
          have hrpos : 0 < r := by
            rw [← hpr]
            exact Nat.mul_pos hp1pos hp2pos
          exact ⟨⟨hpr, Nat.pos_iff_ne_zero.mp hrpos⟩, hU1, hU2⟩
        · rintro ⟨⟨hp1p2, hrne⟩, hU1, hU2⟩
          have hp1pos : 0 < p.1 := by
            by_contra h0
            have hp10 : p.1 = 0 := Nat.eq_zero_of_not_pos h0
            rw [hp10, zero_mul] at hp1p2
            exact hrne hp1p2.symm
          have hp2pos : 0 < p.2 := by
            by_contra h0
            have hp20 : p.2 = 0 := Nat.eq_zero_of_not_pos h0
            rw [hp20, mul_zero] at hp1p2
            exact hrne hp1p2.symm
          have hp1le : p.1 ≤ r := by
            rw [← hp1p2]
            exact Nat.le_mul_of_pos_right p.1 hp2pos
          have hp2le : p.2 ≤ r := by
            rw [← hp1p2]
            exact Nat.le_mul_of_pos_left p.2 hp1pos
          refine ⟨⟨⟨?_, ?_⟩, hU1, hU2, ?_⟩, hp1p2⟩
          · omega
          · omega
          · omega
      rw [hfilter]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have hmem := Finset.mem_filter.mp hp
      have hpr : p.1 * p.2 = r := (Nat.mem_divisorsAntidiagonal.mp hmem.1).1
      rw [hpr]
    · rw [ite_eq_right h2r]
      symm
      apply Finset.sum_eq_zero
      intro p hp
      have hmem := Finset.mem_filter.mp hp
      have hpr : p.1 * p.2 = r := hmem.2
      have hS := hmem.1
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hS
      rcases hS with ⟨⟨_, _⟩, _, _, h3⟩
      omega
  have hswap := Finset.sum_fiberwise_of_maps_to
    (s := S) (t := Finset.range (N + 1)) (g := fun p : ℕ × ℕ => p.1 * p.2)
    (f := fun p => lowMoebiusWeight U p.1 * ArithmeticFunction.vonMangoldt p.2 *
      ArithmeticFunction.vonMangoldt (N - p.1 * p.2))
    (by
      intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rcases hp with ⟨⟨_, _⟩, _, _, h3⟩
      simp only [Finset.mem_range]
      omega)
  calc
    rawTypeIIAt U N = ∑ p ∈ S, lowMoebiusWeight U p.1 * ArithmeticFunction.vonMangoldt p.2 *
        ArithmeticFunction.vonMangoldt (N - p.1 * p.2) := hL
    _ = ∑ r ∈ Finset.range (N + 1),
          ∑ p ∈ (S.filter (fun p => p.1 * p.2 = r)),
            lowMoebiusWeight U p.1 * ArithmeticFunction.vonMangoldt p.2 *
              ArithmeticFunction.vonMangoldt (N - p.1 * p.2) := hswap.symm
    _ = directConvolutionAt U N := hR.symm

/-- The paper-level analytic transfer from the raw Type-II estimate to the
one-sided deep-minor formulation.  M248.9/Type-I-response supply the
GRH/Vaughan reduction on paper; formalizing it from the trusted modules is
the remaining analytic bridge. -/
def RawTypeIIImportsDeepMinor : Prop :=
  RawTypeIILittleO → LambdaWeightedTypeIIDeepMinor

theorem lambdaWeightedTypeIIDeepMinor_of_rawTypeII
    (hraw : RawTypeIILittleO) (hbridge : RawTypeIIImportsDeepMinor) :
    LambdaWeightedTypeIIDeepMinor := hbridge hraw

theorem primeDeepMinorO_of_rawTypeII
    (hraw : RawTypeIILittleO) (hbridge : RawTypeIIImportsDeepMinor) :
    PrimeDeepMinorO :=
  (primeDeepMinorO_iff_lambdaWeightedTypeII).mpr
    (lambdaWeightedTypeIIDeepMinor_of_rawTypeII hraw hbridge)

/-- An ATG height/nonvanishing system specialized to the one-sided deep-minor
value `Re Jdeep(typeII,typeII)`. -/
structure ATGDeepMinorSystem where
  Tensor : ℕ → Type
  height : ∀ N : ℕ, Tensor N → ℝ
  signedDeepMinor : ∀ N : ℕ, Tensor N → ℝ
  height_nonneg : ∀ N X, 0 ≤ height N X
  negative_signed_height_gain :
    ∀ (N : ℕ) (X : Tensor N) (e : ℝ), 0 < e →
      signedDeepMinor N X ≤ -(e * (N : ℝ)) →
      e * (N : ℝ) ≤ height N X

/-- Interface certifying `LambdaWeightedTypeIIDeepMinor` from the one-sided
signed deep-minor pairing and a sublinear ATG height budget. -/
structure ATGDeepMinorInterface where
  system : ATGDeepMinorSystem
  witness : ∀ N : ℕ, system.Tensor N
  witness_value : ∀ N : ℕ, Even N →
    system.signedDeepMinor N (witness N) =
      (Jdeep N (typeII N) (typeII N)).re
  heightBudget : ℕ → ℝ
  heightBudget_nonneg : ∀ N : ℕ, 0 ≤ heightBudget N
  witness_height_le : ∀ N : ℕ, Even N →
    system.height N (witness N) ≤ heightBudget N
  heightBudget_littleO :
    ∀ e : ℝ, 0 < e → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      heightBudget N ≤ e * (N : ℝ)

theorem lambdaWeightedTypeIIDeepMinor_of_atgDeepMinorInterface
    (I : ATGDeepMinorInterface) : LambdaWeightedTypeIIDeepMinor := by
  intro e he
  obtain ⟨N₀, hbudget⟩ := I.heightBudget_littleO (e / 2) (by positivity)
  refine ⟨max N₀ 1, ?_⟩
  intro N hN hEven
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
    exact_mod_cast (show 0 < N by omega)
  by_contra hnot
  have hneg : (Jdeep N (typeII N) (typeII N)).re ≤ -(e * (N : ℝ)) := by
    -- not (-eN ≤ value) gives value < -eN
    have hlt : (Jdeep N (typeII N) (typeII N)).re < -(e * (N : ℝ)) := lt_of_not_ge hnot
    exact le_of_lt hlt
  have hval := I.witness_value N hEven
  have hgaincond : I.system.signedDeepMinor N (I.witness N) ≤ -(e * (N : ℝ)) := by
    rw [hval]
    exact hneg
  have hgain := I.system.negative_signed_height_gain N (I.witness N) e he hgaincond
  have hupper := I.witness_height_le N hEven
  have hsmall : I.heightBudget N ≤ (e / 2) * (N : ℝ) :=
    hbudget N (le_trans (le_max_left N₀ 1) hN) hEven
  have hhalf : (e / 2) * (N : ℝ) < e * (N : ℝ) := by nlinarith
  linarith

theorem primeDeepMinorO_of_atgDeepMinorInterface
    (I : ATGDeepMinorInterface) : PrimeDeepMinorO :=
  (primeDeepMinorO_iff_lambdaWeightedTypeII).mpr
    (lambdaWeightedTypeIIDeepMinor_of_atgDeepMinorInterface I)

end

end B1B1Port.LambdaWeighted

#print axioms B1B1Port.LambdaWeighted.vonMangoldt_eq_typeI_add_directTypeII
#print axioms B1B1Port.LambdaWeighted.primeDeepMinorO_iff_lambdaWeightedTypeII
#print axioms B1B1Port.LambdaWeighted.rawTypeIIAt_eq_directConvolution
#print axioms B1B1Port.LambdaWeighted.lambdaWeightedTypeIIDeepMinor_of_atgDeepMinorInterface
#print axioms B1B1Port.LambdaWeighted.primeDeepMinorO_of_atgDeepMinorInterface
