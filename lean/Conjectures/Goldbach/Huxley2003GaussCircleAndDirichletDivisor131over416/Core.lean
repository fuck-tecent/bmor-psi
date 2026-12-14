import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic
import Conjectures.Goldbach.Sierpinski1906GaussCircleOneThirdBound.CircleOctantDiscrepancy
import Conjectures.Goldbach.Sierpinski1906GaussCircleOneThirdBound.SawtoothApproximation
import Conjectures.Goldbach.Sierpinski1906GaussCircleOneThirdBound.VanDerCorput
import Conjectures.Goldbach.Hardy1916CircleAndDivisorOmegaQuarter.DivisorArithmetic

/-!
Core definitions, unconditional identities, Fourier sawtooth reductions, elementary
frequency summation bounds, and Weyl-van der Corput differencing for the Huxley (2003)
131/416 Gauss circle and Dirichlet divisor problem reduction.
-/

noncomputable section

open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.AnalyticTools.Summation
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416

section Definitions

/-- The centred fractional part `{t} - 1/2`. -/
def saw (t : ℝ) : ℝ := Int.fract t - 1 / 2

lemma abs_saw_le (t : ℝ) : |saw t| ≤ 1 / 2 :=
  abs_le.mpr ⟨by unfold saw; linarith [Int.fract_nonneg t],
    by unfold saw; linarith [Int.fract_lt_one t]⟩

/-- The circle-arc ordinate `sqrt (N - m ^ 2)`. -/
def circlePhase (N m : ℕ) : ℝ := Real.sqrt ((N : ℝ) - (m : ℝ) ^ 2)

/-- The hyperbola ordinate `N / m`. -/
def hyperbolaPhase (N m : ℕ) : ℝ := (N : ℝ) / (m : ℝ)

/-- The octant cut-off `floor (sqrt (N / 2))`. -/
def circleCut (N : ℕ) : ℕ := ⌊Real.sqrt ((N : ℝ) / 2)⌋₊

/-- The fractional-part sum along the circle arc in the first octant. -/
def circleSawSum (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (circleCut N), saw (circlePhase N m)

/-- The fractional-part sum along the hyperbola up to the diagonal. -/
def divisorSawSum (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (Nat.sqrt N), saw (hyperbolaPhase N m)

/-- Number of integer points in the closed disc of squared radius `N`. -/
def latticeCount (N : ℕ) : ℝ :=
  (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} : ℝ)

/-- The Gauss circle error term. -/
def circleError (N : ℕ) : ℝ := latticeCount N - Real.pi * (N : ℝ)

/-- The summatory divisor function. -/
def divisorSum (N : ℕ) : ℝ :=
  Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ((Nat.divisors n).card : ℝ))

/-- The Dirichlet divisor error term relative to a candidate constant `γ`. -/
def divisorError (γ : ℝ) (N : ℕ) : ℝ :=
  divisorSum N - ((N : ℝ) * Real.log (N : ℝ) + (2 * γ - 1) * (N : ℝ))

/-- The Huxley majorant `N ^ (131 / 416) * (log N) ^ Λ`. -/
def huxleyBound (Λ : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ ((131 : ℝ) / 416) * Real.log (N : ℝ) ^ Λ

/-- Huxley (2003) for the circle arc: the octant fractional-part sum is
`O (N ^ (131 / 416) * (log N) ^ Λ)`. -/
def HuxleyCircleCurve (Λ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → |circleSawSum N| ≤ C * huxleyBound Λ N

/-- Huxley (2003) for the hyperbola: the fractional-part sum below the diagonal is
`O (N ^ (131 / 416) * (log N) ^ Λ)`. -/
def HuxleyHyperbolaCurve (Λ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → |divisorSawSum N| ≤ C * huxleyBound Λ N

/-- The combined Huxley lattice-curve estimate. -/
def HuxleyLatticeCurve (Λ₁ Λ₂ : ℝ) : Prop :=
  HuxleyCircleCurve Λ₁ ∧ HuxleyHyperbolaCurve Λ₂

/-- Dyadic block form for the circle arc. -/
def HuxleyCircleDyadic (Λ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ 2 * a →
    b ≤ circleCut N →
    |∑ m ∈ Finset.Icc a b, saw (circlePhase N m)| ≤ C * huxleyBound Λ N

/-- Dyadic block form for the hyperbola. -/
def HuxleyHyperbolaDyadic (Λ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ 2 * a →
    b ≤ Nat.sqrt N →
    |∑ m ∈ Finset.Icc a b, saw (hyperbolaPhase N m)| ≤ C * huxleyBound Λ N

/-- The epsilon form of the two fractional-part estimates. -/
def SawtoothEps : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    |circleSawSum N| ≤ C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) ∧
    |divisorSawSum N| ≤ C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε)

/-- The frozen target statement, verbatim. -/
def Frozen : Prop := (letI := Classical.propDecidable;
∃ γ : ℝ,
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N →
        |(Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} : ℝ) -
          Real.pi * (N : ℝ)| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) ∧
        |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ((Nat.divisors n).card : ℝ))) -
          ((N : ℝ) * Real.log (N : ℝ) + (2 * γ - 1) * (N : ℝ))| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε))

end Definitions

section HarmonicLimit

lemma real_harmonic (n : ℕ) :
    (harmonic n : ℝ) = Finset.sum (Finset.Icc 1 n) (fun k : ℕ => (1 : ℝ) / (k : ℝ)) := by
  simp [harmonic_eq_sum_Icc, Rat.cast_sum, one_div]

/-- Part 1: `H_M - log M` tends to the Euler-Mascheroni constant. -/
theorem harmonic_sub_log_tendsto :
    Tendsto
      (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) -
        Real.log (M : ℝ))
      atTop (nhds Real.eulerMascheroniConstant) := by
  simpa only [real_harmonic] using Real.tendsto_harmonic_sub_log

/-- Part 1 in existential form. -/
theorem exists_harmonic_limit :
    ∃ γ : ℝ, Tendsto
      (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) -
        Real.log (M : ℝ))
      atTop (nhds γ) :=
  ⟨Real.eulerMascheroniConstant, harmonic_sub_log_tendsto⟩

/-- Any limit of `H_M - log M` is the Euler-Mascheroni constant. -/
theorem eq_eulerMascheroni_of_tendsto {γ : ℝ}
    (h : Tendsto
      (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) -
        Real.log (M : ℝ))
      atTop (nhds γ)) :
    γ = Real.eulerMascheroniConstant :=
  tendsto_nhds_unique h harmonic_sub_log_tendsto

end HarmonicLimit

section LogPowerAndBookkeeping

/-- Any real power of the logarithm is dominated by any positive power. -/
theorem log_rpow_le (Λ ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x → Real.log x ^ Λ ≤ K * x ^ ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hΛ : Λ ≤ 0
  · refine ⟨Real.log 2 ^ Λ, Real.rpow_pos_of_pos hlog2 Λ, fun x hx => ?_⟩
    have h1 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have h2 : Real.log x ^ Λ ≤ Real.log 2 ^ Λ := Real.rpow_le_rpow_of_nonpos hlog2 h1 hΛ
    have h3 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow (by linarith) hε.le
    have h4 : 0 < Real.log 2 ^ Λ := Real.rpow_pos_of_pos hlog2 Λ
    nlinarith
  · have hΛ' : 0 < Λ := lt_of_not_ge hΛ
    obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * Λ = ε :=
      ⟨ε / Λ, div_pos hε hΛ', by field_simp⟩
    refine ⟨(1 / δ) ^ Λ, Real.rpow_pos_of_pos (by positivity) Λ, fun x hx => ?_⟩
    have hx0 : 0 ≤ x := by linarith
    have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have h1 : Real.log x ≤ x ^ δ / δ := Real.log_le_rpow_div hx0 hδpos
    have h2 : Real.log x ^ Λ ≤ (x ^ δ / δ) ^ Λ := Real.rpow_le_rpow hl0 h1 hΛ'.le
    have h3 : (x ^ δ / δ) ^ Λ = (1 / δ) ^ Λ * x ^ ε := by
      rw [div_eq_mul_one_div, Real.mul_rpow (Real.rpow_nonneg hx0 δ) (by positivity),
        ← Real.rpow_mul hx0, hδ]
      ring
    linarith

lemma huxleyBound_nonneg (Λ : ℝ) (N : ℕ) : 0 ≤ huxleyBound Λ N := by
  unfold huxleyBound
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    simp
  · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast h
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (Real.log_nonneg h1) _)

theorem huxleyBound_le_eps (Λ ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      huxleyBound Λ N ≤ K * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) := by
  obtain ⟨K, hK, h⟩ := log_rpow_le Λ ε hε
  refine ⟨K, hK, fun N hN => ?_⟩
  have hx : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  unfold huxleyBound
  rw [Real.rpow_add hpos]
  have h1 := h N hx
  have h2 : 0 ≤ (N : ℝ) ^ ((131 : ℝ) / 416) := Real.rpow_nonneg hpos.le _
  exact (mul_le_mul_of_nonneg_left h1 h2).trans (le_of_eq (by ring))

theorem huxleyBound_lower (Λ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → c ≤ huxleyBound Λ N := by
  obtain ⟨K, hK, h⟩ := log_rpow_le (-Λ) ((131 : ℝ) / 416) (by norm_num)
  refine ⟨1 / K, by positivity, fun N hN => ?_⟩
  have hx : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have h1 := h N hx
  rw [Real.rpow_neg hlog.le] at h1
  have hp : 0 < Real.log (N : ℝ) ^ Λ := Real.rpow_pos_of_pos hlog Λ
  have h2 : 1 ≤ K * (N : ℝ) ^ ((131 : ℝ) / 416) * Real.log (N : ℝ) ^ Λ := by
    have h3 := mul_le_mul_of_nonneg_right h1 hp.le
    rwa [inv_mul_cancel₀ hp.ne'] at h3
  unfold huxleyBound
  rw [div_le_iff₀ hK]
  linarith

lemma one_le_rpow_eps (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 2 ≤ N) :
    (1 : ℝ) ≤ (N : ℝ) ^ (((131 : ℝ) / 416) + ε) := by
  have hx : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact Real.one_le_rpow (by linarith) (by positivity)

lemma rpow_131_le_huxleyBound {Λ : ℝ} (hΛ : 0 ≤ Λ) {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ ((131 : ℝ) / 416) ≤ (Real.log 2) ^ (-Λ) * huxleyBound Λ N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hr : (Real.log 2) ^ Λ ≤ (Real.log (N : ℝ)) ^ Λ := Real.rpow_le_rpow hlog2.le hlogN hΛ
  have hinv : (Real.log 2) ^ (-Λ) * (Real.log 2) ^ Λ = 1 := by
    rw [Real.rpow_neg hlog2.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hlog2 Λ).ne']
  unfold huxleyBound
  calc (N : ℝ) ^ ((131 : ℝ) / 416)
      = (N : ℝ) ^ ((131 : ℝ) / 416) * ((Real.log 2) ^ (-Λ) * (Real.log 2) ^ Λ) := by rw [hinv, mul_one]
    _ = (Real.log 2) ^ (-Λ) * ((N : ℝ) ^ ((131 : ℝ) / 416) * (Real.log 2) ^ Λ) := by ring
    _ ≤ (Real.log 2) ^ (-Λ) * ((N : ℝ) ^ ((131 : ℝ) / 416) * (Real.log (N : ℝ)) ^ Λ) := by
        gcongr

lemma abs_le_of_add_mul {E S k b C Y c : ℝ} (hk : 0 ≤ k) (h1 : |E + k * S| ≤ b)
    (h2 : |S| ≤ C * Y) (hY : c ≤ Y) (hc : 0 < c) (hb : 0 ≤ b) :
    |E| ≤ (b / c + k * C) * Y := by
  have h3 : b ≤ b / c * Y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith
  have h4 := abs_le.mp h1
  have h5 := abs_le.mp h2
  have h6 := mul_le_mul_of_nonneg_left h5.1 hk
  have h7 := mul_le_mul_of_nonneg_left h5.2 hk
  rw [abs_le]
  constructor <;> nlinarith

lemma abs_le_div_of_add_mul {E S k b C Y c : ℝ} (hk : 0 < k) (h1 : |E + k * S| ≤ b)
    (h2 : |E| ≤ C * Y) (hY : c ≤ Y) (hc : 0 < c) (hb : 0 ≤ b) :
    |S| ≤ (b / c + C) / k * Y := by
  have h3 : b ≤ b / c * Y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith
  have h4 : |k * S| ≤ b + C * Y := by
    have h5 : k * S = (E + k * S) - E := by ring
    rw [h5]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  rw [abs_mul, abs_of_pos hk] at h4
  rw [div_mul_eq_mul_div, le_div_iff₀ hk]
  nlinarith

end LogPowerAndBookkeeping

section CircleAndDivisorIdentities

lemma latticeCount_eq (N : ℕ) : latticeCount N = gaussCircleCount (N : ℝ) := by
  classical
  have hset : {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} =
      (↑(gaussCircleFinset (N : ℝ)) : Set (ℤ × ℤ)) := by
    ext p
    change (_ : ℤ) ≤ _ ↔ p ∈ gaussCircleFinset _
    rw [mem_gaussCircleFinset]
    exact_mod_cast (Iff.rfl : p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ) ↔ _)
  unfold latticeCount
  change (Nat.card ↥({p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} : Set _) : ℝ) = _
  rw [hset]
  simp [gaussCircleCount]

/-- Gauss circle problem by octant symmetry and Euler-Maclaurin. -/
theorem abs_circleError_add_sawSum_le (N : ℕ) (hN : 1 ≤ N) :
    |circleError N + 8 * circleSawSum N| ≤ 8 := by
  have hx : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h := abs_gaussCircleError_add_octant_sawtooth_le hx
  have e1 : gaussCircleError (N : ℝ) = circleError N := by
    unfold gaussCircleError circleError
    rw [latticeCount_eq]
  have e2 : ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt ((N : ℝ) / 2)⌋₊, sawtooth (circleArc (N : ℝ) n) =
      circleSawSum N := rfl
  rw [e1, e2] at h
  exact h

/-- Dirichlet hyperbola method with the Euler-Mascheroni main term. -/
theorem abs_divisorError_add_sawSum_le (N : ℕ) (hN : 1 ≤ N) :
    |divisorError Real.eulerMascheroniConstant N + 2 * divisorSawSum N| ≤ 20 := by
  have hu : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hN
  have h := Hardy1916Divisor.abs_divisorErrorReal_add_saw (Real.sqrt (N : ℝ)) hu
  have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  rw [hsq, Real.nat_floor_real_sqrt_eq_nat_sqrt] at h
  have e1 : Hardy1916Divisor.divisorErrorReal (N : ℝ) =
      divisorError Real.eulerMascheroniConstant N := by
    unfold Hardy1916Divisor.divisorErrorReal Hardy1916Divisor.divisorMain divisorError divisorSum
    rw [Nat.floor_natCast]
  have e2 : ∑ n ∈ Finset.Icc 1 (Nat.sqrt N), Hardy1916Divisor.saw ((N : ℝ) / (n : ℝ)) =
      divisorSawSum N := rfl
  rw [e1, e2] at h
  exact h

end CircleAndDivisorIdentities

section DyadicAndSawtoothReduction

theorem abs_sum_Icc_le_of_blocks (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ M : ℕ, (∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ 2 * a → b ≤ M →
        |∑ m ∈ Finset.Icc a b, f m| ≤ B) →
      |∑ m ∈ Finset.Icc 1 M, f m| ≤ B * ((Nat.log 2 M : ℝ) + 1) := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro h
    rcases Nat.lt_or_ge M 2 with hM | hM
    · have hlog : Nat.log 2 M = 0 := Nat.log_of_lt hM
      rw [hlog]
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0
        simpa using hB
      · have h1 : M = 1 := by omega
        subst h1
        simpa using h 1 1 le_rfl le_rfl (by norm_num) le_rfl
    · obtain ⟨a, ha⟩ : ∃ a : ℕ, a = (M + 1) / 2 := ⟨_, rfl⟩
      have ha1 : 1 ≤ a := by omega
      have haM : a ≤ M := by omega
      have hM2a : M ≤ 2 * a := by omega
      have hlt : a - 1 < M := by omega
      have hU : Finset.Icc 1 M = Finset.Icc 1 (a - 1) ∪ Finset.Icc a M := by
        ext m
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
      have hD : Disjoint (Finset.Icc 1 (a - 1)) (Finset.Icc a M) := by
        rw [Finset.disjoint_left]
        intro m h1 h2
        simp only [Finset.mem_Icc] at h1 h2
        omega
      have h1 := ih (a - 1) hlt (fun a' b' h1 h2 h3 h4 => h a' b' h1 h2 h3 (by omega))
      have h2 := h a M ha1 haM hM2a le_rfl
      have hlog : (Nat.log 2 (a - 1) : ℝ) + 1 ≤ (Nat.log 2 M : ℝ) := by
        have h3 : Nat.log 2 (a - 1) ≤ Nat.log 2 (M / 2) := Nat.log_mono_right (by omega)
        rw [Nat.log_div_base] at h3
        have h4 : 0 < Nat.log 2 M := Nat.log_pos (by norm_num) hM
        have h5 : Nat.log 2 (a - 1) + 1 ≤ Nat.log 2 M := by omega
        exact_mod_cast h5
      rw [hU, Finset.sum_union hD]
      have h6 := mul_le_mul_of_nonneg_left hlog hB
      calc |∑ m ∈ Finset.Icc 1 (a - 1), f m + ∑ m ∈ Finset.Icc a M, f m|
          ≤ |∑ m ∈ Finset.Icc 1 (a - 1), f m| + |∑ m ∈ Finset.Icc a M, f m| := abs_add_le _ _
        _ ≤ B * ((Nat.log 2 (a - 1) : ℝ) + 1) + B := add_le_add h1 h2
        _ ≤ B * ((Nat.log 2 M : ℝ) + 1) := by linarith

/-- Dyadic summation for non-negative functions on `[L, U]` starting at any `1 ≤ L`. -/
theorem sum_nonneg_Icc_le_of_dyadic (g : ℕ → ℝ) (_hg : ∀ n, 0 ≤ g n) (L : ℕ) (hL : 1 ≤ L)
    (B : ℝ) (hB : 0 ≤ B) :
    ∀ U : ℕ, (∀ H H' : ℕ, L ≤ H → H ≤ H' → H' ≤ 2 * H → H' ≤ U →
        ∑ n ∈ Finset.Icc H H', g n ≤ B) →
      ∑ n ∈ Finset.Icc L U, g n ≤ B * ((Nat.log 2 U : ℝ) + 1) := by
  intro U
  induction U using Nat.strong_induction_on with
  | _ U ih =>
    intro h
    by_cases hLU : U < L
    · have hEmp : Finset.Icc L U = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hEmp, Finset.sum_empty]
      exact mul_nonneg hB (by positivity)
    · have hLU' : L ≤ U := not_lt.mp hLU
      rcases Nat.lt_or_ge U 2 with hU2 | hU2
      · have hL1 : L = 1 := by omega
        have hU1 : U = 1 := by omega
        subst hL1; subst hU1
        have hlog : Nat.log 2 1 = 0 := by norm_num
        rw [hlog]
        simpa using h 1 1 le_rfl le_rfl (by norm_num) le_rfl
      · let H : ℕ := max L ((U + 1) / 2)
        have hLH : L ≤ H := le_max_left _ _
        have hHU : H ≤ U := max_le hLU' (by omega)
        have hU2H : U ≤ 2 * H := by
          have h1 : (U + 1) / 2 ≤ H := le_max_right _ _
          omega
        by_cases hHL : H = L
        · have h1 := h L U le_rfl hLU' (by omega) le_rfl
          have h2 : (1 : ℝ) ≤ (Nat.log 2 U : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ Nat.log 2 U by positivity]
          exact h1.trans (le_mul_of_one_le_right hB h2)
        · have hHL' : L < H := lt_of_le_of_ne hLH (Ne.symm hHL)
          have hH_eq : H = (U + 1) / 2 := by
            dsimp [H] at hHL' ⊢
            omega
          have hlt : H - 1 < U := by omega
          have hUnion : Finset.Icc L U = Finset.Icc L (H - 1) ∪ Finset.Icc H U := by
            ext n
            simp only [Finset.mem_union, Finset.mem_Icc]
            omega
          have hDisj : Disjoint (Finset.Icc L (H - 1)) (Finset.Icc H U) := by
            rw [Finset.disjoint_left]
            intro n h1 h2
            simp only [Finset.mem_Icc] at h1 h2
            omega
          have h1 := ih (H - 1) hlt (fun H0 H1 a1 a2 a3 a4 => h H0 H1 a1 a2 a3 (by omega))
          have h2 := h H U hLH hHU hU2H le_rfl
          have hlog : (Nat.log 2 (H - 1) : ℝ) + 1 ≤ (Nat.log 2 U : ℝ) := by
            have h3 : Nat.log 2 (H - 1) ≤ Nat.log 2 (U / 2) := Nat.log_mono_right (by omega)
            rw [Nat.log_div_base] at h3
            have h4 : 0 < Nat.log 2 U := Nat.log_pos (by norm_num) hU2
            have h5 : Nat.log 2 (H - 1) + 1 ≤ Nat.log 2 U := by omega
            exact_mod_cast h5
          rw [hUnion, Finset.sum_union hDisj]
          have h6 := mul_le_mul_of_nonneg_left hlog hB
          linarith

lemma natLog_add_one_le (N M : ℕ) (hN : 2 ≤ N) (hM : M ≤ N) :
    (Nat.log 2 M : ℝ) + 1 ≤ 2 / Real.log 2 * Real.log (N : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (Nat.log 2 M : ℝ) ≤ (Nat.log 2 N : ℝ) := by
    exact_mod_cast Nat.log_mono_right hM
  have h2 : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    have h3 := Real.natLog_le_logb N 2
    simpa [Real.logb] using h3
  have h4 : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2, one_mul]
    exact Real.log_le_log (by norm_num) hx
  have h5 : 2 / Real.log 2 * Real.log (N : ℝ) =
      Real.log (N : ℝ) / Real.log 2 + Real.log (N : ℝ) / Real.log 2 := by
    field_simp
    ring
  linarith

lemma huxleyBound_add_one (Λ : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    huxleyBound (Λ + 1) N = huxleyBound Λ N * Real.log (N : ℝ) := by
  have hx : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  unfold huxleyBound
  rw [Real.rpow_add_one hlog.ne']
  ring

lemma circleCut_le (N : ℕ) (hN : 2 ≤ N) : circleCut N ≤ N := by
  have hx : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine Nat.floor_le_of_le ?_
  rw [Real.sqrt_le_iff]
  exact ⟨by linarith, by nlinarith⟩

theorem huxleyCircleCurve_of_dyadic {Λ : ℝ} (h : HuxleyCircleDyadic Λ) :
    HuxleyCircleCurve (Λ + 1) := by
  obtain ⟨C, hC, h⟩ := h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * (2 / Real.log 2), by positivity, fun N hN => ?_⟩
  have hB : 0 ≤ C * huxleyBound Λ N := mul_nonneg hC.le (huxleyBound_nonneg Λ N)
  have h1 := abs_sum_Icc_le_of_blocks (fun m => saw (circlePhase N m)) (C * huxleyBound Λ N) hB
    (circleCut N) (fun a b h1 h2 h3 h4 => h N hN a b h1 h2 h3 h4)
  have h2 := natLog_add_one_le N (circleCut N) hN (circleCut_le N hN)
  unfold circleSawSum
  calc |∑ m ∈ Finset.Icc 1 (circleCut N), saw (circlePhase N m)|
      ≤ C * huxleyBound Λ N * ((Nat.log 2 (circleCut N) : ℝ) + 1) := h1
    _ ≤ C * huxleyBound Λ N * (2 / Real.log 2 * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 hB
    _ = C * (2 / Real.log 2) * huxleyBound (Λ + 1) N := by
        rw [huxleyBound_add_one Λ N hN]
        ring

theorem huxleyHyperbolaCurve_of_dyadic {Λ : ℝ} (h : HuxleyHyperbolaDyadic Λ) :
    HuxleyHyperbolaCurve (Λ + 1) := by
  obtain ⟨C, hC, h⟩ := h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * (2 / Real.log 2), by positivity, fun N hN => ?_⟩
  have hB : 0 ≤ C * huxleyBound Λ N := mul_nonneg hC.le (huxleyBound_nonneg Λ N)
  have h1 := abs_sum_Icc_le_of_blocks (fun m => saw (hyperbolaPhase N m))
    (C * huxleyBound Λ N) hB
    (Nat.sqrt N) (fun a b h1 h2 h3 h4 => h N hN a b h1 h2 h3 h4)
  have h2 := natLog_add_one_le N (Nat.sqrt N) hN (Nat.sqrt_le_self N)
  unfold divisorSawSum
  calc |∑ m ∈ Finset.Icc 1 (Nat.sqrt N), saw (hyperbolaPhase N m)|
      ≤ C * huxleyBound Λ N * ((Nat.log 2 (Nat.sqrt N) : ℝ) + 1) := h1
    _ ≤ C * huxleyBound Λ N * (2 / Real.log 2 * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 hB
    _ = C * (2 / Real.log 2) * huxleyBound (Λ + 1) N := by
        rw [huxleyBound_add_one Λ N hN]
        ring

theorem frozen_iff : Frozen ↔
    ∃ γ : ℝ,
      Tendsto
        (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) -
          Real.log (M : ℝ))
        atTop (nhds γ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        |circleError N| ≤ C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) ∧
        |divisorError γ N| ≤ C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) :=
  Iff.rfl

theorem frozen_of_sawtoothEps (h : SawtoothEps) : Frozen := by
  rw [frozen_iff]
  refine ⟨Real.eulerMascheroniConstant, harmonic_sub_log_tendsto, fun ε hε => ?_⟩
  obtain ⟨C, hC, hN⟩ := h ε hε
  refine ⟨(8 / 1 + 8 * C) + (20 / 1 + 2 * C), by positivity, fun N hN2 => ?_⟩
  obtain ⟨hc, hd⟩ := hN N hN2
  have hX := one_le_rpow_eps ε hε N hN2
  have hX0 : 0 ≤ (N : ℝ) ^ (((131 : ℝ) / 416) + ε) := by linarith
  have h1 := abs_le_of_add_mul (by norm_num : (0 : ℝ) ≤ 8)
    (abs_circleError_add_sawSum_le N (by omega)) hc hX one_pos (by norm_num)
  have h2 := abs_le_of_add_mul (by norm_num : (0 : ℝ) ≤ 2)
    (abs_divisorError_add_sawSum_le N (by omega)) hd hX one_pos (by norm_num)
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (by linarith) hX0),
    h2.trans (mul_le_mul_of_nonneg_right (by linarith) hX0)⟩

theorem sawtoothEps_of_frozen (h : Frozen) : SawtoothEps := by
  rw [frozen_iff] at h
  obtain ⟨γ, hγ, h⟩ := h
  have hγe := eq_eulerMascheroni_of_tendsto hγ
  subst hγe
  intro ε hε
  obtain ⟨C, hC, hN⟩ := h ε hε
  refine ⟨(8 / 1 + C) / 8 + (20 / 1 + C) / 2, by positivity, fun N hN2 => ?_⟩
  obtain ⟨hc, hd⟩ := hN N hN2
  have hX := one_le_rpow_eps ε hε N hN2
  have hX0 : 0 ≤ (N : ℝ) ^ (((131 : ℝ) / 416) + ε) := by linarith
  have h1 := abs_le_div_of_add_mul (by norm_num : (0 : ℝ) < 8)
    (abs_circleError_add_sawSum_le N (by omega)) hc hX one_pos (by norm_num)
  have h2 := abs_le_div_of_add_mul (by norm_num : (0 : ℝ) < 2)
    (abs_divisorError_add_sawSum_le N (by omega)) hd hX one_pos (by norm_num)
  have p1 : 0 ≤ (8 / 1 + C) / 8 := by positivity
  have p2 : 0 ≤ (20 / 1 + C) / 2 := by positivity
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (by linarith) hX0),
    h2.trans (mul_le_mul_of_nonneg_right (by linarith) hX0)⟩

theorem frozen_iff_sawtoothEps : Frozen ↔ SawtoothEps :=
  ⟨sawtoothEps_of_frozen, frozen_of_sawtoothEps⟩

theorem sawtoothEps_of_huxleyLatticeCurve {Λ₁ Λ₂ : ℝ} (h : HuxleyLatticeCurve Λ₁ Λ₂) :
    SawtoothEps := by
  obtain ⟨⟨C₁, hC₁, h₁⟩, ⟨C₂, hC₂, h₂⟩⟩ := h
  intro ε hε
  obtain ⟨K₁, hK₁, k₁⟩ := huxleyBound_le_eps Λ₁ ε hε
  obtain ⟨K₂, hK₂, k₂⟩ := huxleyBound_le_eps Λ₂ ε hε
  refine ⟨C₁ * K₁ + C₂ * K₂, by positivity, fun N hN => ?_⟩
  have hX := one_le_rpow_eps ε hε N hN
  have hX0 : 0 ≤ (N : ℝ) ^ (((131 : ℝ) / 416) + ε) := by linarith
  have p1 : 0 ≤ C₁ * K₁ := by positivity
  have p2 : 0 ≤ C₂ * K₂ := by positivity
  constructor
  · calc |circleSawSum N| ≤ C₁ * huxleyBound Λ₁ N := h₁ N hN
      _ ≤ C₁ * (K₁ * (N : ℝ) ^ (((131 : ℝ) / 416) + ε)) :=
          mul_le_mul_of_nonneg_left (k₁ N hN) hC₁.le
      _ = C₁ * K₁ * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) := by ring
      _ ≤ (C₁ * K₁ + C₂ * K₂) * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) :=
          mul_le_mul_of_nonneg_right (by linarith) hX0
  · calc |divisorSawSum N| ≤ C₂ * huxleyBound Λ₂ N := h₂ N hN
      _ ≤ C₂ * (K₂ * (N : ℝ) ^ (((131 : ℝ) / 416) + ε)) :=
          mul_le_mul_of_nonneg_left (k₂ N hN) hC₂.le
      _ = C₂ * K₂ * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) := by ring
      _ ≤ (C₁ * K₁ + C₂ * K₂) * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) :=
          mul_le_mul_of_nonneg_right (by linarith) hX0

theorem frozen_of_huxleyLatticeCurve {Λ₁ Λ₂ : ℝ} (h : HuxleyLatticeCurve Λ₁ Λ₂) : Frozen :=
  frozen_of_sawtoothEps (sawtoothEps_of_huxleyLatticeCurve h)

theorem frozen_of_dyadic {Λ₁ Λ₂ : ℝ} (h₁ : HuxleyCircleDyadic Λ₁)
    (h₂ : HuxleyHyperbolaDyadic Λ₂) : Frozen :=
  frozen_of_huxleyLatticeCurve
    ⟨huxleyCircleCurve_of_dyadic h₁, huxleyHyperbolaCurve_of_dyadic h₂⟩

lemma abs_sum_saw_Icc_le_of_small (φ : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ 2 * a) :
    |∑ m ∈ Finset.Icc a b, saw (φ m)| ≤ (a : ℝ) := by
  have hcard : (Finset.Icc a b).card ≤ 2 * a := by
    simp only [Nat.card_Icc]
    omega
  calc |∑ m ∈ Finset.Icc a b, saw (φ m)|
      ≤ ∑ m ∈ Finset.Icc a b, |saw (φ m)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.Icc a b, (1 / 2 : ℝ) := Finset.sum_le_sum (fun m _ => abs_saw_le (φ m))
    _ = ((Finset.Icc a b).card : ℝ) * (1 / 2 : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ ((2 * a : ℕ) : ℝ) * (1 / 2 : ℝ) := by gcongr
    _ = (a : ℝ) := by push_cast; ring

lemma fourier_weight_le (K n : ℕ) (hK : 1 ≤ K) (hn : 1 ≤ n) :
    (K : ℝ) * ‖e ((n : ℝ) * (K : ℝ)⁻¹) - 1‖ / (n : ℝ) ^ 2 ≤
      2 * Real.pi * min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have he : ‖e ((n : ℝ) * (K : ℝ)⁻¹) - 1‖ ≤ min 2 (2 * Real.pi * ((n : ℝ) * (K : ℝ)⁻¹)) := by
    rw [norm_sub_rev, norm_one_sub_e]
    have hd : distToInt ((n : ℝ) * (K : ℝ)⁻¹) ≤ (n : ℝ) * (K : ℝ)⁻¹ := by
      simpa [abs_of_nonneg (mul_nonneg hnpos.le (inv_nonneg.mpr hKpos.le))]
        using distToInt_le_abs_sub_int ((n : ℝ) * (K : ℝ)⁻¹) 0
    refine le_min (by linarith only [Real.sin_le_one (Real.pi * distToInt ((n : ℝ) * (K : ℝ)⁻¹))]) ?_
    calc 2 * Real.sin (Real.pi * distToInt ((n : ℝ) * (K : ℝ)⁻¹))
        ≤ 2 * (Real.pi * distToInt ((n : ℝ) * (K : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left
            (Real.sin_le (mul_nonneg Real.pi_pos.le (distToInt_nonneg _))) (by norm_num)
      _ ≤ 2 * (Real.pi * ((n : ℝ) * (K : ℝ)⁻¹)) := by gcongr
      _ = 2 * Real.pi * ((n : ℝ) * (K : ℝ)⁻¹) := by ring
  rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  refine le_min ?_ ?_
  · calc (K : ℝ) * ‖e ((n : ℝ) * (K : ℝ)⁻¹) - 1‖ / (n : ℝ) ^ 2
        ≤ (K : ℝ) * (2 * Real.pi * ((n : ℝ) * (K : ℝ)⁻¹)) / (n : ℝ) ^ 2 := by
          gcongr
          exact he.trans (min_le_right _ _)
      _ = 2 * Real.pi * (1 / (n : ℝ)) := by
          field_simp [hKpos.ne', hnpos.ne']
  · have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    calc (K : ℝ) * ‖e ((n : ℝ) * (K : ℝ)⁻¹) - 1‖ / (n : ℝ) ^ 2
        ≤ (K : ℝ) * 2 / (n : ℝ) ^ 2 := by
          gcongr
          exact he.trans (min_le_left _ _)
      _ = 2 * ((K : ℝ) / (n : ℝ) ^ 2) := by ring
      _ ≤ 2 * Real.pi * ((K : ℝ) / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- General Bernoulli-Fourier sawtooth reduction on a block `[a, b]` with parameter `K ≥ 2`. -/
theorem abs_sum_saw_Icc_le_of_K (φ : ℕ → ℝ) (a b K : ℕ) (hK : 2 ≤ K) :
    |∑ m ∈ Finset.Icc a b, saw (φ m)| ≤
      ((Finset.Icc a b).card : ℝ) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2) +
        (1 / Real.pi) * ∑ n ∈ Finset.Icc 1 (K ^ 2),
          min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) *
            ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * φ m)‖ := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
  have hH : 1 ≤ K ^ 2 := by nlinarith
  have hf := abs_sum_sawtooth_le_exponential_sums (Finset.Icc a b) φ
    (H := K ^ 2) hH (inv_pos.mpr hKpos) (inv_lt_one_of_one_lt₀ hK1)
  have hsaw : ∑ m ∈ Finset.Icc a b, sawtooth (φ m) = ∑ m ∈ Finset.Icc a b, saw (φ m) := rfl
  rw [hsaw] at hf
  have hmul := mul_le_mul_of_nonneg_left hf hKpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul, mul_add] at hmul
  have hr : (K : ℝ) * ((Finset.Icc a b).card *
      ((((K ^ 2 : ℕ) : ℝ))⁻¹ / Real.pi ^ 2 + (K : ℝ)⁻¹ ^ 2 / 2)) =
      ((Finset.Icc a b).card : ℝ) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2) := by
    push_cast
    field_simp [hKpos.ne']
  have hrew : (K : ℝ) * ((∑ n ∈ Finset.Icc 1 (K ^ 2),
      ‖e ((n : ℝ) * (K : ℝ)⁻¹) - 1‖ *
        ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * φ m)‖ / (n : ℝ) ^ 2) / (2 * Real.pi ^ 2)) =
      (∑ n ∈ Finset.Icc 1 (K ^ 2),
        ((K : ℝ) * ‖e ((n : ℝ) * (K : ℝ)⁻¹) - 1‖ / (n : ℝ) ^ 2) *
          ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * φ m)‖) / (2 * Real.pi ^ 2) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have hterm : ∑ n ∈ Finset.Icc 1 (K ^ 2),
      ((K : ℝ) * ‖e ((n : ℝ) * (K : ℝ)⁻¹) - 1‖ / (n : ℝ) ^ 2) *
        ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * φ m)‖ ≤
      2 * Real.pi * ∑ n ∈ Finset.Icc 1 (K ^ 2),
        min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) *
          ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * φ m)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    calc ((K : ℝ) * ‖e ((n : ℝ) * (K : ℝ)⁻¹) - 1‖ / (n : ℝ) ^ 2) *
          ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * φ m)‖
        ≤ (2 * Real.pi * min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2)) *
            ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * φ m)‖ :=
          mul_le_mul_of_nonneg_right (fourier_weight_le K n (by omega) hn1) (norm_nonneg _)
      _ = 2 * Real.pi * (min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) *
            ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * φ m)‖) := by ring
  have hdiv : (2 * Real.pi * ∑ n ∈ Finset.Icc 1 (K ^ 2),
      min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) *
        ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * φ m)‖) / (2 * Real.pi ^ 2) =
      (1 / Real.pi) * ∑ n ∈ Finset.Icc 1 (K ^ 2),
        min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) *
          ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * φ m)‖ := by
    field_simp [Real.pi_pos.ne']
  calc |∑ m ∈ Finset.Icc a b, saw (φ m)|
      ≤ (K : ℝ) * ((Finset.Icc a b).card *
          ((((K ^ 2 : ℕ) : ℝ))⁻¹ / Real.pi ^ 2 + (K : ℝ)⁻¹ ^ 2 / 2)) +
        (K : ℝ) * ((∑ n ∈ Finset.Icc 1 (K ^ 2),
          ‖e ((n : ℝ) * (K : ℝ)⁻¹) - 1‖ *
            ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * φ m)‖ / (n : ℝ) ^ 2) / (2 * Real.pi ^ 2)) := hmul
    _ = ((Finset.Icc a b).card : ℝ) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2) +
        (∑ n ∈ Finset.Icc 1 (K ^ 2),
          ((K : ℝ) * ‖e ((n : ℝ) * (K : ℝ)⁻¹) - 1‖ / (n : ℝ) ^ 2) *
            ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * φ m)‖) / (2 * Real.pi ^ 2) := by
        rw [hr, hrew]
    _ ≤ ((Finset.Icc a b).card : ℝ) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2) +
        (2 * Real.pi * ∑ n ∈ Finset.Icc 1 (K ^ 2),
          min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) *
            ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * φ m)‖) / (2 * Real.pi ^ 2) := by
        gcongr
    _ = ((Finset.Icc a b).card : ℝ) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2) +
        (1 / Real.pi) * ∑ n ∈ Finset.Icc 1 (K ^ 2),
          min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) *
            ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * φ m)‖ := by
        rw [hdiv]

end DyadicAndSawtoothReduction

section FrequencySums

lemma sum_Icc_inv_sqrt_le (K : ℕ) :
    ∑ n ∈ Finset.Icc 1 K, 1 / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    let a := Real.sqrt ((m + 1 : ℕ) : ℝ)
    let b := Real.sqrt (m : ℝ)
    have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have hab : b ≤ a := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have ha2 : a ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
    have hdiff : (a - b) * (a + b) = 1 := by
      push_cast at ha2
      nlinarith only [ha2, hb2]
    have hstep : 1 / a ≤ 2 * (a - b) := by
      rw [div_le_iff₀ ha]
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hab)]
    change _ + 1 / a ≤ 2 * a
    change _ ≤ 2 * b at ih
    linarith only [ih, hstep]

lemma sum_Ioc_inv_mul_sqrt_le {K H : ℕ} (hK : 1 ≤ K) (hKH : K ≤ H) :
    ∑ n ∈ Finset.Ioc K H, 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ 2 / Real.sqrt (K : ℝ) - 2 / Real.sqrt (H : ℝ) := by
  induction H, hKH using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm]
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (hK.trans hm)
    let a := Real.sqrt ((m + 1 : ℕ) : ℝ)
    let b := Real.sqrt (m : ℝ)
    have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
    have hb : 0 < b := Real.sqrt_pos.2 hm'
    have hab : b ≤ a := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have ha2 : a ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = (m : ℝ) := Real.sq_sqrt hm'.le
    have hstep : 1 / (((m + 1 : ℕ) : ℝ) * a) ≤ 2 / b - 2 / a := by
      rw [← ha2]
      have hdiff : (a - b) * (a + b) = 1 := by
        push_cast at ha2
        nlinarith only [ha2, hb2]
      field_simp [ha.ne', hb.ne']
      nlinarith only [show 0 ≤ (a - b) * ((a - b) * (2 * a + b)) by positivity,
        congrArg (fun r : ℝ => r * b) hdiff, sub_nonneg.mpr hab]
    change _ + 1 / (((m + 1 : ℕ) : ℝ) * a) ≤ 2 / Real.sqrt (K : ℝ) - 2 / a
    change _ ≤ 2 / Real.sqrt (K : ℝ) - 2 / b at ih
    linarith only [ih, hstep]

theorem sum_weight_mul_sqrt_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Finset.Icc 1 (K ^ 2),
      min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * Real.sqrt (n : ℝ) ≤ 4 * Real.sqrt (K : ℝ) := by
  have hKK2 : K ≤ K ^ 2 := by nlinarith
  have hsplit : ∑ n ∈ Finset.Icc 1 (K ^ 2),
      min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * Real.sqrt (n : ℝ) =
      (∑ n ∈ Finset.Icc 1 K, min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * Real.sqrt (n : ℝ)) +
        ∑ n ∈ Finset.Ioc K (K ^ 2), min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * Real.sqrt (n : ℝ) := by
    simpa only [← Finset.Icc_add_one_left_eq_Ioc, zero_add] using
      (Finset.sum_Ioc_consecutive _ (Nat.zero_le K) hKK2).symm
  have h1 : ∑ n ∈ Finset.Icc 1 K,
      min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 K, min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * Real.sqrt (n : ℝ)
        ≤ ∑ n ∈ Finset.Icc 1 K, (1 / (n : ℝ)) * Real.sqrt (n : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
      _ = ∑ n ∈ Finset.Icc 1 K, 1 / Real.sqrt (n : ℝ) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hsq := Real.sq_sqrt hn0.le
          field_simp [hn0.ne', (Real.sqrt_pos.mpr hn0).ne']
          nlinarith [hsq]
      _ ≤ 2 * Real.sqrt (K : ℝ) := sum_Icc_inv_sqrt_le K
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : ∑ n ∈ Finset.Ioc K (K ^ 2),
      min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
    calc ∑ n ∈ Finset.Ioc K (K ^ 2), min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * Real.sqrt (n : ℝ)
        ≤ ∑ n ∈ Finset.Ioc K (K ^ 2), ((K : ℝ) / (n : ℝ) ^ 2) * Real.sqrt (n : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
      _ = (K : ℝ) * ∑ n ∈ Finset.Ioc K (K ^ 2), 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := hK.trans (Finset.mem_Ioc.mp hn).1.le
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
          have hsq := Real.sq_sqrt hn0.le
          field_simp [hn0.ne', (Real.sqrt_pos.mpr hn0).ne']
          nlinarith [hsq]
      _ ≤ (K : ℝ) * (2 / Real.sqrt (K : ℝ)) := by
          gcongr
          exact (sum_Ioc_inv_mul_sqrt_le hK hKK2).trans (sub_le_self _ (by positivity))
      _ = 2 * Real.sqrt (K : ℝ) := by
          field_simp [(Real.sqrt_pos.mpr hKpos).ne']
          nlinarith [Real.sq_sqrt hKpos.le]
  linarith

theorem sum_weight_div_sqrt_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Finset.Icc 1 (K ^ 2),
      min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (1 / Real.sqrt (n : ℝ)) ≤ 3 := by
  have h1K2 : 1 ≤ K ^ 2 := by nlinarith
  have hsplit : ∑ n ∈ Finset.Icc 1 (K ^ 2),
      min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (1 / Real.sqrt (n : ℝ)) =
      min (1 / ((1 : ℕ) : ℝ)) ((K : ℝ) / ((1 : ℕ) : ℝ) ^ 2) * (1 / Real.sqrt ((1 : ℕ) : ℝ)) +
        ∑ n ∈ Finset.Ioc 1 (K ^ 2),
          min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (1 / Real.sqrt (n : ℝ)) := by
    simpa only [← Finset.Icc_add_one_left_eq_Ioc] using
      (Finset.add_sum_Ioc_eq_sum_Icc (f := fun n : ℕ =>
        min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (1 / Real.sqrt (n : ℝ))) h1K2).symm
  have hhead : min (1 / ((1 : ℕ) : ℝ)) ((K : ℝ) / ((1 : ℕ) : ℝ) ^ 2) * (1 / Real.sqrt ((1 : ℕ) : ℝ)) ≤ 1 := by
    have hmin : min (1 / ((1 : ℕ) : ℝ)) ((K : ℝ) / ((1 : ℕ) : ℝ) ^ 2) ≤ 1 :=
      (min_le_left _ _).trans (by norm_num)
    simp
  have htail : ∑ n ∈ Finset.Ioc 1 (K ^ 2),
      min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (1 / Real.sqrt (n : ℝ)) ≤ 2 := by
    calc ∑ n ∈ Finset.Ioc 1 (K ^ 2),
          min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (1 / Real.sqrt (n : ℝ))
        ≤ ∑ n ∈ Finset.Ioc 1 (K ^ 2), 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          calc min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (1 / Real.sqrt (n : ℝ))
              ≤ (1 / (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
            _ = 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ ≤ 2 / Real.sqrt (1 : ℝ) - 2 / Real.sqrt ((K ^ 2 : ℕ) : ℝ) :=
          sum_Ioc_inv_mul_sqrt_le le_rfl h1K2
      _ ≤ 2 := by
          have h0 : 0 ≤ 2 / Real.sqrt ((K ^ 2 : ℕ) : ℝ) := by positivity
          norm_num at *
          linarith
  linarith

private lemma inv_rpow_five_sixth_le_telescope (n : ℕ) (hn : 1 ≤ n) :
    (1 / (n : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 6) ≤
      6 * ((n : ℝ) ^ ((1 : ℝ) / 6) - ((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) := by
  let u : ℝ := ((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)
  let v : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hn_pos _
  have hu_nonneg : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have huv : u ≤ v := Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast Nat.sub_le n 1) (by norm_num)
  have hu6 : u ^ 6 = ((n - 1 : ℕ) : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_natCast (((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) 6,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hv6 : v ^ 6 = (n : ℝ) := by
    dsimp [v]
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 6)) 6, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hdiff6 : v ^ 6 - u ^ 6 = 1 := by
    rw [hv6, hu6]
    have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn]
      simp
    linarith
  have hpoly : v ^ 6 - u ^ 6 = (v - u) * (v ^ 5 + v ^ 4 * u + v ^ 3 * u ^ 2 +
      v ^ 2 * u ^ 3 + v * u ^ 4 + u ^ 5) := by ring
  have hsum_le : v ^ 5 + v ^ 4 * u + v ^ 3 * u ^ 2 + v ^ 2 * u ^ 3 + v * u ^ 4 + u ^ 5 ≤ 6 * v ^ 5 := by
    have h1 : u ^ 5 ≤ v ^ 5 := pow_le_pow_left₀ hu_nonneg huv 5
    have h2 : v * u ^ 4 ≤ v ^ 5 := by nlinarith [pow_le_pow_left₀ hu_nonneg huv 4]
    have h3 : v ^ 2 * u ^ 3 ≤ v ^ 5 := by nlinarith [pow_le_pow_left₀ hu_nonneg huv 3]
    have h4 : v ^ 3 * u ^ 2 ≤ v ^ 5 := by nlinarith [pow_le_pow_left₀ hu_nonneg huv 2]
    have h5 : v ^ 4 * u ≤ v ^ 5 := by nlinarith
    linarith
  have hkey : 1 ≤ 6 * v ^ 5 * (v - u) := by
    have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
    nlinarith [hdiff6, hpoly, hsum_le]
  have hLHS : (1 / (n : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 6) = 1 / v ^ 5 := by
    have hv_def : (n : ℝ) ^ ((1 : ℝ) / 6) = v := rfl
    rw [hv_def, ← hv6]
    field_simp [hv_pos.ne']
  rw [hLHS]
  change 1 / v ^ 5 ≤ 6 * (v - u)
  rw [div_le_iff₀ (pow_pos hv_pos 5)]
  linarith

private lemma inv_rpow_eleven_sixth_le_telescope (n : ℕ) (hn : 2 ≤ n) :
    (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 6) ≤
      (6 / 5 : ℝ) * ((((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹ ^ 5 - ((n : ℝ) ^ ((1 : ℝ) / 6))⁻¹ ^ 5) := by
  let u : ℝ := ((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)
  let v : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hm_pos _
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hn_pos _
  have huv : u ≤ v := Real.rpow_le_rpow hm_pos.le (by exact_mod_cast Nat.sub_le n 1) (by norm_num)
  have hu6 : u ^ 6 = ((n - 1 : ℕ) : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_natCast (((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) 6, ← Real.rpow_mul hm_pos.le]
    norm_num
  have hv6 : v ^ 6 = (n : ℝ) := by
    dsimp [v]
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 6)) 6, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hdiff6 : v ^ 6 - u ^ 6 = 1 := by
    rw [hv6, hu6, Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  have hpoly6 : v ^ 6 - u ^ 6 = (v - u) * (v ^ 5 + v ^ 4 * u + v ^ 3 * u ^ 2 +
      v ^ 2 * u ^ 3 + v * u ^ 4 + u ^ 5) := by ring
  have hpoly5 : v ^ 5 - u ^ 5 = (v - u) * (v ^ 4 + v ^ 3 * u + v ^ 2 * u ^ 2 +
      v * u ^ 3 + u ^ 4) := by ring
  have h5_ge : 5 * u ^ 5 ≤ v * (v ^ 4 + v ^ 3 * u + v ^ 2 * u ^ 2 + v * u ^ 3 + u ^ 4) := by
    have h1 : u ^ 5 ≤ v ^ 5 := pow_le_pow_left₀ hu_pos.le huv 5
    have h2 : u ^ 5 ≤ v ^ 4 * u := by nlinarith [pow_le_pow_left₀ hu_pos.le huv 4]
    have h3 : u ^ 5 ≤ v ^ 3 * u ^ 2 := by nlinarith [pow_le_pow_left₀ hu_pos.le huv 3]
    have h4 : u ^ 5 ≤ v ^ 2 * u ^ 3 := by nlinarith [pow_le_pow_left₀ hu_pos.le huv 2]
    have h5 : u ^ 5 ≤ v * u ^ 4 := by nlinarith
    linarith
  have h65 : v ^ 5 + v ^ 4 * u + v ^ 3 * u ^ 2 + v ^ 2 * u ^ 3 + v * u ^ 4 + u ^ 5 ≤
      (6 / 5 : ℝ) * (v * (v ^ 4 + v ^ 3 * u + v ^ 2 * u ^ 2 + v * u ^ 3 + u ^ 4)) := by
    linarith
  have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
  have hkey : 1 ≤ (6 / 5 : ℝ) * v * (v ^ 5 - u ^ 5) := by
    have hm := mul_le_mul_of_nonneg_left h65 hvu
    have hEq1 : (v - u) * (v ^ 5 + v ^ 4 * u + v ^ 3 * u ^ 2 + v ^ 2 * u ^ 3 + v * u ^ 4 + u ^ 5) = 1 :=
      by linarith [hdiff6, hpoly6]
    have hEq2 : (v - u) * ((6 / 5 : ℝ) * (v * (v ^ 4 + v ^ 3 * u + v ^ 2 * u ^ 2 + v * u ^ 3 + u ^ 4))) =
        (6 / 5 : ℝ) * v * (v ^ 5 - u ^ 5) := by
      rw [hpoly5]
      ring
    linarith
  have hLHS : (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 6) = 1 / v ^ 11 := by
    have hv_def : (n : ℝ) ^ ((1 : ℝ) / 6) = v := rfl
    rw [hv_def, ← hv6]
    field_simp [hv_pos.ne']
  rw [hLHS]
  change 1 / v ^ 11 ≤ (6 / 5 : ℝ) * (u⁻¹ ^ 5 - v⁻¹ ^ 5)
  have hu5 : 0 < u ^ 5 := pow_pos hu_pos 5
  have hv11 : 0 < v ^ 11 := pow_pos hv_pos 11
  have hu5_le_v5 : u ^ 5 ≤ v ^ 5 := pow_le_pow_left₀ hu_pos.le huv 5
  have hrew : (6 / 5 : ℝ) * (u⁻¹ ^ 5 - v⁻¹ ^ 5) =
      (6 / 5 : ℝ) * (v ^ 5 - u ^ 5) / (u ^ 5 * v ^ 5) := by
    field_simp [hu_pos.ne', hv_pos.ne']
  rw [hrew, div_le_div_iff₀ hv11 (mul_pos hu5 (pow_pos hv_pos 5))]
  calc 1 * (u ^ 5 * v ^ 5)
      = u ^ 5 * v ^ 5 := one_mul _
    _ ≤ ((6 / 5 : ℝ) * v * (v ^ 5 - u ^ 5)) * (u ^ 5 * v ^ 5) := by
        exact le_mul_of_one_le_left (mul_nonneg hu5.le (pow_nonneg hv_pos.le 5)) hkey
    _ = ((6 / 5 : ℝ) * (v ^ 5 - u ^ 5)) * (u ^ 5 * v ^ 6) := by ring
    _ ≤ ((6 / 5 : ℝ) * (v ^ 5 - u ^ 5)) * v ^ 11 := by
        have hpos65 : 0 ≤ (6 / 5 : ℝ) * (v ^ 5 - u ^ 5) :=
          mul_nonneg (by norm_num) (sub_nonneg.mpr hu5_le_v5)
        have huv6 : u ^ 5 * v ^ 6 ≤ v ^ 11 := by
          calc u ^ 5 * v ^ 6 ≤ v ^ 5 * v ^ 6 :=
                mul_le_mul_of_nonneg_right hu5_le_v5 (pow_nonneg hv_pos.le 6)
            _ = v ^ 11 := by ring
        exact mul_le_mul_of_nonneg_left huv6 hpos65

private lemma inv_rpow_seven_sixth_le_telescope (n : ℕ) (hn : 2 ≤ n) :
    (1 / (n : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / 6) ≤
      6 * ((((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹ - ((n : ℝ) ^ ((1 : ℝ) / 6))⁻¹) := by
  let u : ℝ := ((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)
  let v : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hm_pos _
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hn_pos _
  have huv : u ≤ v := Real.rpow_le_rpow hm_pos.le (by exact_mod_cast Nat.sub_le n 1) (by norm_num)
  have hu6 : u ^ 6 = ((n - 1 : ℕ) : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_natCast (((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) 6, ← Real.rpow_mul hm_pos.le]
    norm_num
  have hv6 : v ^ 6 = (n : ℝ) := by
    dsimp [v]
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 6)) 6, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hdiff6 : v ^ 6 - u ^ 6 = 1 := by
    rw [hv6, hu6, Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  have hpoly6 : v ^ 6 - u ^ 6 = (v - u) * (v ^ 5 + v ^ 4 * u + v ^ 3 * u ^ 2 +
      v ^ 2 * u ^ 3 + v * u ^ 4 + u ^ 5) := by ring
  have hsum_le : v ^ 5 + v ^ 4 * u + v ^ 3 * u ^ 2 + v ^ 2 * u ^ 3 + v * u ^ 4 + u ^ 5 ≤ 6 * v ^ 5 := by
    have h1 : u ^ 5 ≤ v ^ 5 := pow_le_pow_left₀ hu_pos.le huv 5
    have h2 : v * u ^ 4 ≤ v ^ 5 := by nlinarith [pow_le_pow_left₀ hu_pos.le huv 4]
    have h3 : v ^ 2 * u ^ 3 ≤ v ^ 5 := by nlinarith [pow_le_pow_left₀ hu_pos.le huv 3]
    have h4 : v ^ 3 * u ^ 2 ≤ v ^ 5 := by nlinarith [pow_le_pow_left₀ hu_pos.le huv 2]
    have h5 : v ^ 4 * u ≤ v ^ 5 := by nlinarith
    linarith
  have hkey : 1 ≤ 6 * v ^ 5 * (v - u) := by
    have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
    nlinarith [hdiff6, hpoly6, hsum_le]
  have hLHS : (1 / (n : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / 6) = 1 / v ^ 7 := by
    have hrw : (-(1 : ℝ) / 6) = -((1 : ℝ) / 6) := by ring
    have hv_def : (n : ℝ) ^ ((1 : ℝ) / 6) = v := rfl
    rw [hrw, Real.rpow_neg hn_pos.le, hv_def, ← hv6]
    field_simp [hv_pos.ne']
  rw [hLHS]
  change 1 / v ^ 7 ≤ 6 * (u⁻¹ - v⁻¹)
  have hrew : 6 * (u⁻¹ - v⁻¹) = 6 * (v - u) / (u * v) := by
    field_simp [hu_pos.ne', hv_pos.ne']
  rw [hrew, div_le_div_iff₀ (pow_pos hv_pos 7) (mul_pos hu_pos hv_pos)]
  calc 1 * (u * v) = u * v := one_mul _
    _ ≤ 6 * v ^ 5 * (v - u) * (u * v) := le_mul_of_one_le_left (mul_nonneg hu_pos.le hv_pos.le) hkey
    _ = 6 * (v - u) * (u * v ^ 6) := by ring
    _ ≤ 6 * (v - u) * v ^ 7 := by
        have hpos6 : 0 ≤ 6 * (v - u) := mul_nonneg (by norm_num) (sub_nonneg.mpr huv)
        have huv7 : u * v ^ 6 ≤ v ^ 7 := by
          calc u * v ^ 6 ≤ v * v ^ 6 := mul_le_mul_of_nonneg_right huv (pow_nonneg hv_pos.le 6)
            _ = v ^ 7 := by ring
        exact mul_le_mul_of_nonneg_left huv7 hpos6

private lemma sum_Icc_sub_pred (f : ℕ → ℝ) (hf0 : f 0 = 0) (K : ℕ) :
    ∑ n ∈ Finset.Icc 1 K, (f n - f (n - 1)) = f K := by
  induction K with
  | zero => simp [hf0]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    simp

private lemma sum_Ioc_pred_sub (f : ℕ → ℝ) {K H : ℕ} (hKH : K ≤ H) :
    ∑ n ∈ Finset.Ioc K H, (f (n - 1) - f n) = f K - f H := by
  induction H, hKH using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm, ih]
    simp

theorem sum_weight_mul_rpow_sixth_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Finset.Icc 1 (K ^ 2),
      min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 6) ≤
      8 * (K : ℝ) ^ ((1 : ℝ) / 6) := by
  have hKK2 : K ≤ K ^ 2 := by nlinarith
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hsplit : ∑ n ∈ Finset.Icc 1 (K ^ 2),
      min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 6) =
      (∑ n ∈ Finset.Icc 1 K, min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 6)) +
        ∑ n ∈ Finset.Ioc K (K ^ 2),
          min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
    simpa only [← Finset.Icc_add_one_left_eq_Ioc, zero_add] using
      (Finset.sum_Ioc_consecutive _ (Nat.zero_le K) hKK2).symm
  have h1 : ∑ n ∈ Finset.Icc 1 K,
      min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 6) ≤
      6 * (K : ℝ) ^ ((1 : ℝ) / 6) := by
    calc ∑ n ∈ Finset.Icc 1 K,
          min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 6)
        ≤ ∑ n ∈ Finset.Icc 1 K, (1 / (n : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
          refine Finset.sum_le_sum fun n _ => ?_
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ ∑ n ∈ Finset.Icc 1 K,
            6 * ((n : ℝ) ^ ((1 : ℝ) / 6) - ((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) :=
          Finset.sum_le_sum fun n hn => inv_rpow_five_sixth_le_telescope n (Finset.mem_Icc.mp hn).1
      _ = 6 * ∑ n ∈ Finset.Icc 1 K, ((n : ℝ) ^ ((1 : ℝ) / 6) - ((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) := by
          rw [Finset.mul_sum]
      _ = 6 * (K : ℝ) ^ ((1 : ℝ) / 6) := by
          rw [sum_Icc_sub_pred (fun n => (n : ℝ) ^ ((1 : ℝ) / 6)) (by norm_num) K]
  have h2 : ∑ n ∈ Finset.Ioc K (K ^ 2),
      min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 6) ≤
      (6 / 5 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 6) := by
    calc ∑ n ∈ Finset.Ioc K (K ^ 2),
          min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 6)
        ≤ ∑ n ∈ Finset.Ioc K (K ^ 2), ((K : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
          refine Finset.sum_le_sum fun n _ => ?_
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (K : ℝ) * ∑ n ∈ Finset.Ioc K (K ^ 2), (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ (K : ℝ) * ∑ n ∈ Finset.Ioc K (K ^ 2),
            (6 / 5 : ℝ) * ((((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹ ^ 5 -
              ((n : ℝ) ^ ((1 : ℝ) / 6))⁻¹ ^ 5) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) hKpos.le
          have hn1 : K < n := (Finset.mem_Ioc.mp hn).1
          exact inv_rpow_eleven_sixth_le_telescope n (by omega)
      _ = (6 / 5 : ℝ) * (K : ℝ) * ((((K : ℝ) ^ ((1 : ℝ) / 6))⁻¹ ^ 5) -
            ((((K ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹ ^ 5)) := by
          rw [← Finset.mul_sum,
            sum_Ioc_pred_sub (fun n => ((n : ℝ) ^ ((1 : ℝ) / 6))⁻¹ ^ 5) hKK2]
          ring
      _ ≤ (6 / 5 : ℝ) * (K : ℝ) * ((K : ℝ) ^ ((1 : ℝ) / 6))⁻¹ ^ 5 := by
          have hsub : 0 ≤ ((((K ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹ ^ 5) := by positivity
          have hle : (((K : ℝ) ^ ((1 : ℝ) / 6))⁻¹ ^ 5) -
              ((((K ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹ ^ 5) ≤
              ((K : ℝ) ^ ((1 : ℝ) / 6))⁻¹ ^ 5 := by linarith
          gcongr
      _ = (6 / 5 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 6) := by
          let v : ℝ := (K : ℝ) ^ ((1 : ℝ) / 6)
          have hv_pos : 0 < v := Real.rpow_pos_of_pos hKpos _
          have hv6 : v ^ 6 = (K : ℝ) := by
            dsimp [v]
            rw [← Real.rpow_natCast ((K : ℝ) ^ ((1 : ℝ) / 6)) 6, ← Real.rpow_mul hKpos.le]
            norm_num
          change (6 / 5 : ℝ) * (K : ℝ) * v⁻¹ ^ 5 = (6 / 5 : ℝ) * v
          rw [← hv6]
          field_simp [hv_pos.ne']
  have hK6 : 0 ≤ (K : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  linarith

theorem sum_weight_mul_rpow_neg_sixth_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Finset.Icc 1 (K ^ 2),
      min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 6) ≤ 7 := by
  have h1K2 : 1 ≤ K ^ 2 := by nlinarith
  have hsplit : ∑ n ∈ Finset.Icc 1 (K ^ 2),
      min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 6) =
      min (1 / ((1 : ℕ) : ℝ)) ((K : ℝ) / ((1 : ℕ) : ℝ) ^ 2) * ((1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 6) +
        ∑ n ∈ Finset.Ioc 1 (K ^ 2),
          min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 6) := by
    simpa only [← Finset.Icc_add_one_left_eq_Ioc] using
      (Finset.add_sum_Ioc_eq_sum_Icc (f := fun n : ℕ =>
        min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 6)) h1K2).symm
  have hhead : min (1 / ((1 : ℕ) : ℝ)) ((K : ℝ) / ((1 : ℕ) : ℝ) ^ 2) * ((1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 6) ≤ 1 := by
    have hmin : min (1 / ((1 : ℕ) : ℝ)) ((K : ℝ) / ((1 : ℕ) : ℝ) ^ 2) ≤ 1 :=
      (min_le_left _ _).trans (by norm_num)
    simp
  have htail : ∑ n ∈ Finset.Ioc 1 (K ^ 2),
      min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 6) ≤ 6 := by
    calc ∑ n ∈ Finset.Ioc 1 (K ^ 2),
          min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 6)
        ≤ ∑ n ∈ Finset.Ioc 1 (K ^ 2), (1 / (n : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / 6) := by
          refine Finset.sum_le_sum fun n _ => ?_
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ ∑ n ∈ Finset.Ioc 1 (K ^ 2),
            6 * ((((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹ - ((n : ℝ) ^ ((1 : ℝ) / 6))⁻¹) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 < n := (Finset.mem_Ioc.mp hn).1
          exact inv_rpow_seven_sixth_le_telescope n (by omega)
      _ = 6 * ((((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹ - (((K ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹) := by
          rw [← Finset.mul_sum,
            sum_Ioc_pred_sub (fun n => ((n : ℝ) ^ ((1 : ℝ) / 6))⁻¹) h1K2]
      _ ≤ 6 := by
          have h0 : 0 ≤ (((K ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹ := by positivity
          norm_num at *
          linarith
  linarith

theorem sum_Icc_inv_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm0 hm1)
    have hdiv : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp
      ring
    have hlog_div : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) =
        Real.log (m : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_div hm0.ne' hm1.ne'
    rw [hdiv, hlog_div] at hlog
    linarith

end FrequencySums

section WeylDifferencingAndSigns

/-- Unimodular sign equivalence: `∑ ‖S n‖ = ‖∑ η n * S n‖` for some `η` with `‖η n‖ = 1`. -/
theorem sum_norm_eq_norm_sum_mul_unit (s : Finset ℕ) (S : ℕ → ℂ) :
    ∃ η : ℕ → ℂ, (∀ n, ‖η n‖ = 1) ∧ ∑ n ∈ s, ‖S n‖ = ‖∑ n ∈ s, η n * S n‖ := by
  classical
  let η : ℕ → ℂ := fun n => if S n = 0 then 1 else star (S n) / (‖S n‖ : ℂ)
  refine ⟨η, fun n => ?_, ?_⟩
  · dsimp [η]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      change ‖starRingEnd ℂ (S n)‖ / ‖S n‖ = 1
      rw [Complex.norm_conj]
      exact div_self (norm_ne_zero_iff.mpr h0)
  · have hterm (n : ℕ) : η n * S n = (‖S n‖ : ℂ) := by
      dsimp [η]
      split_ifs with h0
      · simp [h0]
      · have hnorm : (‖S n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
        rw [div_mul_eq_mul_div, div_eq_iff hnorm]
        have hmul : star (S n) * S n = (‖S n‖ : ℂ) * (‖S n‖ : ℂ) := by
          change starRingEnd ℂ (S n) * S n = (‖S n‖ : ℂ) * (‖S n‖ : ℂ)
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
        exact hmul
    simp_rw [hterm, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun n _ => norm_nonneg (S n))]

private lemma sum_shift_int_eq (f : ℤ → ℂ) (a b R : ℕ) (r : ℕ) (hr : r < R)
    (hf : ∀ k : ℤ, k < (a : ℤ) ∨ (b : ℤ) < k → f k = 0) :
    ∑ m ∈ Finset.Icc ((a : ℤ) - (R : ℤ) + 1) (b : ℤ), f (m + (r : ℤ)) =
      ∑ n ∈ Finset.Icc (a : ℤ) (b : ℤ), f n := by
  have h1 : ∑ m ∈ Finset.Icc ((a : ℤ) - (R : ℤ) + 1) (b : ℤ), f (m + (r : ℤ)) =
      ∑ n ∈ Finset.Icc ((a : ℤ) - (R : ℤ) + 1 + (r : ℤ)) ((b : ℤ) + (r : ℤ)), f n := by
    refine Finset.sum_bij (fun m _ => m + (r : ℤ)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      omega
    · intro m₁ _ m₂ _ h
      omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      exact ⟨n - (r : ℤ), Finset.mem_Icc.mpr (by omega), by ring⟩
    · intro m _; rfl
  rw [h1]
  have hsub : Finset.Icc (a : ℤ) (b : ℤ) ⊆
      Finset.Icc ((a : ℤ) - (R : ℤ) + 1 + (r : ℤ)) ((b : ℤ) + (r : ℤ)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    omega
  symm
  refine Finset.sum_subset hsub ?_
  intro n _ hnot
  apply hf n
  rw [Finset.mem_Icc] at hnot
  omega

/-- Discrete Weyl-van der Corput shift-differencing inequality on `Finset.Icc a b`. -/
theorem weyl_differencing_Icc (z : ℕ → ℂ) (hz : ∀ m, ‖z m‖ ≤ 1)
    {a b R : ℕ} (hab : a ≤ b) (hR : 1 ≤ R) :
    ‖∑ m ∈ Finset.Icc a b, z m‖ ^ 2 ≤
      (((b - a + R : ℕ) : ℝ) / (R : ℝ)) *
        (((b - a + 1 : ℕ) : ℝ) +
          2 * ∑ d ∈ Finset.Icc 1 (R - 1),
            ‖∑ m ∈ (Finset.Icc a b).filter (fun m => m + d ≤ b), z (m + d) * star (z m)‖) := by
  classical
  let f : ℤ → ℂ := fun k => if (a : ℤ) ≤ k ∧ k ≤ (b : ℤ) then z k.toNat else 0
  have hf_out : ∀ k : ℤ, k < (a : ℤ) ∨ (b : ℤ) < k → f k = 0 := by
    intro k hk
    dsimp [f]
    rw [ite_eq_right_iff]
    intro h
    omega
  have hf_norm : ∀ k : ℤ, ‖f k‖ ≤ 1 := by
    intro k
    dsimp [f]
    split_ifs
    · exact hz _
    · simp
  let I : Finset ℤ := Finset.Icc ((a : ℤ) - (R : ℤ) + 1) (b : ℤ)
  have hI_card : (I.card : ℝ) = ((b - a + R : ℕ) : ℝ) := by
    dsimp [I]
    rw [Int.card_Icc]
    have hZ : (b : ℤ) + 1 - ((a : ℤ) - (R : ℤ) + 1) = ((b - a + R : ℕ) : ℤ) := by omega
    rw [hZ, Int.toNat_natCast]
  have hS_eq : ∑ m ∈ Finset.Icc a b, z m = ∑ n ∈ Finset.Icc (a : ℤ) (b : ℤ), f n := by
    refine Finset.sum_bij (fun m _ => (m : ℤ)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      omega
    · intro m₁ _ m₂ _ h
      omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      exact ⟨n.toNat, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      dsimp [f]
      simp [show (a : ℤ) ≤ m ∧ m ≤ (b : ℤ) by omega]
  let S : ℂ := ∑ m ∈ Finset.Icc a b, z m
  have hR_mul : (R : ℂ) * S = ∑ m ∈ I, ∑ r ∈ Finset.range R, f (m + (r : ℤ)) := by
    rw [Finset.sum_comm]
    have hterm : ∑ r ∈ Finset.range R, ∑ m ∈ I, f (m + (r : ℤ)) = ∑ _r ∈ Finset.range R, S := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [sum_shift_int_eq f a b R r (Finset.mem_range.mp hr) hf_out, ← hS_eq]
    rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hCS : (R : ℝ) ^ 2 * ‖S‖ ^ 2 ≤
      (I.card : ℝ) * ∑ m ∈ I, ‖∑ r ∈ Finset.range R, f (m + (r : ℤ))‖ ^ 2 := by
    have hnorm : (R : ℝ) * ‖S‖ = ‖(R : ℂ) * S‖ := by
      rw [norm_mul, Complex.norm_natCast]
    have htri : ‖∑ m ∈ I, ∑ r ∈ Finset.range R, f (m + (r : ℤ))‖ ≤
        ∑ m ∈ I, ‖∑ r ∈ Finset.range R, f (m + (r : ℤ))‖ := norm_sum_le _ _
    have hsq := sq_sum_le_card_mul_sum_sq (s := I)
      (f := fun m => ‖∑ r ∈ Finset.range R, f (m + (r : ℤ))‖)
    calc (R : ℝ) ^ 2 * ‖S‖ ^ 2 = ‖(R : ℂ) * S‖ ^ 2 := by rw [← hnorm]; ring
      _ = ‖∑ m ∈ I, ∑ r ∈ Finset.range R, f (m + (r : ℤ))‖ ^ 2 := by rw [hR_mul]
      _ ≤ (∑ m ∈ I, ‖∑ r ∈ Finset.range R, f (m + (r : ℤ))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (I.card : ℝ) * ∑ m ∈ I, ‖∑ r ∈ Finset.range R, f (m + (r : ℤ))‖ ^ 2 := hsq
  have hnormSq (w : ℂ) : ‖w‖ ^ 2 = (w * star w).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re]
    simp
  have hexpand (m : ℤ) :
      ‖∑ r ∈ Finset.range R, f (m + (r : ℤ))‖ ^ 2 =
        (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
          f (m + (r : ℤ)) * star (f (m + (s : ℤ)))).re := by
    rw [hnormSq, Finset.sum_mul, star_sum]
    simp_rw [Finset.mul_sum]
  have hsum_expand :
      ∑ m ∈ I, ‖∑ r ∈ Finset.range R, f (m + (r : ℤ))‖ ^ 2 =
        ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
          (∑ m ∈ I, f (m + (r : ℤ)) * star (f (m + (s : ℤ)))).re := by
    simp_rw [hexpand]
    calc ∑ m ∈ I, (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
            f (m + (r : ℤ)) * star (f (m + (s : ℤ)))).re
        = (∑ m ∈ I, ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
            f (m + (r : ℤ)) * star (f (m + (s : ℤ)))).re := (Complex.re_sum _ _).symm
      _ = (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, ∑ m ∈ I,
            f (m + (r : ℤ)) * star (f (m + (s : ℤ)))).re := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
            (∑ m ∈ I, f (m + (r : ℤ)) * star (f (m + (s : ℤ)))).re := by
          simp_rw [Complex.re_sum]
  have hdiag (r : ℕ) (hr : r < R) :
      (∑ m ∈ I, f (m + (r : ℤ)) * star (f (m + (r : ℤ)))).re ≤ ((b - a + 1 : ℕ) : ℝ) := by
    have h1 : (∑ m ∈ I, f (m + (r : ℤ)) * star (f (m + (r : ℤ)))).re =
        ∑ m ∈ I, ‖f (m + (r : ℤ))‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      exact (hnormSq _).symm
    have hshift : ∑ m ∈ I, ((‖f (m + (r : ℤ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc (a : ℤ) (b : ℤ), ((‖f n‖ ^ 2 : ℝ) : ℂ) := by
      refine sum_shift_int_eq (fun k => ((‖f k‖ ^ 2 : ℝ) : ℂ)) a b R r hr ?_
      intro k hk
      rw [hf_out k hk]
      simp
    have hshiftR : ∑ m ∈ I, ‖f (m + (r : ℤ))‖ ^ 2 =
        ∑ n ∈ Finset.Icc (a : ℤ) (b : ℤ), ‖f n‖ ^ 2 := by
      have hc := congrArg Complex.re hshift
      simp only [Complex.re_sum, Complex.ofReal_re] at hc
      exact hc
    rw [h1, hshiftR]
    calc ∑ n ∈ Finset.Icc (a : ℤ) (b : ℤ), ‖f n‖ ^ 2
        ≤ ∑ _n ∈ Finset.Icc (a : ℤ) (b : ℤ), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => by nlinarith [norm_nonneg (f n), hf_norm n]
      _ = ((Finset.Icc (a : ℤ) (b : ℤ)).card : ℝ) := by simp
      _ = ((b - a + 1 : ℕ) : ℝ) := by
          rw [Int.card_Icc]
          have hZ : (b : ℤ) + 1 - (a : ℤ) = ((b - a + 1 : ℕ) : ℤ) := by omega
          rw [hZ, Int.toNat_natCast]
  have hoff (r s : ℕ) (hs : s < R) (hds : s < r) :
      (∑ m ∈ I, f (m + (r : ℤ)) * star (f (m + (s : ℤ)))).re ≤
        ‖∑ m ∈ (Finset.Icc a b).filter (fun m => m + (r - s) ≤ b),
          z (m + (r - s)) * star (z m)‖ := by
    let d := r - s
    have hshift : ∑ m ∈ I, f (m + (r : ℤ)) * star (f (m + (s : ℤ))) =
        ∑ n ∈ Finset.Icc (a : ℤ) (b : ℤ), f (n + (d : ℤ)) * star (f n) := by
      have hrw (m : ℤ) : m + (r : ℤ) = (m + (s : ℤ)) + (d : ℤ) := by
        dsimp [d]
        omega
      simp_rw [hrw]
      refine sum_shift_int_eq (fun k => f (k + (d : ℤ)) * star (f k)) a b R s hs ?_
      intro k hk
      rw [hf_out k hk, star_zero, mul_zero]
    have hmatch : ∑ n ∈ Finset.Icc (a : ℤ) (b : ℤ), f (n + (d : ℤ)) * star (f n) =
        ∑ m ∈ (Finset.Icc a b).filter (fun m => m + d ≤ b), z (m + d) * star (z m) := by
      have hsub : Finset.Icc (a : ℤ) (b : ℤ) =
          (Finset.Icc (a : ℤ) (b : ℤ)).filter (fun n => n + (d : ℤ) ≤ (b : ℤ)) ∪
          (Finset.Icc (a : ℤ) (b : ℤ)).filter (fun n => ¬ (n + (d : ℤ) ≤ (b : ℤ))) := by
        ext n
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj : Disjoint
          ((Finset.Icc (a : ℤ) (b : ℤ)).filter (fun n => n + (d : ℤ) ≤ (b : ℤ)))
          ((Finset.Icc (a : ℤ) (b : ℤ)).filter (fun n => ¬ (n + (d : ℤ) ≤ (b : ℤ)))) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact h2.2 h1.2
      rw [hsub, Finset.sum_union hdisj]
      have hzero : ∑ n ∈ (Finset.Icc (a : ℤ) (b : ℤ)).filter (fun n => ¬ (n + (d : ℤ) ≤ (b : ℤ))),
          f (n + (d : ℤ)) * star (f n) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [Finset.mem_filter] at hn
        rw [hf_out (n + (d : ℤ)) (Or.inr (by omega)), zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun n _ => n.toNat) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        omega
      · intro n₁ hn₁ n₂ hn₂ h
        rw [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
        omega
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        exact ⟨(m : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by omega⟩, by simp⟩
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        have hn0 : (a : ℤ) ≤ n ∧ n ≤ (b : ℤ) := hn.1
        have hnd : (a : ℤ) ≤ n + (d : ℤ) ∧ n + (d : ℤ) ≤ (b : ℤ) := by omega
        dsimp [f]
        simp only [hnd, hn0, and_self, ↓reduceIte]
        have hto : (n + (d : ℤ)).toNat = n.toNat + d := by omega
        rw [hto]
    rw [hshift, hmatch]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  let D : ℕ → ℝ := fun d =>
    ‖∑ m ∈ (Finset.Icc a b).filter (fun m => m + d ≤ b), z (m + d) * star (z m)‖
  have hpair (r s : ℕ) (hr : r < R) (hs : s < R) :
      (∑ m ∈ I, f (m + (r : ℤ)) * star (f (m + (s : ℤ)))).re ≤
        if r = s then ((b - a + 1 : ℕ) : ℝ) else
          if s < r then D (r - s) else D (s - r) := by
    by_cases hrs : r = s
    · subst hrs
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
      exact hdiag r hr
    · rw [ite_eq_right_iff.mpr (fun h => False.elim (hrs h))]
      rcases lt_or_gt_of_ne hrs with hlt | hgt
      · have hnot : ¬ (s < r) := not_lt.mpr hlt.le
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot h))]
        have hconj : (∑ m ∈ I, f (m + (r : ℤ)) * star (f (m + (s : ℤ)))).re =
            (∑ m ∈ I, f (m + (s : ℤ)) * star (f (m + (r : ℤ)))).re := by
          have hs_conj : ∑ m ∈ I, f (m + (r : ℤ)) * star (f (m + (s : ℤ))) =
              star (∑ m ∈ I, f (m + (s : ℤ)) * star (f (m + (r : ℤ)))) := by
            rw [star_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [star_mul, star_star, mul_comm]
          rw [hs_conj]
          change (starRingEnd ℂ (∑ m ∈ I, f (m + (s : ℤ)) * star (f (m + (r : ℤ))))).re =
            (∑ m ∈ I, f (m + (s : ℤ)) * star (f (m + (r : ℤ)))).re
          exact Complex.conj_re _
        rw [hconj]
        exact hoff s r hr hlt
      · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hgt))]
        exact hoff r s hs hgt
  have hbound_pairs :
      ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
        (∑ m ∈ I, f (m + (r : ℤ)) * star (f (m + (s : ℤ)))).re ≤
      (R : ℝ) * (((b - a + 1 : ℕ) : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 (R - 1), D d) := by
    let F : ℕ × ℕ → ℝ := fun p =>
      if p.1 = p.2 then ((b - a + 1 : ℕ) : ℝ) else
        if p.2 < p.1 then D (p.1 - p.2) else D (p.2 - p.1)
    let P : Finset (ℕ × ℕ) := Finset.range R ×ˢ Finset.range R
    have hle : ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
        (∑ m ∈ I, f (m + (r : ℤ)) * star (f (m + (s : ℤ)))).re ≤
        ∑ p ∈ P, F p := by
      dsimp [P]
      rw [← Finset.sum_product']
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      exact hpair p.1 p.2 hp.1 hp.2
    let P0 := P.filter (fun p => p.1 = p.2)
    let P1 := P.filter (fun p => p.2 < p.1)
    let P2 := P.filter (fun p => p.1 < p.2)
    have hPart : P = P0 ∪ (P1 ∪ P2) := by
      ext p
      simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inr (Or.inr ⟨hp, h⟩)
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr (Or.inl ⟨hp, h⟩)
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hD0 : Disjoint P0 (P1 ∪ P2) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter] at h1 h2
      omega
    have hD12 : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [P1, P2, Finset.mem_filter] at h1 h2
      omega
    have hP0 : ∑ p ∈ P0, F p ≤ (R : ℝ) * ((b - a + 1 : ℕ) : ℝ) := by
      have hsub : P0 ⊆ (Finset.range R).image (fun r => (r, r)) := by
        intro p hp
        simp only [P0, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_image] at hp ⊢
        exact ⟨p.1, hp.1.1, by ext <;> [rfl; exact hp.2]⟩
      have hcard0 : P0.card ≤ R := (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by simp))
      calc ∑ p ∈ P0, F p
          = ∑ _p ∈ P0, ((b - a + 1 : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            simp only [P0, Finset.mem_filter] at hp
            simp [F, hp.2]
        _ = (P0.card : ℝ) * ((b - a + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (R : ℝ) * ((b - a + 1 : ℕ) : ℝ) := by gcongr
    have hP1 : ∑ p ∈ P1, F p ≤ (R : ℝ) * ∑ d ∈ Finset.Icc 1 (R - 1), D d := by
      have hfib : ∑ p ∈ P1, F p = ∑ d ∈ Finset.Icc 1 (R - 1),
          ∑ p ∈ P1.filter (fun p => p.1 - p.2 = d), D d := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => p.1 - p.2)
          (t := Finset.Icc 1 (R - 1)) (fun p hp => by
            simp only [P1, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
              Finset.mem_Icc] at hp ⊢
            omega)]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_filter] at hp
        have hp1 := (Finset.mem_filter.mp hp.1).2
        dsimp [F]
        simp [show p.1 ≠ p.2 by omega, hp1, hp.2]
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hsub : P1.filter (fun p => p.1 - p.2 = d) ⊆
          (Finset.range R).image (fun s => (s + d, s)) := by
        intro p hp
        simp only [P1, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_image] at hp ⊢
        exact ⟨p.2, hp.1.1.2, by ext <;> [omega; rfl]⟩
      have hc : (P1.filter (fun p => p.1 - p.2 = d)).card ≤ R :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      calc ∑ _p ∈ P1.filter (fun p => p.1 - p.2 = d), D d
          = ((P1.filter (fun p => p.1 - p.2 = d)).card : ℝ) * D d := by simp [nsmul_eq_mul]
        _ ≤ (R : ℝ) * D d := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (norm_nonneg _)
    have hP2 : ∑ p ∈ P2, F p ≤ (R : ℝ) * ∑ d ∈ Finset.Icc 1 (R - 1), D d := by
      have hfib : ∑ p ∈ P2, F p = ∑ d ∈ Finset.Icc 1 (R - 1),
          ∑ p ∈ P2.filter (fun p => p.2 - p.1 = d), D d := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => p.2 - p.1)
          (t := Finset.Icc 1 (R - 1)) (fun p hp => by
            simp only [P2, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
              Finset.mem_Icc] at hp ⊢
            omega)]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_filter] at hp
        have hp2 := (Finset.mem_filter.mp hp.1).2
        dsimp [F]
        simp [show p.1 ≠ p.2 by omega, show ¬ (p.2 < p.1) by omega, hp.2]
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hsub : P2.filter (fun p => p.2 - p.1 = d) ⊆
          (Finset.range R).image (fun r => (r, r + d)) := by
        intro p hp
        simp only [P2, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_image] at hp ⊢
        exact ⟨p.1, hp.1.1.1, by ext <;> [rfl; omega]⟩
      have hc : (P2.filter (fun p => p.2 - p.1 = d)).card ≤ R :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      calc ∑ _p ∈ P2.filter (fun p => p.2 - p.1 = d), D d
          = ((P2.filter (fun p => p.2 - p.1 = d)).card : ℝ) * D d := by simp [nsmul_eq_mul]
        _ ≤ (R : ℝ) * D d := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (norm_nonneg _)
    rw [hPart, Finset.sum_union hD0, Finset.sum_union hD12] at hle
    linarith
  dsimp only [D] at hbound_pairs
  have hfinal : (R : ℝ) ^ 2 * ‖S‖ ^ 2 ≤
      ((b - a + R : ℕ) : ℝ) * ((R : ℝ) * (((b - a + 1 : ℕ) : ℝ) +
        2 * ∑ d ∈ Finset.Icc 1 (R - 1),
          ‖∑ m ∈ (Finset.Icc a b).filter (fun m => m + d ≤ b), z (m + d) * star (z m)‖)) := by
    calc (R : ℝ) ^ 2 * ‖S‖ ^ 2
        ≤ (I.card : ℝ) * ∑ m ∈ I, ‖∑ r ∈ Finset.range R, f (m + (r : ℤ))‖ ^ 2 := hCS
      _ = ((b - a + R : ℕ) : ℝ) * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
            (∑ m ∈ I, f (m + (r : ℤ)) * star (f (m + (s : ℤ)))).re := by
          rw [hsum_expand, hI_card]
      _ ≤ ((b - a + R : ℕ) : ℝ) * ((R : ℝ) * (((b - a + 1 : ℕ) : ℝ) +
            2 * ∑ d ∈ Finset.Icc 1 (R - 1),
              ‖∑ m ∈ (Finset.Icc a b).filter (fun m => m + d ≤ b), z (m + d) * star (z m)‖)) :=
          mul_le_mul_of_nonneg_left hbound_pairs (Nat.cast_nonneg _)
  have hR2 : 0 < (R : ℝ) ^ 2 := by positivity
  rw [← le_div_iff₀' hR2] at hfinal
  refine hfinal.trans_eq ?_
  field_simp [hRpos.ne']

end WeylDifferencingAndSigns

end Huxley2003GaussCircleAndDirichletDivisor131over416
