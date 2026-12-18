import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.ZeroDensity.PublishedProgressionInputs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ProgressionLiftCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem progression_Ico_card_le (lo hi q r : ℤ) (hlo : lo ≤ hi) (hq : 0 < q) :
    (((Finset.Ico lo hi).filter fun n => n ≡ r [ZMOD q]).card : ℚ) ≤
      ((hi : ℚ) - lo) / q + 1 := by
  let A : ℚ := ((lo : ℚ) - r) / q
  let B : ℚ := ((hi : ℚ) - r) / q
  have hcard := Int.Ico_filter_modEq_card lo hi hq r
  have hcast : (((Finset.Ico lo hi).filter fun n => n ≡ r [ZMOD q]).card : ℚ) =
      max (((⌈B⌉ : ℤ) : ℚ) - ((⌈A⌉ : ℤ) : ℚ)) 0 := by
    dsimp [A, B]
    exact_mod_cast hcard
  have ha : A ≤ (⌈A⌉ : ℤ) := Int.le_ceil A
  have hb : ((⌈B⌉ : ℤ) : ℚ) < B + 1 := Int.ceil_lt_add_one B
  have hdiff : ((⌈B⌉ : ℤ) : ℚ) - ((⌈A⌉ : ℤ) : ℚ) ≤
      ((hi : ℚ) - lo) / q + 1 := by
    calc
      _ ≤ B - A + 1 := by linarith
      _ = _ := by dsimp [A, B]; ring
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hwidth : (0 : ℚ) ≤ (hi : ℚ) - lo := by exact_mod_cast sub_nonneg.mpr hlo
  rw [hcast]
  exact max_le hdiff (by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DirichletLogDerivativeBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexOrder
open Complex LSeries

theorem residue_one_eq_vonMangoldt :
    ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) = ArithmeticFunction.vonMangoldt := by
  funext n
  simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]

theorem exists_vonMangoldt_series_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 < s → s ≤ 2 →
      ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ)‖ ≤ 1 / (s - 1) + C := by
  let F := ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (0 : ZMod 1)
  have hcont : ContinuousOn (fun s : ℝ => F (s : ℂ)) (Set.Icc 1 2) := by
    apply ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux (0 : ZMod 1) |>.comp
      Complex.continuous_ofReal.continuousOn
    intro s hs
    exact hs.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨|M| + 1, by positivity, ?_⟩
  intro s hs hs2
  have hunit : IsUnit (0 : ZMod 1) := by
    rw [Subsingleton.elim (0 : ZMod 1) 1]
    exact isUnit_one
  have heq := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux hunit
    (show (s : ℂ) ∈ {z : ℂ | 1 < z.re} by exact hs)
  rw [residue_one_eq_vonMangoldt] at heq
  simp only [Nat.totient_one, Nat.cast_one, inv_one] at heq
  have he : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ) =
      F (s : ℂ) + 1 / ((s : ℂ) - 1) := by
    change F (s : ℂ) = _ at heq
    rw [heq]
    ring
  have hnorm : ‖1 / ((s : ℂ) - 1)‖ = 1 / (s - 1) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [he]
  have hb := norm_add_le (F (s : ℂ)) (1 / ((s : ℂ) - 1))
  rw [hnorm] at hb
  have hg := hM s ⟨hs.le, hs2⟩
  have hMabs := le_abs_self M
  linarith

theorem dirichlet_logDerivative_le_vonMangoldt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℝ) (hs : 1 < s) :
    ‖deriv (DirichletCharacter.LFunction χ) (s : ℂ) /
      DirichletCharacter.LFunction χ (s : ℂ)‖ ≤
      ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ)‖ := by
  let a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have hs' : 1 < (s : ℂ).re := hs
  have ha : LSeriesSummable a (s : ℂ) := ArithmeticFunction.LSeriesSummable_vonMangoldt hs'
  have ht := χ.LSeriesSummable_twist_vonMangoldt hs'
  have he := χ.LSeries_twist_vonMangoldt_eq hs'
  rw [← χ.deriv_LFunction_eq_deriv_LSeries hs', ← χ.LFunction_eq_LSeries hs'] at he
  have hn (n : ℕ) : ‖LSeries.term (fun n => χ n * a n) (s : ℂ) n‖ ≤
      ‖LSeries.term a (s : ℂ) n‖ := by
    apply LSeries.norm_term_le
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  have hr (n : ℕ) : ‖LSeries.term a (s : ℂ) n‖ = (LSeries.term a (s : ℂ) n).re := by
    have hp : (0 : ℂ) ≤ a n := by
      change (0 : ℂ) ≤ (ArithmeticFunction.vonMangoldt n : ℂ)
      exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have hh := congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (LSeries.term_nonneg hp s))
    simpa only [Complex.ofReal_re] using hh.symm
  calc
    _ = ‖LSeries (fun n => χ n * a n) (s : ℂ)‖ := by
      change LSeries (fun n => χ n * a n) (s : ℂ) = _ at he
      rw [he]
      simp only [neg_div, norm_neg]
    _ ≤ ∑' n, ‖LSeries.term (fun n => χ n * a n) (s : ℂ) n‖ := norm_tsum_le_tsum_norm ht.norm
    _ ≤ ∑' n, ‖LSeries.term a (s : ℂ) n‖ := ht.norm.tsum_le_tsum hn ha.norm
    _ = (LSeries a (s : ℂ)).re := by simp_rw [hr]; exact (Complex.re_tsum ha).symm
    _ ≤ ‖LSeries a (s : ℂ)‖ := Complex.re_le_norm _

theorem exists_dirichlet_logDerivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (s : ℝ), 1 < s → s ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) (s : ℂ) /
        DirichletCharacter.LFunction χ (s : ℂ)‖ ≤ 1 / (s - 1) + C := by
  obtain ⟨C, hC, hbound⟩ := exists_vonMangoldt_series_bound
  refine ⟨C, hC, ?_⟩
  intro q hq χ s hs hs2
  exact (dirichlet_logDerivative_le_vonMangoldt χ s hs).trans (hbound s hs hs2)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PrimePowerRemainder.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators
open Complex LSeries

noncomputable def primePowerRemainder (n : ℕ) : ℂ :=
  if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℂ)

theorem primePowerRemainder_summable_one : LSeriesSummable primePowerRemainder (1 : ℂ) := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  rw [residue_one_eq_vonMangoldt] at h
  apply summable_norm_iff.mp
  convert h using 1
  funext n
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [hn, ite_false, Complex.one_re, Real.rpow_one]
    by_cases hp : n.Prime
    · simp [primePowerRemainder, hp]
    · simp [primePowerRemainder, hp, Real.norm_eq_abs,
        abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))]

theorem primePowerRemainder_twist_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s : ℝ) (hs : 1 ≤ s) (n : ℕ) :
    ‖LSeries.term (fun n => χ n * primePowerRemainder n) (s : ℂ) n‖ ≤
      ‖LSeries.term primePowerRemainder (1 : ℂ) n‖ := by
  apply (LSeries.norm_term_le (s : ℂ) ?_).trans
    (LSeries.norm_term_le_of_re_le_re primePowerRemainder (by exact hs) n)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)


theorem exists_primePowerRemainder_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℝ), 1 ≤ s →
      LSeriesSummable (fun n => χ n * primePowerRemainder n) (s : ℂ) ∧
        ‖LSeries (fun n => χ n * primePowerRemainder n) (s : ℂ)‖ ≤ C := by
  let C := ∑' n, ‖LSeries.term primePowerRemainder (1 : ℂ) n‖
  have hsum := primePowerRemainder_summable_one.norm
  refine ⟨C, tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro q χ s hs
  have hn := primePowerRemainder_twist_norm_le χ s hs
  have hsumn : Summable (fun n => ‖LSeries.term
      (fun n => χ n * primePowerRemainder n) (s : ℂ) n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hn hsum
  have ht : LSeriesSummable (fun n => χ n * primePowerRemainder n) (s : ℂ) :=
    summable_norm_iff.mp hsumn
  refine ⟨ht, ?_⟩
  exact (norm_tsum_le_tsum_norm hsumn).trans (hsumn.tsum_le_tsum hn hsum)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PrimeLogDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators
open Complex LSeries

noncomputable def primeLogCoefficients {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n.Prime then χ n * (Real.log n : ℂ) else 0

theorem twisted_vonMangoldt_decomposition {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) =
      primeLogCoefficients χ + (fun n : ℕ => χ n * primePowerRemainder n) := by
  funext n
  by_cases hp : n.Prime
  · simp [primeLogCoefficients, primePowerRemainder, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [primeLogCoefficients, primePowerRemainder, hp]


theorem exists_primeLogDerivative_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℝ), 1 < s →
      LSeriesSummable (primeLogCoefficients χ) (s : ℂ) ∧
      ‖LSeries (primeLogCoefficients χ) (s : ℂ) +
        deriv (DirichletCharacter.LFunction χ) (s : ℂ) /
          DirichletCharacter.LFunction χ (s : ℂ)‖ ≤ C := by
  obtain ⟨C, hC, hrem⟩ := exists_primePowerRemainder_bound
  refine ⟨C, hC, ?_⟩
  intro q hq χ s hs
  obtain ⟨hremSum, hremBound⟩ := hrem q χ s hs.le
  have ht := χ.LSeriesSummable_twist_vonMangoldt (show 1 < (s : ℂ).re from hs)
  have hdiff : (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) -
      (fun n : ℕ => χ n * primePowerRemainder n) = primeLogCoefficients χ := by
    rw [twisted_vonMangoldt_decomposition]
    exact add_sub_cancel_right _ _
  have hp : LSeriesSummable (primeLogCoefficients χ) (s : ℂ) := by
    rw [← hdiff]
    exact ht.sub hremSum
  have he := χ.LSeries_twist_vonMangoldt_eq (show 1 < (s : ℂ).re from hs)
  rw [← χ.deriv_LFunction_eq_deriv_LSeries hs, ← χ.LFunction_eq_LSeries hs] at he
  change LSeries (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ) = _ at he
  rw [twisted_vonMangoldt_decomposition, LSeries_add hp hremSum] at he
  have hid : LSeries (primeLogCoefficients χ) (s : ℂ) +
      deriv (DirichletCharacter.LFunction χ) (s : ℂ) /
        DirichletCharacter.LFunction χ (s : ℂ) =
      -LSeries (fun n : ℕ => χ n * primePowerRemainder n) (s : ℂ) := by
    linear_combination he
  refine ⟨hp, ?_⟩
  rw [hid, norm_neg]
  exact hremBound

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RealPrimeSeries.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators
open Complex LSeries

noncomputable def realPrimeTerm {q : ℕ} (χ : DirichletCharacter ℝ q) (s : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then χ n * Real.log n / (n : ℝ) ^ s else 0

theorem primeLogTerm_ofReal {q : ℕ} (χ : DirichletCharacter ℝ q) (s : ℝ) (n : ℕ) :
    LSeries.term (primeLogCoefficients (χ.ringHomComp Complex.ofRealHom)) (s : ℂ) n =
      (realPrimeTerm χ s n : ℂ) := by
  by_cases hn : n = 0
  · subst n
    simp [realPrimeTerm]
  · rw [LSeries.term_of_ne_zero hn]
    by_cases hp : n.Prime
    · simp only [primeLogCoefficients, hp, ite_true, realPrimeTerm,
        MulChar.ringHomComp_apply,
        Complex.ofReal_div, Complex.ofReal_mul]
      change (χ n : ℂ) * (Real.log n : ℂ) / (n : ℂ) ^ (s : ℂ) = _
      rw [← Complex.ofReal_natCast n, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
    · simp [primeLogCoefficients, realPrimeTerm, hp]


theorem exists_realPrimeSeries_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℝ q) (s : ℝ), 1 < s →
      Summable (realPrimeTerm χ s) ∧
      |(∑' n, realPrimeTerm χ s n) +
        (deriv (DirichletCharacter.LFunction (χ.ringHomComp Complex.ofRealHom)) (s : ℂ) /
          DirichletCharacter.LFunction (χ.ringHomComp Complex.ofRealHom) (s : ℂ)).re| ≤ C := by
  obtain ⟨C, hC, herror⟩ := exists_primeLogDerivative_error
  refine ⟨C, hC, ?_⟩
  intro q hq χ s hs
  obtain ⟨hseries, hbound⟩ := herror q (χ.ringHomComp Complex.ofRealHom) s hs
  have hcast : Summable (fun n => (realPrimeTerm χ s n : ℂ)) :=
    hseries.congr (primeLogTerm_ofReal χ s)
  have hsum : LSeries (primeLogCoefficients (χ.ringHomComp Complex.ofRealHom)) (s : ℂ) =
      (((∑' n, realPrimeTerm χ s n) : ℝ) : ℂ) := by
    calc
      _ = ∑' n, (realPrimeTerm χ s n : ℂ) := tsum_congr (primeLogTerm_ofReal χ s)
      _ = _ := (Complex.ofReal_tsum _).symm
  refine ⟨Complex.summable_ofReal.mp hcast, ?_⟩
  rw [hsum] at hbound
  have hb := (Complex.abs_re_le_norm _).trans hbound
  simpa only [Complex.add_re, Complex.ofReal_re] using hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RealZeroKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def realZeroKernel (a y : ℝ) : ℝ := a / (a ^ 2 + y ^ 2)

theorem realZeroKernel_nonneg {a y : ℝ} (ha : 0 ≤ a) : 0 ≤ realZeroKernel a y :=
  div_nonneg ha (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem realZeroKernel_complex (s : ℝ) (ρ : ℂ) :
    ((s : ℂ) - ρ)⁻¹.re = realZeroKernel (s - ρ.re) ρ.im := by
  rw [Complex.inv_re]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.normSq_apply,
    Complex.sub_im, Complex.ofReal_im, zero_sub, neg_mul_neg, realZeroKernel, pow_two]

theorem realZeroKernel_ratio {a b y : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    realZeroKernel a y ≤ (b / a) * realZeroKernel b y := by
  have hb : 0 < b := ha.trans_le hab
  have hda : 0 < a ^ 2 + y ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg y)
  have hdb : 0 < b ^ 2 + y ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) (sq_nonneg y)
  have hs : 0 ≤ (b ^ 2 - a ^ 2) * y ^ 2 := by
    apply mul_nonneg _ (sq_nonneg y)
    nlinarith
  unfold realZeroKernel
  rw [← mul_div_assoc, div_le_div_iff₀ hda hdb]
  apply (mul_le_mul_iff_left₀ ha).mp
  field_simp
  nlinarith


theorem realZeroKernel_high {a b y : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 2) (hy : 1 ≤ y ^ 2) :
    realZeroKernel a y ≤ 5 * realZeroKernel b y := by
  have hb0 : 0 < b := ha.trans_le hab
  have hda : 0 < a ^ 2 + y ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg y)
  have hdb : 0 < b ^ 2 + y ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hb0) (sq_nonneg y)
  have hd : b ^ 2 + y ^ 2 ≤ 5 * (a ^ 2 + y ^ 2) := by nlinarith [sq_nonneg a]
  have h1 := mul_le_mul_of_nonneg_right hab hdb.le
  have h2 := mul_le_mul_of_nonneg_left hd hb0.le
  unfold realZeroKernel
  rw [← mul_div_assoc, div_le_div_iff₀ hda hdb]
  nlinarith

theorem realZeroKernel_gap {a b y c δ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hgap : b - a ≤ δ) (hregion : c * δ ≤ a) :
    realZeroKernel a y ≤ (1 + c⁻¹) * realZeroKernel b y := by
  have hδ : δ / a ≤ 1 / c := by
    apply (div_le_div_iff₀ ha hc).mpr
    nlinarith
  have hratio : b / a ≤ 1 + c⁻¹ := by
    have hg := div_le_div_of_nonneg_right (show b ≤ a + δ by linarith) ha.le
    rw [add_div, div_self ha.ne'] at hg
    exact hg.trans (by simpa only [one_div] using add_le_add (show (1 : ℝ) ≤ 1 from le_rfl) hδ)
  exact (realZeroKernel_ratio ha hab).trans
    (mul_le_mul_of_nonneg_right hratio (realZeroKernel_nonneg (ha.le.trans hab)))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RealZeroSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem realZeroKernel_le_inv {a y : ℝ} (ha : 0 < a) :
    realZeroKernel a y ≤ a⁻¹ := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  calc
    _ ≤ a / a ^ 2 := div_le_div_of_nonneg_left ha.le ha2 (by nlinarith [sq_nonneg y])
    _ = _ := by field_simp

theorem realZeroKernel_zero_free (ρ : ℂ) (s s₀ c δ C : ℝ)
    (hρ : 0 ≤ ρ.re ∧ ρ.re < 1) (hs : 1 < s) (hss : s ≤ s₀) (hs₀ : s₀ ≤ 2)
    (hc : 0 < c) (hC5 : 5 ≤ C) (hCc : 1 + c⁻¹ ≤ C)
    (hgap : s₀ - s ≤ δ) (hregion : ρ.im ^ 2 < 1 → c * δ ≤ s - ρ.re) :
    realZeroKernel (s - ρ.re) ρ.im ≤ C * realZeroKernel (s₀ - ρ.re) ρ.im := by
  have ha : 0 < s - ρ.re := by linarith [hρ.2]
  have hab : s - ρ.re ≤ s₀ - ρ.re := by linarith
  have hb : s₀ - ρ.re ≤ 2 := by linarith [hρ.1]
  have hn : 0 ≤ realZeroKernel (s₀ - ρ.re) ρ.im := realZeroKernel_nonneg (by linarith)
  by_cases hy : 1 ≤ ρ.im ^ 2
  · exact (realZeroKernel_high ha hab hb hy).trans (mul_le_mul_of_nonneg_right hC5 hn)
  · exact (realZeroKernel_gap ha hab hc (by linarith) (hregion (lt_of_not_ge hy))).trans
      (mul_le_mul_of_nonneg_right hCc hn)


theorem realZeroKernel_sum_bound {ι : Type*} (ρ : ι → ℂ) (E : Finset ι)
    (s s₀ c δ C : ℝ) (hρ : ∀ i, 0 ≤ (ρ i).re ∧ (ρ i).re < 1)
    (hs : 1 < s) (hss : s ≤ s₀) (hs₀ : s₀ ≤ 2) (hc : 0 < c)
    (hC5 : 5 ≤ C) (hCc : 1 + c⁻¹ ≤ C) (hgap : s₀ - s ≤ δ)
    (hregion : ∀ i ∉ E, (ρ i).im ^ 2 < 1 → c * δ ≤ s - (ρ i).re)
    (hsum : Summable (fun i => realZeroKernel (s₀ - (ρ i).re) (ρ i).im)) :
    Summable (fun i => realZeroKernel (s - (ρ i).re) (ρ i).im) ∧
      (∑' i, realZeroKernel (s - (ρ i).re) (ρ i).im) ≤
        C * (∑' i, realZeroKernel (s₀ - (ρ i).re) (ρ i).im) +
          ∑ i ∈ E, (s - (ρ i).re)⁻¹ := by
  let e : ι → ℝ := fun i => if i ∈ E then (s - (ρ i).re)⁻¹ else 0
  have he : Summable e := summable_of_ne_finset_zero (s := E) (by
    intro i hi
    simp only [e, ite_eq_right hi])
  have hE : ∑' i, e i = ∑ i ∈ E, (s - (ρ i).re)⁻¹ := by
    rw [tsum_eq_sum (s := E) (by intro i hi; simp only [e, ite_eq_right hi])]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [e, ite_eq_left hi]
  have hmaj := (hsum.mul_left C).add he
  have hp (i : ι) : realZeroKernel (s - (ρ i).re) (ρ i).im ≤
      C * realZeroKernel (s₀ - (ρ i).re) (ρ i).im + e i := by
    have ha : 0 < s - (ρ i).re := by linarith [(hρ i).2]
    have hn : 0 ≤ C * realZeroKernel (s₀ - (ρ i).re) (ρ i).im := by
      apply mul_nonneg (by linarith)
      apply realZeroKernel_nonneg
      linarith [(hρ i).2]
    by_cases hi : i ∈ E
    · have hb := realZeroKernel_le_inv (y := (ρ i).im) ha
      simp only [e, ite_eq_left hi]
      linarith
    · simpa only [e, ite_eq_right hi, add_zero] using
        realZeroKernel_zero_free (ρ i) s s₀ c δ C (hρ i) hs hss hs₀ hc hC5 hCc hgap (hregion i hi)
  have hsnew : Summable (fun i => realZeroKernel (s - (ρ i).re) (ρ i).im) :=
    Summable.of_nonneg_of_le (fun i => realZeroKernel_nonneg (by linarith [(hρ i).2])) hp hmaj
  refine ⟨hsnew, ?_⟩
  have hb := hsnew.tsum_le_tsum hp hmaj
  rwa [Summable.tsum_add (hsum.mul_left C) he, hsum.tsum_mul_left, hE] at hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PublishedRealZeros.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

structure PrimitiveRealCharacter where
  modulus : ℕ
  positive : 0 < modulus
  character : DirichletCharacter ℝ modulus
  primitive : character.IsPrimitive
  nontrivial : character ≠ 1

noncomputable def PrimitiveRealCharacter.complexCharacter (χ : PrimitiveRealCharacter) :
    DirichletCharacter ℂ χ.modulus := χ.character.ringHomComp Complex.ofRealHom

noncomputable def PrimitiveRealCharacter.L (χ : PrimitiveRealCharacter) : ℂ → ℂ :=
  @DirichletCharacter.LFunction χ.modulus ⟨χ.positive.ne'⟩ χ.complexCharacter

noncomputable def PrimitiveRealCharacter.logDerivative (χ : PrimitiveRealCharacter) (s : ℝ) : ℝ :=
  (deriv χ.L (s : ℂ) / χ.L (s : ℂ)).re


structure RealCharacterZeroExpansion (χ : PrimitiveRealCharacter) (C : ℝ) where
  zeros : ℕ → ℂ
  in_strip : ∀ i, 0 < (zeros i).re ∧ (zeros i).re < 1
  actual_zero : ∀ i, χ.L (zeros i) = 0
  summable : ∀ s : ℝ, 1 < s → s ≤ 2 →
    Summable (fun i => realZeroKernel (s - (zeros i).re) (zeros i).im)
  hadamard : ∀ s : ℝ, 1 < s → s ≤ 2 →
    |(∑' i, realZeroKernel (s - (zeros i).re) (zeros i).im) -
      χ.logDerivative s - (1 / 2) * Real.log χ.modulus| ≤ C


structure PublishedRealZeroInput (P : PublishedProgressionInput) where
  errorConstant : ℝ
  errorConstant_nonneg : 0 ≤ errorConstant
  expansion : ∀ χ : PrimitiveRealCharacter, RealCharacterZeroExpansion χ errorConstant
  region : ∀ (χ : PrimitiveRealCharacter) (Q : ℕ), 2 ≤ Q → χ.modulus ≤ Q →
    ∃ E : Finset ℕ, E.card ≤ 1 ∧
      (∀ i ∈ E, ((expansion χ).zeros i).im = 0 ∧
        1 - P.kappa / Real.log (4 * (Q : ℝ)) ≤ ((expansion χ).zeros i).re) ∧
      (∀ i ∉ E, ((expansion χ).zeros i).im ^ 2 < 1 →
        ((expansion χ).zeros i).re ≤ 1 - P.kappa / Real.log (4 * (Q : ℝ)))


def PublishedSiegelBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ e : PrimitiveRealZero,
    (1 - e.beta)⁻¹ ≤ C * (e.modulus : ℝ) ^ ε

noncomputable def RealCharacterZeroExpansion.realZero {χ : PrimitiveRealCharacter} {C : ℝ}
    (Z : RealCharacterZeroExpansion χ C) (i : ℕ) (hi : (Z.zeros i).im = 0) : PrimitiveRealZero where
  modulus := χ.modulus
  positive := χ.positive
  character := χ.character
  primitive := χ.primitive
  nontrivial := χ.nontrivial
  beta := (Z.zeros i).re
  beta_pos := (Z.in_strip i).1
  beta_lt_one := (Z.in_strip i).2
  zero := by
    have he : ((Z.zeros i).re : ℂ) = Z.zeros i := by
      apply Complex.ext <;> simp [hi]
    change χ.L _ = 0
    rw [he]
    exact Z.actual_zero i

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/HadamardPrimeBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem realCharacterZeroExpansion_anchor {χ : PrimitiveRealCharacter} {C : ℝ}
    (Z : RealCharacterZeroExpansion χ C) (s₀ L A : ℝ)
    (hs : 1 < s₀) (hs2 : s₀ ≤ 2) (hlog : Real.log χ.modulus ≤ L)
    (hderiv : χ.logDerivative s₀ ≤ L + A) (herror : A + C ≤ L / 2) :
    (∑' i, realZeroKernel (s₀ - (Z.zeros i).re) (Z.zeros i).im) ≤ 2 * L := by
  have hh := (abs_le.mp (Z.hadamard s₀ hs hs2)).2
  linarith


theorem exists_signed_prime_lower_of_zero_sum :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (χ : PrimitiveRealCharacter) (C : ℝ)
      (Z : RealCharacterZeroExpansion χ C) (s B : ℝ), 1 < s → s ≤ 2 →
      (∑' i, realZeroKernel (s - (Z.zeros i).re) (Z.zeros i).im) ≤ B →
      -B - C - A ≤ ∑' n, realPrimeTerm χ.character s n := by
  obtain ⟨A, hA, heuler⟩ := exists_realPrimeSeries_error
  refine ⟨A, hA, ?_⟩
  intro χ C Z s B hs hs2 hzeros
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have he := (heuler χ.modulus χ.character s hs).2
  change |(∑' n, realPrimeTerm χ.character s n) + χ.logDerivative s| ≤ A at he
  have hh := (abs_le.mp (Z.hadamard s hs hs2)).1
  have hlog : 0 ≤ Real.log (χ.modulus : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast χ.positive
  have he' := (abs_le.mp he).1
  linarith


theorem exceptional_zero_sum_bound (hSiegel : PublishedSiegelBound)
    (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧
    ∀ (χ : PrimitiveRealCharacter) (C : ℝ) (Z : RealCharacterZeroExpansion χ C)
      (E : Finset ℕ) (s : ℝ), E.card ≤ 1 → 1 < s →
      (∀ i ∈ E, (Z.zeros i).im = 0) →
      (∑ i ∈ E, (s - (Z.zeros i).re)⁻¹) ≤ K * (χ.modulus : ℝ) ^ ε := by
  obtain ⟨K, hK, hbound⟩ := hSiegel ε hε
  refine ⟨K, hK, ?_⟩
  intro χ C Z E s hE hs hreal
  have hf (i : ℕ) (hi : i ∈ E) : (s - (Z.zeros i).re)⁻¹ ≤ K * (χ.modulus : ℝ) ^ ε := by
    have hβ := (Z.in_strip i).2
    have he := hbound (Z.realZero i (hreal i hi))
    change (1 - (Z.zeros i).re)⁻¹ ≤ K * (χ.modulus : ℝ) ^ ε at he
    have hinv : (s - (Z.zeros i).re)⁻¹ ≤ (1 - (Z.zeros i).re)⁻¹ :=
      inv_anti₀ (by linarith) (by linarith)
    exact hinv.trans he
  calc
    _ ≤ (E.card : ℝ) * (K * (χ.modulus : ℝ) ^ ε) := by
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul E _ _ hf
    _ ≤ K * (χ.modulus : ℝ) ^ ε := by
      have hER : (E.card : ℝ) ≤ 1 := by exact_mod_cast hE
      have hnn : 0 ≤ K * (χ.modulus : ℝ) ^ ε := by positivity
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hER hnn

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PageSelection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Classical

noncomputable def selectedPageZero (P : PublishedProgressionInput) (Q : ℕ) :
    Option PrimitiveRealZero :=
  if h : ∃ e : PrimitiveRealZero, e.modulus ≤ Q ∧
      1 - P.kappa / Real.log (4 * (Q : ℝ)) ≤ e.beta then some h.choose else none

noncomputable def pageAtModulus (q : ℕ) (z : Option PrimitiveRealZero) :
    Option PrimitiveRealZero :=
  z.bind fun e => if e.modulus ∣ q then some e else none

theorem selectedPageZero_spec (P : PublishedProgressionInput) (Q : ℕ)
    (e : PrimitiveRealZero) (he : selectedPageZero P Q = some e) :
    e.modulus ≤ Q ∧ 1 - P.kappa / Real.log (4 * (Q : ℝ)) ≤ e.beta := by
  unfold selectedPageZero at he
  split at he
  next hex =>
    have h := Option.some.inj he
    exact h ▸ hex.choose_spec
  next => simp at he

theorem selectedPageZero_eq (P : PublishedProgressionInput) (Q : ℕ)
    (hQ : 2 ≤ Q) (e : PrimitiveRealZero) (hmod : e.modulus ≤ Q)
    (hnear : 1 - P.kappa / Real.log (4 * (Q : ℝ)) ≤ e.beta) :
    selectedPageZero P Q = some e := by
  have hex : ∃ f : PrimitiveRealZero, f.modulus ≤ Q ∧
      1 - P.kappa / Real.log (4 * (Q : ℝ)) ≤ f.beta := ⟨e, hmod, hnear⟩
  have heq := P.unique Q hQ hex.choose e hex.choose_spec.1 hmod hex.choose_spec.2 hnear
  unfold selectedPageZero
  rw [dite_eq_left hex, heq]

theorem page_region_mono (P : PublishedProgressionInput) {q Q : ℕ}
    (hq : 1 ≤ q) (hqQ : q ≤ Q) :
    1 - P.kappa / Real.log (4 * (q : ℝ)) ≤
      1 - P.kappa / Real.log (4 * (Q : ℝ)) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : 0 < Real.log (4 * (q : ℝ)) := Real.log_pos (by linarith)
  have hlog : Real.log (4 * (q : ℝ)) ≤ Real.log (4 * (Q : ℝ)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 4 hqQ)
  have hdiv := div_le_div_of_nonneg_left P.kappa_pos.le hpos hlog
  linarith

theorem localZero_eq_of_selected (P : PublishedProgressionInput) {q Q : ℕ}
    (hq : 1 ≤ q) (hqQ : q ≤ Q) (e : PrimitiveRealZero)
    (he : selectedPageZero P Q = some e) (hd : e.modulus ∣ q) :
    P.localZero q = some e :=
  P.complete q hq e hd
    ((page_region_mono P hq hqQ).trans (selectedPageZero_spec P Q e he).2)


theorem localZero_selected_alternative (P : PublishedProgressionInput) {q Q : ℕ}
    (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) :
    P.localZero q = pageAtModulus q (selectedPageZero P Q) ∨
      ∃ e : PrimitiveRealZero, P.localZero q = some e ∧
        e.beta < 1 - P.kappa / Real.log (4 * (Q : ℝ)) ∧
        pageAtModulus q (selectedPageZero P Q) = none := by
  cases hl : P.localZero q with
  | none =>
    left
    cases hg : selectedPageZero P Q with
    | none => simp [pageAtModulus]
    | some e =>
      by_cases hd : e.modulus ∣ q
      · have hc := localZero_eq_of_selected P hq hqQ e hg hd
        rw [hl] at hc
        contradiction
      · simp [pageAtModulus, hd]
  | some e =>
    have hd := P.divides q e hl
    by_cases hn : 1 - P.kappa / Real.log (4 * (Q : ℝ)) ≤ e.beta
    · left
      have he := selectedPageZero_eq P Q hQ e
        ((Nat.le_of_dvd (by omega) hd).trans hqQ) hn
      simp [he, pageAtModulus, hd]
    · right
      refine ⟨e, rfl, lt_of_not_ge hn, ?_⟩
      cases hg : selectedPageZero P Q with
      | none => simp [pageAtModulus]
      | some f =>
        by_cases hf : f.modulus ∣ q
        · have hc := localZero_eq_of_selected P hq hqQ f hg hf
          rw [hl] at hc
          have hef := Option.some.inj hc
          exact False.elim (hn (hef ▸ (selectedPageZero_spec P Q f hg).2))
        · simp [pageAtModulus, hf]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/OrdinaryPrimeIntervals.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter MeasureTheory

theorem PrimitiveRealZero.modulus_ne_one (e : PrimitiveRealZero) : e.modulus ≠ 1 := by
  let : NeZero e.modulus := ⟨Nat.ne_of_gt e.positive⟩
  intro h
  apply e.nontrivial
  exact (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := e.character)).mpr (e.primitive.trans h)

theorem PublishedProgressionInput.localZero_one (P : PublishedProgressionInput) :
    P.localZero 1 = none := by
  cases he : P.localZero 1 with
  | none => rfl
  | some e => exact False.elim (e.modulus_ne_one (Nat.dvd_one.mp (P.divides 1 e he)))

theorem PublishedProgressionInput.ordinary_log_interval (P : PublishedProgressionInput)
    {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (hshort : t ≤ s + 1) :
    |reciprocalPrimeInterval 1 0 (Real.exp s) (Real.exp t) - Real.log (t / s)| ≤
      18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt s) := by
  have h := P.local_log_interval 1 0 (by norm_num) (by norm_num) hs hst hshort
  rw [P.localZero_one] at h
  simp only [pageCoefficient, pageBeta, Nat.totient_one, Nat.cast_one,
    primeLogDensity, zero_mul, sub_zero, one_mul] at h
  rw [← intervalIntegral.integral_of_le hst,
    integral_one_div_of_pos (by linarith) (by linarith)] at h
  exact h

theorem log_unit_ratio_lower {s : ℝ} (hs : 0 < s) :
    1 / (s + 1) ≤ Real.log ((s + 1) / s) := by
  have h := Real.one_sub_inv_le_log_of_pos (x := (s + 1) / s)
    (div_pos (by linarith) hs)
  have heq : 1 - ((s + 1) / s)⁻¹ = 1 / (s + 1) := by
    field_simp
    ring
  rwa [heq] at h

theorem theta_log_error_small (C c : ℝ) (hc : 0 < c) :
    ∀ᶠ s : ℝ in atTop,
      18 * C * Real.exp (-c * Real.sqrt s) ≤ 1 / (2 * (s + 1)) := by
  have hpow := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).comp
    Real.tendsto_sqrt_atTop
  have hlin : Tendsto (fun s : ℝ => s * Real.exp (-c * Real.sqrt s)) atTop (nhds 0) := by
    apply hpow.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    dsimp only [Function.comp_def]
    rw [Real.rpow_two, Real.sq_sqrt hs]
  have hzero := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc).comp
    Real.tendsto_sqrt_atTop
  simp only [Real.rpow_zero, one_mul, Function.comp_def] at hzero
  have hsum : Tendsto (fun s : ℝ =>
      (s + 1) * (18 * C * Real.exp (-c * Real.sqrt s))) atTop (nhds 0) := by
    have hb : Tendsto (fun s : ℝ => 18 * C *
        (s * Real.exp (-c * Real.sqrt s) + Real.exp (-c * Real.sqrt s))) atTop (nhds 0) := by
      simpa only [add_zero, mul_zero] using ((hlin.add hzero).const_mul (18 * C))
    exact hb.congr (fun s => by ring)
  filter_upwards [hsum.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop (1 : ℝ)] with s hsmall hs
  apply (le_div_iff₀ (by positivity : 0 < 2 * (s + 1))).mpr
  nlinarith

theorem PublishedProgressionInput.ordinary_interval_lower (P : PublishedProgressionInput) :
    ∀ᶠ s : ℝ in atTop,
      1 / (2 * (s + 1)) ≤ reciprocalPrimeInterval 1 0 (Real.exp s) (Real.exp (s + 1)) := by
  filter_upwards [theta_log_error_small P.errorConstant P.decay P.decay_pos,
    eventually_ge_atTop (1 : ℝ)] with s herr hs
  have h := P.ordinary_log_interval hs (by linarith : s ≤ s + 1) le_rfl
  have hlower := log_unit_ratio_lower (by linarith : 0 < s)
  have hhalf : 1 / (s + 1) = 2 * (1 / (2 * (s + 1))) := by field_simp
  have hh := (abs_le.mp h).1
  linarith


theorem PublishedProgressionInput.ordinary_normalization_bound (P : PublishedProgressionInput) :
    ∀ᶠ s : ℝ in atTop,
      0 < reciprocalPrimeInterval 1 0 (Real.exp s) (Real.exp (s + 1)) ∧
      (reciprocalPrimeInterval 1 0 (Real.exp s) (Real.exp (s + 1)))⁻¹ ≤ 2 * (s + 1) := by
  filter_upwards [P.ordinary_interval_lower, eventually_ge_atTop (1 : ℝ)] with s hS hs
  have hpos : 0 < (1 : ℝ) / (2 * (s + 1)) := by positivity
  refine ⟨hpos.trans_le hS, ?_⟩
  have hi := one_div_le_one_div_of_le hpos hS
  simpa only [one_div, inv_inv] using hi

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ConductorDeletion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def deletedConductorPrime (D T : ℕ) : Option ℕ :=
  if h : ∃ p, p.Prime ∧ p ∣ D ∧ T ≤ p then some h.choose else none

theorem deletedConductorPrime_spec {D T p : ℕ}
    (h : deletedConductorPrime D T = some p) : p.Prime ∧ p ∣ D ∧ T ≤ p := by
  unfold deletedConductorPrime at h
  split at h
  next hex =>
    have hp : hex.choose = p := Option.some.inj h
    exact hp ▸ hex.choose_spec
  next => simp at h


theorem conductor_dvd_frequency_of_deletion (D Q R T : ℕ)
    (hQ : ∀ p, p.Prime → p ∣ Q → p < T)
    (hR : ∀ p, p.Prime → p ∣ R → T ≤ p)
    (hdeleted : ∀ p, deletedConductorPrime D T = some p → ¬p ∣ R)
    (hD : D ∣ Q * R) : D ∣ Q := by
  by_cases hlarge : ∃ p, p.Prime ∧ p ∣ D ∧ T ≤ p
  · have hsel : deletedConductorPrime D T = some hlarge.choose := by
      simp [deletedConductorPrime, hlarge]
    obtain ⟨hp, hpD, hpT⟩ := hlarge.choose_spec
    have hpQR := dvd_trans hpD hD
    rcases hp.dvd_mul.mp hpQR with hpQ | hpR
    · exact False.elim ((not_lt_of_ge hpT) (hQ _ hp hpQ))
    · exact False.elim (hdeleted _ hsel hpR)
  · have hcop : D.Coprime R := Nat.coprime_of_dvd fun p hp hpD hpR =>
      hlarge ⟨p, hp, hpD, hR p hp hpR⟩
    exact hcop.dvd_of_dvd_mul_left (by simpa only [Nat.mul_comm] using hD)


theorem excluded_prime_not_dvd_product {p : ℕ} (hp : p.Prime)
    (P : Finset ℕ) (e : ℕ → ℕ) (hP : ∀ q ∈ P, q.Prime) (hex : p ∉ P) :
    ¬p ∣ ∏ q ∈ P, q ^ e q := by
  have hcop : p.Coprime (∏ q ∈ P, q ^ e q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    apply Nat.Coprime.pow_right
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have heq := (Nat.prime_dvd_prime_iff_eq hp (hP q hq)).mp hd
    exact hex (heq ▸ hq)
  exact hp.coprime_iff_not_dvd.mp hcop

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PageConductorProjection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Classical


theorem pageAtModulus_mul_eq (z : Option PrimitiveRealZero) (Q R T : ℕ)
    (hQ : ∀ p, p.Prime → p ∣ Q → p < T)
    (hR : ∀ p, p.Prime → p ∣ R → T ≤ p)
    (hexcluded : ∀ e, z = some e → ∀ p,
      deletedConductorPrime e.modulus T = some p → ¬p ∣ R) :
    pageAtModulus (Q * R) z = pageAtModulus Q z := by
  cases z with
  | none => rfl
  | some e =>
    by_cases hd : e.modulus ∣ Q * R
    · have hf := conductor_dvd_frequency_of_deletion e.modulus Q R T hQ hR
        (hexcluded e rfl) hd
      simp [pageAtModulus, hd, hf]
    · have hf : ¬e.modulus ∣ Q := fun h => hd (dvd_mul_of_dvd_left h R)
      simp [pageAtModulus, hd, hf]


theorem pageCoefficient_eq_of_modEq (z : Option PrimitiveRealZero) {Q a b : ℕ}
    (hab : Nat.ModEq Q a b) :
    pageCoefficient (pageAtModulus Q z) a = pageCoefficient (pageAtModulus Q z) b := by
  cases z with
  | none => rfl
  | some e =>
    by_cases hd : e.modulus ∣ Q
    · have heq : (a : ZMod e.modulus) = (b : ZMod e.modulus) :=
        (ZMod.natCast_eq_natCast_iff a b e.modulus).mpr (hab.of_dvd hd)
      simp only [pageAtModulus, Option.bind_some, ite_eq_left hd, pageCoefficient, heq]
    · simp [pageAtModulus, hd, pageCoefficient]

theorem selectedPageCorrection_frequency (P : PublishedProgressionInput) (N Q R T : ℕ)
    (hQ : ∀ p, p.Prime → p ∣ Q → p < T)
    (hR : ∀ p, p.Prime → p ∣ R → T ≤ p)
    (hexcluded : ∀ e, selectedPageZero P N = some e → ∀ p,
      deletedConductorPrime e.modulus T = some p → ¬p ∣ R)
    {a b : ℕ} (hab : Nat.ModEq Q a b) :
    pageCoefficient (pageAtModulus (Q * R) (selectedPageZero P N)) a =
      pageCoefficient (pageAtModulus (Q * R) (selectedPageZero P N)) b := by
  rw [pageAtModulus_mul_eq (selectedPageZero P N) Q R T hQ hR hexcluded]
  exact pageCoefficient_eq_of_modEq _ hab

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/FinitePriorDensity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def finitePriorDensity {X : Type*} (μ : X → ℝ) (F : X → ℂ) (x : X) : ℂ :=
  F x / (μ x : ℂ)


theorem finitePriorDensity_cancel {X : Type*} (μ : X → ℝ) (F : X → ℂ)
    (c : X → ℝ) (B : ℝ) (hc : ∀ x, 0 < c x)
    (hbound : ∀ x, ‖F x‖ * c x ≤ B * μ x) (x : X) :
    (μ x : ℂ) * finitePriorDensity μ F x = F x := by
  by_cases hμ : μ x = 0
  · have hF : F x = 0 := by
      apply norm_eq_zero.mp
      have h := hbound x
      rw [hμ, mul_zero] at h
      have hp := hc x
      exact le_antisymm (by nlinarith [norm_nonneg (F x)]) (norm_nonneg _)
    simp only [finitePriorDensity, hμ, hF, Complex.ofReal_zero, zero_div, mul_zero]
  · unfold finitePriorDensity
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hμ)

theorem finitePriorDensity_bound {X : Type*} (μ : X → ℝ) (F : X → ℂ)
    (c : X → ℝ) (B : ℝ) (hμ : ∀ x, 0 ≤ μ x) (hB : 0 ≤ B)
    (hbound : ∀ x, ‖F x‖ * c x ≤ B * μ x) (x : X) :
    ‖finitePriorDensity μ F x‖ * c x ≤ B := by
  by_cases hz : μ x = 0
  · simp only [finitePriorDensity, hz, Complex.ofReal_zero, div_zero, norm_zero, zero_mul]
    exact hB
  · have hp : 0 < μ x := lt_of_le_of_ne (hμ x) (Ne.symm hz)
    simp only [finitePriorDensity, norm_div, Complex.norm_real, Real.norm_of_nonneg (hμ x)]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hp).mpr (hbound x)

theorem finitePriorDensity_ne_zero {X : Type*} (μ : X → ℝ) (F : X → ℂ)
    (x : X) (h : finitePriorDensity μ F x ≠ 0) : F x ≠ 0 := by
  intro hF
  apply h
  simp only [finitePriorDensity, hF, zero_div]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/AnalyticLogBall.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Metric Set
open scoped Topology

theorem exists_normalized_log_on_ball (g : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (hne : ∀ z ∈ ball 0 R, g z ≠ 0) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ (∀ z ∈ ball 0 R, HasDerivAt F (logDeriv g z) z) ∧
      ∀ z ∈ ball 0 R, g z = g 0 * exp (F z) := by
  have hd : DifferentiableOn ℂ (logDeriv g) (ball 0 R) := by
    intro z hz
    exact ((hg z hz).deriv.div (hg z hz) (hne z hz)).differentiableWithinAt
  obtain ⟨F, hF0, hF⟩ := hd.isExactOn_ball.with_val_at 0 0
  refine ⟨F, hF0, hF, ?_⟩
  let H : ℂ → ℂ := fun z => g z * exp (-F z)
  have hH (z : ℂ) (hz : z ∈ ball 0 R) : HasDerivAt H 0 z := by
    have h := (hg z hz).differentiableAt.hasDerivAt.mul ((hF z hz).neg.cexp)
    convert h using 1
    dsimp only [logDeriv_apply]
    field_simp [hne z hz]
    ring
  have hHD : DifferentiableOn ℂ H (ball 0 R) := fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  intro z hz
  have hc := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
    hHD (fun w hw => (hH w hw).deriv) hz (mem_ball_self hR)
  change g z * exp (-F z) = g 0 * exp (-F 0) at hc
  rw [hF0, neg_zero, exp_zero, mul_one, exp_neg] at hc
  have hmul := congrArg (fun w : ℂ => w * exp (F z)) hc
  simpa [mul_assoc, exp_ne_zero] using hmul

theorem normalized_log_re (g F : ℂ → ℂ) (z : ℂ) (hg0 : g 0 ≠ 0)
    (he : g z = g 0 * exp (F z)) :
    (F z).re = Real.log ‖g z‖ - Real.log ‖g 0‖ := by
  have hnorm := congrArg norm he
  rw [norm_mul, norm_exp] at hnorm
  have hh := congrArg Real.log hnorm
  rw [Real.log_mul (norm_ne_zero_iff.mpr hg0) (Real.exp_ne_zero _), Real.log_exp] at hh
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/LogDerivativeDiskBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Metric Set
open scoped Topology

theorem logDeriv_norm_le_of_disk (g : ℂ → ℂ) (R A : ℝ) (hR : 0 < R) (hA : 0 < A)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (hne : ∀ z ∈ ball 0 R, g z ≠ 0)
    (hlog : ∀ z ∈ ball 0 R, Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A) :
    ‖logDeriv g 0‖ ≤ 4 * A / R := by
  obtain ⟨F, hF0, hF, heF⟩ := exists_normalized_log_on_ball g R hR hg hne
  have hd : DifferentiableOn ℂ F (ball 0 R) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hreal : MapsTo F (ball 0 R) {z : ℂ | z.re ≤ A} := by
    intro z hz
    change (F z).re ≤ A
    rw [normalized_log_re g F z (hne 0 (mem_ball_self hR)) (heF z hz)]
    exact hlog z hz
  have hhalf : 0 < R / 2 := by positivity
  have hsmall (z : ℂ) (hz : z ∈ closedBall 0 (R / 2)) : z ∈ ball 0 R := by
    exact mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith))
  have hdc : DiffContOnCl ℂ F (ball 0 (R / 2)) := by
    refine ⟨hd.mono (ball_subset_ball (by linarith)), ?_⟩
    rw [closure_ball 0 hhalf.ne']
    exact fun z hz => (hF z (hsmall z hz)).continuousAt.continuousWithinAt
  have hb : ∀ z ∈ sphere 0 (R / 2), ‖F z‖ ≤ 2 * A := by
    intro z hz
    have hn : ‖z‖ = R / 2 := by simpa using hz
    have hh := Complex.borelCaratheodory_zero hA hd hreal hR
      (hsmall z (sphere_subset_closedBall hz)) hF0
    rw [hn] at hh
    convert hh using 1
    field_simp
    ring
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hhalf hdc hb
  rw [(hF 0 (mem_ball_self hR)).deriv] at hh
  convert hh using 1
  field_simp
  ring


theorem logDeriv_norm_le_inner_disk (g : ℂ → ℂ) (R A : ℝ) (hR : 0 < R) (hA : 0 < A)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (hne : ∀ z ∈ ball 0 R, g z ≠ 0)
    (hlog : ∀ z ∈ ball 0 R, Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A)
    (w : ℂ) (hw : ‖w‖ ≤ R / 2) : ‖logDeriv g w‖ ≤ 24 * A / R := by
  obtain ⟨F, hF0, hF, heF⟩ := exists_normalized_log_on_ball g R hR hg hne
  have hd : DifferentiableOn ℂ F (ball 0 R) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hreal : MapsTo F (ball 0 R) {z : ℂ | z.re ≤ A} := by
    intro z hz
    change (F z).re ≤ A
    rw [normalized_log_re g F z (hne 0 (mem_ball_self hR)) (heF z hz)]
    exact hlog z hz
  have hv (v : ℂ) (hv : v ∈ closedBall w (R / 4)) : ‖v‖ ≤ 3 * R / 4 := by
    have hh := norm_le_norm_sub_add v w
    have hdist : ‖v - w‖ ≤ R / 4 := by simpa only [mem_closedBall, dist_eq_norm] using hv
    linarith
  have hvball (v : ℂ) (h : v ∈ closedBall w (R / 4)) : v ∈ ball 0 R := by
    rw [mem_ball, dist_zero_right]
    linarith [hv v h]
  have hdc : DiffContOnCl ℂ F (ball w (R / 4)) := by
    apply DiffContOnCl.mk_ball
    · intro v hv'
      exact (hF v (hvball v (ball_subset_closedBall hv'))).differentiableAt.differentiableWithinAt
    · exact fun v hv' => (hF v (hvball v hv')).continuousAt.continuousWithinAt
  have hbound : ∀ v ∈ sphere w (R / 4), ‖F v‖ ≤ 6 * A := by
    intro v hv'
    have hvC := sphere_subset_closedBall hv'
    have hnv := hv v hvC
    have hden : 0 < R - ‖v‖ := by linarith
    have hh := Complex.borelCaratheodory_zero hA hd hreal hR (hvball v hvC) hF0
    apply hh.trans
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by positivity : 0 < R / 4) hdc hbound
  have hwball : w ∈ ball 0 R := by rw [mem_ball, dist_zero_right]; linarith
  rw [(hF w hwball).deriv] at hh
  convert hh using 1
  field_simp
  ring

end Ostmann

end OAI

end
