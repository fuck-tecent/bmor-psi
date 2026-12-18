import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseConductorCutoff
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLaplaceDensity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ProgressionConstantRestriction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HistoryCoprimalityRemoval
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Mathlib.Algebra.Field.ZMod
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AnchorMatchingCount
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterTargetGaps
import Mathlib.Data.Nat.Totient
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterDepthChoice
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampledPrimeCoincidence
import Mathlib.Algebra.BigOperators.Intervals
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseCoverageContradiction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampleEqualityPatterns
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Group
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SmoothPolynomialWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

structure ClippedPolynomialFactor where
  polynomial : Polynomial ℝ
  profile : ℝ → ℂ
  lo : ℝ
  hi : ℝ
  bound : ℝ
  lip : ℝ
  lo_le_hi : lo ≤ hi
  bound_nonneg : 0 ≤ bound
  lip_nonneg : 0 ≤ lip
  norm_le : ∀ x ∈ Set.Icc lo hi, ‖profile x‖ ≤ bound
  lipschitz : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi,
    ‖profile x - profile y‖ ≤ lip * |x - y|

noncomputable def ClippedPolynomialFactor.value (f : ClippedPolynomialFactor) (x : ℝ) : ℂ :=
  f.profile (clipRealInterval f.lo f.hi (f.polynomial.eval x))

theorem ClippedPolynomialFactor.value_of_mem (f : ClippedPolynomialFactor) (x : ℝ)
    (hx : f.polynomial.eval x ∈ Set.Icc f.lo f.hi) :
    f.value x = f.profile (f.polynomial.eval x) := by
  simp only [value, clipRealInterval, min_eq_right hx.2, max_eq_right hx.1]

theorem ClippedPolynomialFactor.norm_value (f : ClippedPolynomialFactor) (x : ℝ) :
    ‖f.value x‖ ≤ f.bound :=
  f.norm_le _ (clipRealInterval_bounds f.lo f.hi _ f.lo_le_hi)

theorem ClippedPolynomialFactor.variation (f : ClippedPolynomialFactor)
    (S : Finset ℝ) (hroots : ∀ r, r ∈ f.polynomial.derivative.roots → r ∈ S)
    (u : ℕ → ℝ) (hu : Monotone u) (N : ℕ)
    (hcode : rootCellCode S (u 0) = rootCellCode S (u (N - 1))) :
    discreteVariation (fun j => f.value (u j)) N ≤ f.bound + f.lip * (f.hi - f.lo) := by
  let v : ℕ → ℝ := fun j => clipRealInterval f.lo f.hi (f.polynomial.eval (u j))
  have hr (j : ℕ) (_hj : j ≤ N - 1) : v j ∈ Set.Icc f.lo f.hi :=
    clipRealInterval_bounds f.lo f.hi _ f.lo_le_hi
  have hu' (j : ℕ) (hj : j ≤ N - 1) : u j ∈ Set.Icc (u 0) (u (N - 1)) :=
    ⟨hu (Nat.zero_le _), hu hj⟩
  change discreteVariation (fun j => f.profile (v j)) N ≤ _
  rcases polynomial_monotoneOn_of_root_cell f.polynomial S hroots hcode with hm | hm
  · apply discreteVariation_comp_monotoneOn f.profile v f.lo f.hi f.bound f.lip N
      f.lip_nonneg f.norm_le f.lipschitz hr
    intro j hj
    exact clipRealInterval_monotone f.lo f.hi
      (hm (hu' j hj.le) (hu' (j + 1) (by omega)) (hu (by omega)))
  · apply discreteVariation_comp_antitoneOn f.profile v f.lo f.hi f.bound f.lip N
      f.lip_nonneg f.norm_le f.lipschitz hr
    intro j hj
    exact clipRealInterval_monotone f.lo f.hi
      (hm (hu' j hj.le) (hu' (j + 1) (by omega)) (hu (by omega)))

noncomputable def smoothPolynomialWeight {n : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (x : ℝ) : ℂ := ∏ i, (F i).value x

noncomputable def smoothPolynomialBudget {n : ℕ} (F : Fin n → ClippedPolynomialFactor) : ℝ :=
  ∏ i, (2 * (F i).bound + (F i).lip * ((F i).hi - (F i).lo))

theorem smoothPolynomialBudget_nonneg {n : ℕ} (F : Fin n → ClippedPolynomialFactor) :
    0 ≤ smoothPolynomialBudget F := by
  apply Finset.prod_nonneg
  intro i _
  exact add_nonneg (mul_nonneg (by norm_num) (F i).bound_nonneg)
    (mul_nonneg (F i).lip_nonneg (sub_nonneg.mpr (F i).lo_le_hi))

theorem smoothPolynomialWeight_norm {n : ℕ} (F : Fin n → ClippedPolynomialFactor) (x : ℝ) :
    ‖smoothPolynomialWeight F x‖ ≤ smoothPolynomialBudget F := by
  rw [smoothPolynomialWeight, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  apply ((F i).norm_value x).trans
  have h := mul_nonneg (F i).lip_nonneg (sub_nonneg.mpr (F i).lo_le_hi)
  linarith [(F i).bound_nonneg]

theorem smoothPolynomialWeight_variation {n : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (S : Finset ℝ) (hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S)
    (u : ℕ → ℝ) (hu : Monotone u) (N : ℕ)
    (hcode : rootCellCode S (u 0) = rootCellCode S (u (N - 1))) :
    discreteVariation (fun j => smoothPolynomialWeight F (u j)) N ≤ smoothPolynomialBudget F := by
  have hV (i : Fin n) : 0 ≤ (F i).bound + (F i).lip * ((F i).hi - (F i).lo) :=
    (add_nonneg) (F i).bound_nonneg
      (mul_nonneg (F i).lip_nonneg (sub_nonneg.mpr (F i).lo_le_hi))
  have ht := discreteVariation_prod n (fun i j => (F i).value (u j))
    (fun i => (F i).bound) (fun i => (F i).bound + (F i).lip * ((F i).hi - (F i).lo)) N
    (fun i => (F i).bound_nonneg) hV (fun i j => (F i).norm_value (u j))
    (fun i => (F i).variation S (hroots i) u hu N hcode)
  change discreteVariation (fun j => ∏ i, (F i).value (u j)) N ≤ _
  apply ht.trans_eq
  apply Finset.prod_congr rfl
  intro i _
  ring

theorem smoothPolynomial_reciprocal_variation {n : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (S : Finset ℝ) (hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S)
    (b d : ℝ) (hb : 0 < b) (hd : 0 ≤ d) (N : ℕ)
    (hcode : rootCellCode S b = rootCellCode S (b + d * ((N - 1 : ℕ) : ℝ))) :
    discreteVariation (fun j => Complex.ofReal ((b + d * j)⁻¹) *
      smoothPolynomialWeight F (b + d * j)) N ≤ 2 * b⁻¹ * smoothPolynomialBudget F := by
  have hu : Monotone (fun j : ℕ => b + d * j) := by
    intro i j hij
    have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hijR hd)
  have hc : rootCellCode S (b + d * (0 : ℕ)) = rootCellCode S (b + d * (N - 1 : ℕ)) := by
    simpa only [Nat.cast_zero, mul_zero, add_zero] using hcode
  exact reciprocal_progression_product_variation b d hb hd _ N
    (smoothPolynomialBudget F) (smoothPolynomialBudget F) le_rfl
    (fun j => smoothPolynomialWeight_norm F _) (smoothPolynomialWeight_variation F S hroots _ hu N hc)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/WeightedPrimeIntervals.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators
open MeasureTheory

noncomputable def weightedReciprocalPrimeInterval (q a : ℕ) (s t : ℝ)
    (w : ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc ⌊Real.exp s⌋₊ ⌊Real.exp t⌋₊,
    if p.Prime ∧ Nat.ModEq q p a then w (Real.log p) * (p : ℝ)⁻¹ else 0

theorem log_mem_of_mem_exp_interval {p : ℕ} {s t : ℝ}
    (hp : p ∈ Finset.Ioc ⌊Real.exp s⌋₊ ⌊Real.exp t⌋₊) :
    Real.log (p : ℝ) ∈ Set.Ioc s t := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hp
  have hexp : Real.exp s < p := Nat.lt_of_floor_lt hlo
  have hp0 : (0 : ℝ) < p := (Real.exp_pos s).trans hexp
  exact ⟨(Real.lt_log_iff_exp_lt hp0).mpr hexp,
    (Real.log_le_iff_le_exp hp0).mpr ((Nat.le_floor_iff (Real.exp_pos t).le).mp hhi)⟩

theorem reciprocalPrimeInterval_nonneg (q a : ℕ) (u v : ℝ) :
    0 ≤ reciprocalPrimeInterval q a u v := by
  apply Finset.sum_nonneg
  intro p _
  split <;> positivity


theorem weightedReciprocalPrimeInterval_freeze (q a : ℕ) (s t : ℝ)
    (w : ℝ → ℝ) (w₀ η : ℝ)
    (hw : ∀ y ∈ Set.Ioc s t, |w y - w₀| ≤ η) :
    |weightedReciprocalPrimeInterval q a s t w -
      w₀ * reciprocalPrimeInterval q a (Real.exp s) (Real.exp t)| ≤
      η * reciprocalPrimeInterval q a (Real.exp s) (Real.exp t) := by
  let S := Finset.Ioc ⌊Real.exp s⌋₊ ⌊Real.exp t⌋₊
  have heq : weightedReciprocalPrimeInterval q a s t w -
      w₀ * reciprocalPrimeInterval q a (Real.exp s) (Real.exp t) =
      ∑ p ∈ S, if p.Prime ∧ Nat.ModEq q p a then
        (w (Real.log p) - w₀) * (p : ℝ)⁻¹ else 0 := by
    unfold weightedReciprocalPrimeInterval reciprocalPrimeInterval
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split <;> simp_all [sub_mul]
  rw [heq, ← Real.norm_eq_abs]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ S, η * (if p.Prime ∧ Nat.ModEq q p a then (p : ℝ)⁻¹ else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases h : p.Prime ∧ Nat.ModEq q p a
      · rw [ite_eq_left h, ite_eq_left h, norm_mul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (p : ℝ)⁻¹)]
        exact mul_le_mul_of_nonneg_right (hw _ (log_mem_of_mem_exp_interval hp))
          (inv_nonneg.mpr (Nat.cast_nonneg p))
      · simp [h]
    _ = _ := by rw [← Finset.mul_sum]; rfl

theorem primeLogDensity_abs_le_two (φ χ β : ℝ) (hφ : 1 ≤ φ)
    (hχ : |χ| ≤ 1) (hβ : β ≤ 1) {y : ℝ} (hy : 1 ≤ y) :
    |primeLogDensity φ χ β y| ≤ 2 := by
  obtain ⟨hn, hu⟩ := primeLogDensity_bounds φ χ β (by linarith) hχ hβ (by linarith)
  rw [abs_of_nonneg hn]
  apply hu.trans
  exact div_le_self (by norm_num) (by nlinarith : (1 : ℝ) ≤ φ * y)

theorem primeLogDensity_integral_abs_le_two (φ χ β : ℝ) (hφ : 1 ≤ φ)
    (hχ : |χ| ≤ 1) (hβ : β ≤ 1) {s t : ℝ}
    (hs : 1 ≤ s) (hst : s ≤ t) (hshort : t ≤ s + 1) :
    |∫ y in Set.Ioc s t, primeLogDensity φ χ β y| ≤ 2 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s) (b := t) (C := (2 : ℝ)) (f := primeLogDensity φ χ β)
    (fun y hy => by
      rw [Real.norm_eq_abs]
      exact primeLogDensity_abs_le_two φ χ β hφ hχ hβ
        (hs.trans (((Set.uIoc_of_le hst) ▸ hy).1.le)))
  rw [intervalIntegral.integral_of_le hst, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hst)] at h
  linarith

theorem primeLogDensity_integral_freeze (φ χ β : ℝ) (hφ : 1 ≤ φ)
    (hχ : |χ| ≤ 1) (hβ : β ≤ 1) {s t : ℝ}
    (hs : 1 ≤ s) (hst : s ≤ t) (hshort : t ≤ s + 1)
    (w : ℝ → ℝ) (hwc : ContinuousOn w (Set.Icc s t)) (w₀ η : ℝ) (hη : 0 ≤ η)
    (hw : ∀ y ∈ Set.Ioc s t, |w y - w₀| ≤ η) :
    |(∫ y in Set.Ioc s t, w y * primeLogDensity φ χ β y) -
      w₀ * (∫ y in Set.Ioc s t, primeLogDensity φ χ β y)| ≤ 2 * η := by
  have hc := continuousOn_primeLogDensity φ χ β (t := t) (lt_of_lt_of_le zero_lt_one hs)
  have hiw : IntegrableOn (fun y => w y * primeLogDensity φ χ β y) (Set.Ioc s t) :=
    (hwc.mul hc).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hic : IntegrableOn (fun y => w₀ * primeLogDensity φ χ β y) (Set.Ioc s t) :=
    (continuousOn_const.mul hc).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have heq : (∫ y in Set.Ioc s t, w y * primeLogDensity φ χ β y) -
      w₀ * (∫ y in Set.Ioc s t, primeLogDensity φ χ β y) =
      ∫ y in Set.Ioc s t, (w y - w₀) * primeLogDensity φ χ β y := by
    rw [← integral_const_mul, ← integral_sub hiw hic]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y _
    ring
  rw [heq]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s) (b := t) (C := 2 * η)
    (f := fun y => (w y - w₀) * primeLogDensity φ χ β y)
    (fun y hy => by
      have hy' := (Set.uIoc_of_le hst) ▸ hy
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_mul (hw y hy')
        (primeLogDensity_abs_le_two φ χ β hφ hχ hβ (hs.trans hy'.1.le))
        (abs_nonneg _) hη).trans_eq (mul_comm η 2))
  rw [intervalIntegral.integral_of_le hst, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hst)] at h
  exact h.trans (by nlinarith)


theorem weighted_prime_log_interval_error (q a : ℕ) (φ χ β : ℝ)
    (hφ : 1 ≤ φ) (hχ : |χ| ≤ 1) (hβ : β ≤ 1) {s t : ℝ}
    (hs : 1 ≤ s) (hst : s ≤ t) (hshort : t ≤ s + 1)
    (w : ℝ → ℝ) (hwc : ContinuousOn w (Set.Icc s t)) (w₀ η δ : ℝ) (hη : 0 ≤ η)
    (hw : ∀ y ∈ Set.Ioc s t, |w y - w₀| ≤ η)
    (hbare : |reciprocalPrimeInterval q a (Real.exp s) (Real.exp t) -
      ∫ y in Set.Ioc s t, primeLogDensity φ χ β y| ≤ δ) :
    |weightedReciprocalPrimeInterval q a s t w -
      ∫ y in Set.Ioc s t, w y * primeLogDensity φ χ β y| ≤
      (|w₀| + η) * δ + 4 * η := by
  let S := reciprocalPrimeInterval q a (Real.exp s) (Real.exp t)
  let I := ∫ y in Set.Ioc s t, primeLogDensity φ χ β y
  let W := weightedReciprocalPrimeInterval q a s t w
  let J := ∫ y in Set.Ioc s t, w y * primeLogDensity φ χ β y
  have hS : S ≤ δ + 2 := by
    have hI := primeLogDensity_integral_abs_le_two φ χ β hφ hχ hβ hs hst hshort
    have hbare' := (le_abs_self _).trans hbare
    have hI' := (le_abs_self _).trans hI
    dsimp [S, I] at *
    linarith
  have hfreeze := weightedReciprocalPrimeInterval_freeze q a s t w w₀ η hw
  have hweighted := primeLogDensity_integral_freeze φ χ β hφ hχ hβ
    hs hst hshort w hwc w₀ η hη hw
  have hscale : |w₀ * S - w₀ * I| ≤ |w₀| * δ := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left hbare (abs_nonneg _)
  have h₁ := norm_sub_le_norm_sub_add_norm_sub W (w₀ * S) (w₀ * I)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub W (w₀ * I) J
  simp only [Real.norm_eq_abs] at h₁ h₂
  have hweighted' : |w₀ * I - J| ≤ 2 * η := by
    rw [abs_sub_comm]
    exact hweighted
  have hηS : η * S ≤ η * (δ + 2) := mul_le_mul_of_nonneg_left hS hη
  dsimp [S, I, W, J] at *
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ClearedHistoryPivot.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

structure ClearedHistoryValue (σ : Type*) where
  numerator : MvPolynomial σ ℤ
  denominator : ℤ
  denominator_ne_zero : denominator ≠ 0

namespace ClearedHistoryValue

variable {σ : Type*}

noncomputable def ofVariable (i : σ) : ClearedHistoryValue σ := ⟨MvPolynomial.X i, 1, one_ne_zero⟩

noncomputable def constant (a : ℤ) : ClearedHistoryValue σ := ⟨MvPolynomial.C a, 1, one_ne_zero⟩

noncomputable def prod {I : Type*} (S : Finset I) (f : I → ClearedHistoryValue σ) :
    ClearedHistoryValue σ :=
  ⟨∏ i ∈ S, (f i).numerator, ∏ i ∈ S, (f i).denominator,
    Finset.prod_ne_zero_iff.mpr (fun i _ => (f i).denominator_ne_zero)⟩


noncomputable def pivot (left right : ClearedHistoryValue σ) (v w s : ℤ) (hs : s ≠ 0) :
    ClearedHistoryValue σ :=
  ⟨MvPolynomial.C (v * left.denominator) * right.numerator -
      MvPolynomial.C (w * right.denominator) * left.numerator,
    s * left.denominator * right.denominator,
    mul_ne_zero (mul_ne_zero hs left.denominator_ne_zero) right.denominator_ne_zero⟩

noncomputable def eval (F : ClearedHistoryValue σ) (x : σ → ℚ) : ℚ :=
  MvPolynomial.eval₂ (Int.castRingHom ℚ) x F.numerator / F.denominator

theorem eval_variable (i : σ) (x : σ → ℚ) : (ofVariable i).eval x = x i := by
  simp only [eval, ofVariable, MvPolynomial.eval₂_X, Int.cast_one, div_one]

theorem eval_constant (a : ℤ) (x : σ → ℚ) : (constant a).eval x = a := by
  simp only [eval, constant, MvPolynomial.eval₂_C, Int.cast_one, div_one]
  rfl

theorem eval_prod {I : Type*} (S : Finset I) (f : I → ClearedHistoryValue σ) (x : σ → ℚ) :
    (prod S f).eval x = ∏ i ∈ S, (f i).eval x := by
  simp only [eval, prod, MvPolynomial.eval₂_eq_eval_map, map_prod, Finset.prod_div_distrib]
  push_cast
  rfl

theorem eval_pivot (left right : ClearedHistoryValue σ) (v w s : ℤ) (hs : s ≠ 0)
    (x : σ → ℚ) :
    (pivot left right v w s hs).eval x = (v * right.eval x - w * left.eval x) / s := by
  have hL : (left.denominator : ℚ) ≠ 0 := Int.cast_ne_zero.mpr left.denominator_ne_zero
  have hR : (right.denominator : ℚ) ≠ 0 := Int.cast_ne_zero.mpr right.denominator_ne_zero
  have hS : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs
  simp only [eval, pivot, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_C, Int.coe_castRingHom, Int.cast_mul]
  field_simp

theorem degree_prod {I : Type*} (S : Finset I) (f : I → ClearedHistoryValue σ) :
    (prod S f).numerator.totalDegree ≤ ∑ i ∈ S, (f i).numerator.totalDegree :=
  MvPolynomial.totalDegree_finsetProd _ _

theorem degree_pivot (left right : ClearedHistoryValue σ) (v w s : ℤ) (hs : s ≠ 0) :
    (pivot left right v w s hs).numerator.totalDegree ≤
      max left.numerator.totalDegree right.numerator.totalDegree := by
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by
      simp only [MvPolynomial.totalDegree_C, zero_add]
      exact le_max_right _ _)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by
      simp only [MvPolynomial.totalDegree_C, zero_add]
      exact le_max_left _ _)


theorem denominator_pivot_unit (left right : ClearedHistoryValue σ)
    (v w s : ℤ) (hs : s ≠ 0) (p : ℕ) (hp : p.Prime)
    (hL : ¬p ∣ left.denominator.natAbs) (hR : ¬p ∣ right.denominator.natAbs)
    (hS : ¬p ∣ s.natAbs) : ¬p ∣ (pivot left right v w s hs).denominator.natAbs := by
  simp only [pivot, Int.natAbs_mul, hp.dvd_mul, hL, hR, hS, or_self, not_false_eq_true]


theorem integer_value_cleared (F : ClearedHistoryValue σ) (x : σ → ℤ) (y : ℤ)
    (hy : F.eval (fun i => (x i : ℚ)) = y) :
    MvPolynomial.eval₂Hom (RingHom.id ℤ) x F.numerator = F.denominator * y := by
  have hden : (F.denominator : ℚ) ≠ 0 := Int.cast_ne_zero.mpr F.denominator_ne_zero
  have he : (MvPolynomial.eval₂Hom (RingHom.id ℤ) x F.numerator : ℚ) =
      MvPolynomial.eval₂ (Int.castRingHom ℚ) (fun i => (x i : ℚ)) F.numerator := by
    simpa [Int.castRingHom] using
      (MvPolynomial.map_eval₂Hom (RingHom.id ℤ) x (Int.castRingHom ℚ) F.numerator)
  apply Int.cast_injective (α := ℚ)
  rw [he, Int.cast_mul]
  have hh := (div_eq_iff hden).mp hy
  simpa only [mul_comm] using hh

theorem prime_coprime_integer_value (F : ClearedHistoryValue σ) (x : σ → ℤ)
    (p : ℕ) (hp : p.Prime) (hd : ¬p ∣ F.denominator.natAbs) (y : ℤ)
    (hy : F.eval (fun i => (x i : ℚ)) = y) :
    p.Coprime y.natAbs ↔ ¬p ∣ (MvPolynomial.eval₂Hom (RingHom.id ℤ) x F.numerator).natAbs := by
  rw [hp.coprime_iff_not_dvd, prime_dvd_cleared_iff p hp _ F.denominator y
    (F.integer_value_cleared x y hy) hd]

end ClearedHistoryValue

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ClearedHistoryBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann.ClearedHistoryValue

open scoped BigOperators Classical

variable {σ : Type*}

def Bounded (F : ClearedHistoryValue σ) (x : σ → ℝ) (H : ℝ) : Prop :=
  |MvPolynomial.eval₂ (Int.castRingHom ℝ) x F.numerator| ≤ H ∧ |(F.denominator : ℝ)| ≤ H

theorem bounded_variable (i : σ) (x : σ → ℝ) (H : ℝ) (hH : 1 ≤ H) (hx : |x i| ≤ H) :
    (ofVariable i).Bounded x H := by
  exact ⟨by simpa only [Bounded, ofVariable, MvPolynomial.eval₂_X] using hx,
    by simpa only [ofVariable, Int.cast_one, abs_one] using hH⟩

theorem bounded_constant (a : ℤ) (x : σ → ℝ) (H : ℝ) (hH : 1 ≤ H) (ha : |(a : ℝ)| ≤ H) :
    (constant a).Bounded x H := by
  exact ⟨by simpa only [constant, MvPolynomial.eval₂_C, Int.coe_castRingHom] using ha,
    by simpa only [constant, Int.cast_one, abs_one] using hH⟩

theorem bounded_prod {I : Type*} (S : Finset I) (f : I → ClearedHistoryValue σ)
    (x : σ → ℝ) (H : I → ℝ) (hf : ∀ i ∈ S, (f i).Bounded x (H i)) :
    (prod S f).Bounded x (∏ i ∈ S, H i) := by
  constructor
  · change |MvPolynomial.eval₂ (Int.castRingHom ℝ) x (∏ i ∈ S, (f i).numerator)| ≤ _
    change |(MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) (∏ i ∈ S, (f i).numerator)| ≤ _
    rw [map_prod, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => (hf i hi).1)
  · change |((∏ i ∈ S, (f i).denominator : ℤ) : ℝ)| ≤ _
    rw [Int.cast_prod, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => (hf i hi).2)


theorem bounded_pivot (left right : ClearedHistoryValue σ) (v w s : ℤ) (hs : s ≠ 0)
    (x : σ → ℝ) (HL HR : ℝ) (hL : left.Bounded x HL) (hR : right.Bounded x HR) :
    (pivot left right v w s hs).Bounded x
      ((|(v : ℝ)| + |(w : ℝ)| + |(s : ℝ)|) * HL * HR) := by
  have hHL : 0 ≤ HL := (abs_nonneg _).trans hL.2
  have hHR : 0 ≤ HR := (abs_nonneg _).trans hR.2
  have hprod : 0 ≤ HL * HR := mul_nonneg hHL hHR
  have hleft : |(v : ℝ) * (left.denominator : ℝ) *
      MvPolynomial.eval₂ (Int.castRingHom ℝ) x right.numerator| ≤ |(v : ℝ)| * HL * HR := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hL.2 (abs_nonneg _)) hR.1
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) hHL)
  have hright : |(w : ℝ) * (right.denominator : ℝ) *
      MvPolynomial.eval₂ (Int.castRingHom ℝ) x left.numerator| ≤ |(w : ℝ)| * HR * HL := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hR.2 (abs_nonneg _)) hL.1
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) hHR)
  constructor
  · change |MvPolynomial.eval₂ (Int.castRingHom ℝ) x
      (MvPolynomial.C (v * left.denominator) * right.numerator -
        MvPolynomial.C (w * right.denominator) * left.numerator)| ≤ _
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      Int.coe_castRingHom, Int.cast_mul]
    apply (abs_sub _ _).trans
    nlinarith [mul_nonneg (abs_nonneg (s : ℝ)) hprod]
  · change |((s * left.denominator * right.denominator : ℤ) : ℝ)| ≤ _
    rw [Int.cast_mul, Int.cast_mul, abs_mul, abs_mul]
    have hd := mul_le_mul (mul_le_mul_of_nonneg_left hL.2 (abs_nonneg (s : ℝ))) hR.2
      (abs_nonneg (right.denominator : ℝ)) (mul_nonneg (abs_nonneg (s : ℝ)) hHL)
    nlinarith [mul_nonneg (abs_nonneg (v : ℝ)) hprod,
      mul_nonneg (abs_nonneg (w : ℝ)) hprod]

theorem zero_variable_value_bound (F : ClearedHistoryValue σ) (i : σ) (x : σ → ℤ) (H : ℝ)
    (hF : F.Bounded (fun j => ((Function.update x i 0) j : ℝ)) H) :
    |((MvPolynomial.eval₂Hom (RingHom.id ℤ) x
      (zeroHistoryVariable i F.numerator) : ℤ) : ℝ)| ≤ H := by
  rw [zeroHistoryVariable_eval]
  have he := MvPolynomial.map_eval₂Hom (RingHom.id ℤ) (Function.update x i 0)
    (Int.castRingHom ℝ) F.numerator
  have he' : ((MvPolynomial.eval₂Hom (RingHom.id ℤ) (Function.update x i 0) F.numerator : ℤ) : ℝ) =
      MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun j => ((Function.update x i 0) j : ℝ)) F.numerator := by
    simpa [Int.castRingHom] using he
  rw [he']
  exact hF.1

end Ostmann.ClearedHistoryValue

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticSpectatorNode.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem ValidTransferNode.spectator_composite_reconstruction {State : Type*}
    {sys : TransferHistorySystem State} {σ : State} {s v w : ℤ} {P : ℕ}
    (h : ValidTransferNode sys σ s v w P) {q : ℕ} [Fact q.Prime]
    (u : (ZMod q)ˣ) (hs : (s : ZMod q) ≠ 0) :
    reconstructedEntry (s : ZMod q) (v : ZMod q) (w : ZMod q) u
      (sys.leftProduct σ : ZMod q) (sys.rightProduct σ : ZMod q) = (P : ZMod q) / u := by
  have hr : (v : ZMod q) * sys.rightProduct σ - (w : ZMod q) * sys.leftProduct σ =
      (s : ZMod q) * P := by
    have hz := congrArg (fun z : ℤ => (z : ZMod q)) h.relation
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hz
  unfold reconstructedEntry
  rw [hr]
  field_simp

theorem ValidTransferNode.spectator_composite_zero_iff {State : Type*}
    {sys : TransferHistorySystem State} {σ : State} {s v w : ℤ} {P : ℕ}
    (h : ValidTransferNode sys σ s v w P) {q : ℕ} [Fact q.Prime]
    (u : (ZMod q)ˣ) (hs : (s : ZMod q) ≠ 0) :
    reconstructedEntry (s : ZMod q) (v : ZMod q) (w : ZMod q) u
      (sys.leftProduct σ : ZMod q) (sys.rightProduct σ : ZMod q) = 0 ↔ q ∣ P := by
  rw [h.spectator_composite_reconstruction u hs, div_eq_zero_iff,
    or_iff_left (Units.ne_zero u), ZMod.natCast_eq_zero_iff]

theorem spectator_frequency_ne_zero {q : ℕ} [Fact q.Prime] (s : ℤ)
    (hs : s ≠ 0) (hsmall : s.natAbs < q) : (s : ZMod q) ≠ 0 := by
  intro hz
  have hd : q ∣ s.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd s q).mp hz)
  exact (not_le_of_gt hsmall) (Nat.le_of_dvd (Int.natAbs_pos.mpr hs) hd)

theorem ValidTransferNode.spectator_reconstruction {State : Type*}
    {sys : TransferHistorySystem State} {σ : State} {s v w : ℤ} {P : ℕ}
    (h : ValidTransferNode sys σ s v w P) {q : ℕ} [Fact q.Prime]
    (u p : ℕ) (hP : P = u * p) (hs : (s : ZMod q) ≠ 0) (hu : (u : ZMod q) ≠ 0) :
    reconstructedEntry (s : ZMod q) (v : ZMod q) (w : ZMod q) (u : ZMod q)
      (sys.leftProduct σ : ZMod q) (sys.rightProduct σ : ZMod q) = (p : ZMod q) := by
  have hr : (v : ZMod q) * sys.rightProduct σ - (w : ZMod q) * sys.leftProduct σ =
      (s : ZMod q) * (u * p) := by
    have hi := h.relation
    rw [hP] at hi
    have hz := congrArg (fun z : ℤ => (z : ZMod q)) hi
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] using hz
  unfold reconstructedEntry
  apply (div_eq_iff (mul_ne_zero hs hu)).mpr
  rw [hr]
  ring

theorem ValidTransferNode.spectator_zero_iff {State : Type*}
    {sys : TransferHistorySystem State} {σ : State} {s v w : ℤ} {P : ℕ}
    (h : ValidTransferNode sys σ s v w P) {q : ℕ} [Fact q.Prime]
    (u p : ℕ) (hP : P = u * p) (hs : (s : ZMod q) ≠ 0) (hu : (u : ZMod q) ≠ 0) :
    reconstructedEntry (s : ZMod q) (v : ZMod q) (w : ZMod q) (u : ZMod q)
      (sys.leftProduct σ : ZMod q) (sys.rightProduct σ : ZMod q) = 0 ↔ q ∣ p := by
  rw [h.spectator_reconstruction u p hP hs hu, ZMod.natCast_eq_zero_iff]

theorem spectator_child_argument {q : ℕ} [Fact q.Prime] (s : ℤ) (D H : ZMod q)
    (u p P : ℕ) (hP : P = u * p) :
    childArgument (s : ZMod q) D (u : ZMod q) H (p : ZMod q) =
      (s : ZMod q) / (D * (P : ZMod q) * H) := by
  rw [hP, Nat.cast_mul]
  unfold childArgument
  congr 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticHistoryLines.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def historyLine {σ : Type*} (steps : List (PolynomialReversal σ))
    (v w : MvPolynomial σ ℤ) : PolynomialGiantLine σ :=
  (polynomialAncestorRows steps).numeratorLine v w

theorem historyLine_degree {σ : Type*} (steps : List (PolynomialReversal σ))
    (v w : MvPolynomial σ ℤ) (k d : ℕ) (hlen : steps.length ≤ k)
    (hs : ∀ s ∈ steps, s.v.totalDegree ≤ d ∧ s.w.totalDegree ≤ d ∧ s.u.totalDegree ≤ d)
    (hv : v.totalDegree ≤ d) (hw : w.totalDegree ≤ d) :
    (historyLine steps v w).a.totalDegree ≤ (k + 1) * d ∧
      (historyLine steps v w).b.totalDegree ≤ (k + 1) * d := by
  have h := PolynomialGiantRows.numeratorLine_degree_le (polynomialAncestorRows steps)
    v w (steps.length * d) d (polynomialAncestorRows_degree steps d hs) hv hw
  have hn : steps.length * d + d ≤ (k + 1) * d := by nlinarith
  exact ⟨h.1.trans hn, h.2.trans hn⟩

theorem historyLine_value {σ : Type*} (steps : List (PolynomialReversal σ))
    (v w : MvPolynomial σ ℤ) (φ : MvPolynomial σ ℤ →+* ℝ)
    (k : ℕ) (U : ℝ) (hU : 1 ≤ U) (hlen : steps.length ≤ k)
    (hs : ∀ s ∈ steps, |φ s.v| ≤ U ∧ |φ s.w| ≤ U ∧ |φ s.u| ≤ U)
    (hv : |φ v| ≤ U) (hw : |φ w| ≤ U) :
    |φ (historyLine steps v w).a| ≤ (2 * U) ^ (k + 1) ∧
      |φ (historyLine steps v w).b| ≤ (2 * U) ^ (k + 1) := by
  have hU0 : 0 ≤ U := by linarith
  have h := PolynomialGiantRows.numeratorLine_value_le (polynomialAncestorRows steps)
    v w φ ((2 * U) ^ steps.length) U hU0 (polynomialAncestorRows_value steps φ U hU0 hs) hv hw
  have hp : 2 * U * (2 * U) ^ steps.length ≤ (2 * U) ^ (k + 1) := by
    calc
      _ = (2 * U) ^ (steps.length + 1) := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr; linarith
  exact ⟨h.1.trans hp, h.2.trans hp⟩

theorem historyLine_vars_subset {σ : Type*} [DecidableEq σ]
    (steps : List (PolynomialReversal σ)) (v w : MvPolynomial σ ℤ) (S : Finset σ)
    (hs : ∀ s ∈ steps, s.v.vars ⊆ S ∧ s.w.vars ⊆ S ∧ s.u.vars ⊆ S)
    (hv : v.vars ⊆ S) (hw : w.vars ⊆ S) :
    (historyLine steps v w).a.vars ⊆ S ∧ (historyLine steps v w).b.vars ⊆ S :=
  PolynomialGiantRows.numeratorLine_vars_subset _ v w S
    (polynomialAncestorRows_usesOnly steps S hs) hv hw

theorem historyLine_denominator_ne_zero {σ K : Type*} [Field K]
    (steps : List (PolynomialReversal σ)) (v w : MvPolynomial σ ℤ)
    (φ : MvPolynomial σ ℤ →+* K) (hs : ∀ s ∈ steps, φ s.u ≠ 0) :
    φ (historyLine steps v w).denominator ≠ 0 :=
  polynomialAncestorRows_denominator_ne_zero steps φ hs

theorem historyLine_nonzero {σ K : Type*} [Field K]
    (steps : List (PolynomialReversal σ)) (v w : MvPolynomial σ ℤ)
    (φ : MvPolynomial σ ℤ →+* K)
    (hs : ∀ s ∈ steps, φ s.v ≠ 0 ∧ φ s.w ≠ 0 ∧ φ s.u ≠ 0)
    (hv : φ v ≠ 0) (hw : φ w ≠ 0) :
    φ (historyLine steps v w).a ≠ 0 ∨ φ (historyLine steps v w).b ≠ 0 := by
  have hn := polynomialAncestorRows_numeratorLine_nonzero steps φ hs v w hv hw
  have hd := historyLine_denominator_ne_zero steps v w φ (fun s hs' => (hs s hs').2.2)
  have hz := (historyLine steps v w).normalized_zero_iff φ hd
  exact hn.imp (fun h h₀ => h (hz.1.mpr h₀)) (fun h h₀ => h (hz.2.mpr h₀))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticLineIntegration.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def internalLineScalar (external : Bool) (p : ℕ) : ℝ :=
  ((if external then p else p - 1 : ℕ) : ℝ)⁻¹

theorem internalLineScalar_nonneg (external : Bool) (p : ℕ) :
    0 ≤ internalLineScalar external p := by
  unfold internalLineScalar
  positivity

theorem internalLineScalar_le_one (external : Bool) (p : ℕ) :
    internalLineScalar external p ≤ 1 := by
  let n : ℕ := if external then p else p - 1
  change (n : ℝ)⁻¹ ≤ 1
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)

noncomputable def internalLineFlagWeight {J : Type*} (external : Bool) (p : ℕ)
    (flags : Bool ⊕ J → Bool) : ℝ :=
  if lineFeasibleFlags external flags then internalLineScalar external p else 0

theorem internalLineFlagWeight_nonneg {J : Type*} (external : Bool) (p : ℕ)
    (flags : Bool ⊕ J → Bool) : 0 ≤ internalLineFlagWeight external p flags := by
  unfold internalLineFlagWeight
  split_ifs
  · exact internalLineScalar_nonneg external p
  · rfl

theorem internalLineFlagWeight_le_one {J : Type*} (external : Bool) (p : ℕ)
    (flags : Bool ⊕ J → Bool) : internalLineFlagWeight external p flags ≤ 1 := by
  unfold internalLineFlagWeight
  split_ifs
  · exact internalLineScalar_le_one external p
  · norm_num

noncomputable def internalLineProbability {J : Type*} {p : ℕ} [Fact p.Prime]
    (external : Bool) (a b : J → ZMod p) : ℝ :=
  if external then
    (Fintype.card {z : ZMod p × (ZMod p)ˣ // ∀ j, a j * z.1 + b j * z.2 = 0} : ℝ) /
      Fintype.card (ZMod p × (ZMod p)ˣ)
  else
    (Fintype.card {z : (ZMod p)ˣ × (ZMod p)ˣ // ∀ j, a j * z.1 + b j * z.2 = 0} : ℝ) /
      Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ)

theorem internalLineProbability_nonneg {J : Type*} {p : ℕ} [Fact p.Prime]
    (external : Bool) (a b : J → ZMod p) : 0 ≤ internalLineProbability external a b := by
  unfold internalLineProbability
  split_ifs <;> positivity

theorem external_lineSystem_integral_eq_flags {σ J : Type*} {p : ℕ} [Fact p.Prime]
    (L : J → PolynomialGiantLine σ) (i : J) (φ : MvPolynomial σ ℤ →+* ZMod p)
    (hd : ∀ j, φ (L j).denominator ≠ 0)
    (hrow : ((L i).normalized φ).1 ≠ 0 ∨ ((L i).normalized φ).2 ≠ 0) :
    (Fintype.card {z : ZMod p × (ZMod p)ˣ //
      ∀ j, ((L j).normalized φ).1 * z.1 + ((L j).normalized φ).2 * z.2 = 0} : ℝ) /
      Fintype.card (ZMod p × (ZMod p)ˣ) =
      internalLineFlagWeight true p
        (fun s => arithmeticTestFlag (φ (lineTestPolynomials L i s) = 0)) := by
  rw [external_lineSystem_probability _ _ i hrow]
  unfold internalLineFlagWeight
  rw [external_polynomialLine_flags_iff L i φ hd]
  rfl

theorem unit_lineSystem_integral_eq_flags {σ J : Type*} {p : ℕ} [Fact p.Prime]
    (L : J → PolynomialGiantLine σ) (i : J) (φ : MvPolynomial σ ℤ →+* ZMod p)
    (hd : ∀ j, φ (L j).denominator ≠ 0)
    (hrow : ((L i).normalized φ).1 ≠ 0 ∨ ((L i).normalized φ).2 ≠ 0) :
    (Fintype.card {z : (ZMod p)ˣ × (ZMod p)ˣ //
      ∀ j, ((L j).normalized φ).1 * z.1 + ((L j).normalized φ).2 * z.2 = 0} : ℝ) /
      Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) =
      internalLineFlagWeight false p
        (fun s => arithmeticTestFlag (φ (lineTestPolynomials L i s) = 0)) := by
  rw [unit_lineSystem_probability _ _ i hrow]
  unfold internalLineFlagWeight
  rw [unit_polynomialLine_flags_iff L i φ hd]
  have hc : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  simp only [internalLineScalar, Bool.false_eq_true, ite_false, hc]

theorem internalLineProbability_eq_flags {σ J : Type*} {p : ℕ} [Fact p.Prime]
    (external : Bool) (L : J → PolynomialGiantLine σ) (i : J)
    (φ : MvPolynomial σ ℤ →+* ZMod p) (hd : ∀ j, φ (L j).denominator ≠ 0)
    (hrow : ((L i).normalized φ).1 ≠ 0 ∨ ((L i).normalized φ).2 ≠ 0) :
    internalLineProbability external (fun j => ((L j).normalized φ).1)
      (fun j => ((L j).normalized φ).2) =
      internalLineFlagWeight external p
        (fun s => arithmeticTestFlag (φ (lineTestPolynomials L i s) = 0)) := by
  cases external
  · exact unit_lineSystem_integral_eq_flags L i φ hd hrow
  · exact external_lineSystem_integral_eq_flags L i φ hd hrow

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticLineComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def integerLineReduction {A : Type*} {n : ℕ} (value : A → ℤ)
    (x : Fin n → A) (p : ℕ) : MvPolynomial (Fin n) ℤ →+* ZMod p :=
  MvPolynomial.eval₂Hom (Int.castRingHom (ZMod p)) (fun j => (value (x j) : ZMod p))

noncomputable def sampledLineProbability {A J : Type*} {n : ℕ} (value : A → ℤ)
    (L : J → PolynomialGiantLine (Fin n)) (external : Bool)
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) (x : Fin n → A) (p : P) : ℝ :=
  let _ : Fact p.val.Prime := ⟨hprime p p.property⟩
  internalLineProbability external (fun j => ((L j).normalized (integerLineReduction value x p)).1)
    (fun j => ((L j).normalized (integerLineReduction value x p)).2)

theorem sampledLineProbability_eq_flagWeight {A J : Type*} {n : ℕ} (value : A → ℤ)
    (L : J → PolynomialGiantLine (Fin n)) (i : J) (external : Bool)
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) (x : Fin n → A) (p : P)
    (hd : ∀ j, integerLineReduction value x p (L j).denominator ≠ 0)
    (hrow : integerLineReduction value x p (L i).a ≠ 0 ∨
      integerLineReduction value x p (L i).b ≠ 0) :
    sampledLineProbability value L external P hprime x p =
      internalLineFlagWeight external p (fun s => arithmeticTestFlag
        (p.val ∣ (integerTestValue value (lineTestPolynomials L i s) x).natAbs)) := by
  let _ : Fact p.val.Prime := ⟨hprime p p.property⟩
  have hr : ((L i).normalized (integerLineReduction value x p)).1 ≠ 0 ∨
      ((L i).normalized (integerLineReduction value x p)).2 ≠ 0 := by
    have hz := (L i).normalized_zero_iff (integerLineReduction value x p) (hd i)
    exact hrow.imp (fun h h₀ => h (hz.1.mp h₀)) (fun h h₀ => h (hz.2.mp h₀))
  unfold sampledLineProbability
  rw [internalLineProbability_eq_flags external L i _ hd hr]
  change internalLineFlagWeight external p (fun s => arithmeticTestFlag
    (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod p.val))
      (fun j => (value (x j) : ZMod p.val)) (lineTestPolynomials L i s) = 0)) = _
  rw [line_divisibility_flags_eq value L i x p.val]


theorem integer_line_flag_comparison_le {A J : Type*} [Fintype A] [Fintype J]
    {n : ℕ} (value : A → ℤ) (hinj : Function.Injective value)
    (L : J → PolynomialGiantLine (Fin n)) (i : J) (external : Bool)
    (μ : Fin n → A → ℝ) (hμ : ∀ j a, 0 ≤ μ j a)
    (hmass : ∀ j, ∑ a, μ j a = 1)
    (α : ℝ) (hα : 0 ≤ α) (hmax : ∀ j a, μ j a ≤ α)
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (ν : ℕ → ℝ) (hν : ∀ p ∈ P, 0 ≤ ν p) (hνmass : ∑ p ∈ P, ν p = 1)
    (β V H : ℝ) (hβ : 0 ≤ β) (hV : 0 < V) (hH : 1 ≤ H)
    (hνmax : ∀ p ∈ P, ν p ≤ β) (hsize : ∀ p ∈ P, V ≤ Real.log (p : ℝ))
    (hvalue : ∀ s x, |(integerTestValue value (lineTestPolynomials L i s) x : ℝ)| ≤ H)
    (F : (Fin n → A) → ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ x p, ‖F x p‖ ≤ B) :
    ‖∑ x, ∑ p ∈ P, ((productPrior μ x * ν p : ℝ) : ℂ) * F x p *
      ((internalLineFlagWeight external p (fun s => arithmeticTestFlag
          (p ∣ (integerTestValue value (lineTestPolynomials L i s) x).natAbs)) : ℂ) -
        (internalLineFlagWeight external p
          (fun s => arithmeticTestFlag (lineTestPolynomials L i s = 0)) : ℂ))‖ ≤
      2 * B * ∑ s, (((lineTestPolynomials L i s).totalDegree : ℝ) * α +
        (Real.log H / V) * β) := by
  let Ψ : (Fin n → A) → ℕ → (Bool ⊕ J → Bool) → ℂ :=
    fun x p flags => F x p * (internalLineFlagWeight external p flags : ℂ)
  have hΨ (x : Fin n → A) (p : ℕ) (flags : Bool ⊕ J → Bool) : ‖Ψ x p flags‖ ≤ B := by
    dsimp only [Ψ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (internalLineFlagWeight_nonneg external p flags)]
    calc
      _ ≤ ‖F x p‖ * 1 := mul_le_mul_of_nonneg_left
        (internalLineFlagWeight_le_one external p flags) (norm_nonneg _)
      _ ≤ B := by simpa using hF x p
  have h := integer_polynomial_symbolic_comparison_le value hinj (lineTestPolynomials L i)
    μ hμ hmass α hα hmax P hprime ν hν hνmass β V H hβ hV hH hνmax hsize hvalue
    Ψ B hB hΨ
  simpa only [Ψ, mul_sub, mul_assoc] using h


theorem sampled_line_probability_comparison_le {A J : Type*} [Fintype A] [Fintype J]
    {n : ℕ} (value : A → ℤ) (hinj : Function.Injective value)
    (L : J → PolynomialGiantLine (Fin n)) (i : J) (external : Bool)
    (μ : Fin n → A → ℝ) (hμ : ∀ j a, 0 ≤ μ j a)
    (hmass : ∀ j, ∑ a, μ j a = 1)
    (α : ℝ) (hα : 0 ≤ α) (hmax : ∀ j a, μ j a ≤ α)
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (ν : ℕ → ℝ) (hν : ∀ p ∈ P, 0 ≤ ν p) (hνmass : ∑ p ∈ P, ν p = 1)
    (β V H : ℝ) (hβ : 0 ≤ β) (hV : 0 < V) (hH : 1 ≤ H)
    (hνmax : ∀ p ∈ P, ν p ≤ β) (hsize : ∀ p ∈ P, V ≤ Real.log (p : ℝ))
    (hvalue : ∀ s x, |(integerTestValue value (lineTestPolynomials L i s) x : ℝ)| ≤ H)
    (hd : ∀ (x : Fin n → A) (p : P) j, integerLineReduction value x p (L j).denominator ≠ 0)
    (hrow : ∀ (x : Fin n → A) (p : P),
      integerLineReduction value x p (L i).a ≠ 0 ∨
      integerLineReduction value x p (L i).b ≠ 0)
    (F : (Fin n → A) → ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ x p, ‖F x p‖ ≤ B) :
    ‖∑ x, ∑ p : P, ((productPrior μ x * ν p : ℝ) : ℂ) * F x p *
      ((sampledLineProbability value L external P hprime x p : ℂ) -
        (internalLineFlagWeight external p
          (fun s => arithmeticTestFlag (lineTestPolynomials L i s = 0)) : ℂ))‖ ≤
      2 * B * ∑ s, (((lineTestPolynomials L i s).totalDegree : ℝ) * α +
        (Real.log H / V) * β) := by
  have heq (x : Fin n → A) (p : P) :=
    sampledLineProbability_eq_flagWeight value L i external P hprime x p (hd x p) (hrow x p)
  simp_rw [heq]
  let term := fun x p => ((productPrior μ x * ν p : ℝ) : ℂ) * F x p *
    ((internalLineFlagWeight external p (fun s => arithmeticTestFlag
      (p ∣ (integerTestValue value (lineTestPolynomials L i s) x).natAbs)) : ℂ) -
        (internalLineFlagWeight external p
          (fun s => arithmeticTestFlag (lineTestPolynomials L i s = 0)) : ℂ))
  change ‖∑ x, ∑ p : P, term x p‖ ≤ _
  have hs : (∑ x, ∑ p : P, term x p) = ∑ x, ∑ p ∈ P, term x p := by
    apply Finset.sum_congr rfl
    intro x _
    exact (Finset.sum_subtype P (fun _ => Iff.rfl) (term x)).symm
  rw [hs]
  exact integer_line_flag_comparison_le value hinj L i external μ hμ hmass α hα hmax
    P hprime ν hν hνmass β V H hβ hV hH hνmax hsize hvalue F B hB hF

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/JointSampledComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem joint_sampled_polynomial_comparison_le {A I : Type*}
    [Fintype A] [Nonempty A] [Fintype I] {n : ℕ}
    (value : A → ℤ) (hinj : Function.Injective value)
    (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (F : I → MvPolynomial (Fin (n + 1)) ℤ) (coordinate : I → Fin (n + 1))
    (habsent : ∀ i, coordinate i ∉ (F i).vars)
    (μ : Fin (n + 1) → A → ℝ) (hμ : ∀ j a, 0 ≤ μ j a)
    (hmass : ∀ j, ∑ a, μ j a = 1)
    (α β V H : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hV : 0 < V) (hH : 1 ≤ H)
    (hmax : ∀ j a, μ j a ≤ α) (hpmax : ∀ i a, μ (coordinate i) a ≤ β)
    (hsize : ∀ i a, μ (coordinate i) a ≠ 0 → V ≤ Real.log (prime a : ℝ))
    (hvalue : ∀ i x, |(integerTestValue value (F i) x : ℝ)| ≤ H)
    (Ψ : (Fin (n + 1) → A) → (I → Bool) → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hΨ : ∀ x flags, ‖Ψ x flags‖ ≤ B) :
    ‖∑ x, (productPrior μ x : ℂ) *
      (Ψ x (fun i => arithmeticTestFlag
        (prime (x (coordinate i)) ∣ (integerTestValue value (F i) x).natAbs)) -
       Ψ x (fun i => arithmeticTestFlag (F i = 0)))‖ ≤
      2 * B * ∑ i, (((F i).totalDegree : ℝ) * α + (Real.log H / V) * β) := by
  let bad := fun i x => F i ≠ 0 ∧ prime (x (coordinate i)) ∣ (integerTestValue value (F i) x).natAbs
  have hprob (i : I) : (∑ x, productPrior μ x * if bad i x then (1 : ℝ) else 0) ≤
      ((F i).totalDegree : ℝ) * α + (Real.log H / V) * β := by
    by_cases hi : F i = 0
    · simp only [bad, hi, ne_eq, not_true_eq_false, false_and, ite_false, mul_zero,
        Finset.sum_const_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hα)
        (mul_nonneg (div_nonneg (Real.log_nonneg hH) hV.le) hβ)
    · simp only [bad, hi, ne_eq, not_false_eq_true, true_and]
      exact sampled_coordinate_prime_coincidence_le value hinj prime hpInj hprime (F i) hi
        (coordinate i) (habsent i) μ hμ hmass α β V H hα hβ hV hH hmax (hpmax i) (hsize i) (hvalue i)
  have heq (x : Fin (n + 1) → A) (hx : ∀ i, ¬bad i x) :
      (fun i => arithmeticTestFlag
        (prime (x (coordinate i)) ∣ (integerTestValue value (F i) x).natAbs)) =
      (fun i => arithmeticTestFlag (F i = 0)) := by
    funext i
    by_cases hi : F i = 0
    · simp [hi, integerTestValue]
    · have hnd : ¬prime (x (coordinate i)) ∣ (integerTestValue value (F i) x).natAbs :=
        fun h => hx i ⟨hi, h⟩
      simp [hi, hnd]
  have h := @weighted_flag_comparison_le (Fin (n + 1) → A) I inferInstance inferInstance
    (productPrior μ) (productPrior_nonneg μ hμ)
    (fun x i => arithmeticTestFlag
      (prime (x (coordinate i)) ∣ (integerTestValue value (F i) x).natAbs))
    (fun _ i => arithmeticTestFlag (F i = 0)) bad (fun _ _ => inferInstance)
    heq Ψ B hB hΨ
  exact h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hprob i) (by positivity))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/PrimeIntervalVariation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped BigOperators

theorem reciprocalPrimeInterval_add (q a : ℕ) (u v w : ℝ) (huv : u ≤ v) (hvw : v ≤ w) :
    reciprocalPrimeInterval q a u v + reciprocalPrimeInterval q a v w =
      reciprocalPrimeInterval q a u w := by
  exact Finset.sum_Ioc_consecutive _ (Nat.floor_le_floor huv) (Nat.floor_le_floor hvw)

theorem primeLogDensity_integral_add (φ χ β u v w : ℝ) (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) :
    (∫ y in Set.Ioc u v, primeLogDensity φ χ β y) +
      (∫ y in Set.Ioc v w, primeLogDensity φ χ β y) =
        ∫ y in Set.Ioc u w, primeLogDensity φ χ β y := by
  rw [← intervalIntegral.integral_of_le huv, ← intervalIntegral.integral_of_le hvw,
    ← intervalIntegral.integral_of_le (huv.trans hvw)]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((continuousOn_primeLogDensity φ χ β hu).intervalIntegrable_of_Icc huv)
    ((continuousOn_primeLogDensity φ χ β (hu.trans_le huv)).intervalIntegrable_of_Icc hvw)


noncomputable def selectedPrimeLogDensity (P : PublishedProgressionInput) (Q q a : ℕ) : ℝ → ℝ :=
  primeLogDensity (Nat.totient q)
    (pageCoefficient (pageAtModulus q (selectedPageZero P Q)) a)
    (pageBeta (pageAtModulus q (selectedPageZero P Q)))


theorem PublishedProgressionInput.weighted_prime_interval_variation
    (P : PublishedProgressionInput) {Q q a : ℕ}
    (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (s : ℕ → ℝ) (hs : Monotone s) (hs0 : 1 ≤ s 0) (N : ℕ) (hshort : s N ≤ s 0 + 1)
    (w : ℕ → ℂ) :
    ‖∑ j ∈ Finset.range N, w j *
      ((reciprocalPrimeInterval q a (Real.exp (s j)) (Real.exp (s (j + 1))) -
        ∫ y in Set.Ioc (s j) (s (j + 1)), selectedPrimeLogDensity P Q q a y : ℝ) : ℂ)‖ ≤
      discreteVariation w N *
        (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt (s 0)) +
          Real.exp (-P.kappa * s 0 / Real.log (4 * (Q : ℝ)))) := by
  let E : ℝ → ℝ := fun t => reciprocalPrimeInterval q a (Real.exp (s 0)) (Real.exp t) -
    ∫ y in Set.Ioc (s 0) t, selectedPrimeLogDensity P Q q a y
  have hzero : E (s 0) = 0 := by simp [E, reciprocalPrimeInterval]
  have hstep (j : ℕ) :
      reciprocalPrimeInterval q a (Real.exp (s j)) (Real.exp (s (j + 1))) -
        (∫ y in Set.Ioc (s j) (s (j + 1)), selectedPrimeLogDensity P Q q a y) =
          E (s (j + 1)) - E (s j) := by
    have hp := reciprocalPrimeInterval_add q a (Real.exp (s 0)) (Real.exp (s j))
      (Real.exp (s (j + 1))) (Real.exp_le_exp.mpr (hs (Nat.zero_le _)))
      (Real.exp_le_exp.mpr (hs (Nat.le_succ _)))
    have hi := primeLogDensity_integral_add (Nat.totient q)
      (pageCoefficient (pageAtModulus q (selectedPageZero P Q)) a)
      (pageBeta (pageAtModulus q (selectedPageZero P Q))) (s 0) (s j) (s (j + 1))
      (by linarith) (hs (Nat.zero_le _)) (hs (Nat.le_succ _))
    change (∫ y in Set.Ioc (s 0) (s j), selectedPrimeLogDensity P Q q a y) +
      (∫ y in Set.Ioc (s j) (s (j + 1)), selectedPrimeLogDensity P Q q a y) =
        (∫ y in Set.Ioc (s 0) (s (j + 1)), selectedPrimeLogDensity P Q q a y) at hi
    dsimp only [E]
    linarith
  have hprefix (k : ℕ) (hk : k ≤ N) :
      ‖∑ j ∈ Finset.range k, ((E (s (j + 1)) - E (s j) : ℝ) : ℂ)‖ ≤
        18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt (s 0)) +
          Real.exp (-P.kappa * s 0 / Real.log (4 * (Q : ℝ))) := by
    rw [← Complex.ofReal_sum, Finset.sum_range_sub (fun j => E (s j)), hzero, sub_zero,
      Complex.norm_real, Real.norm_eq_abs]
    exact P.uniform_log_interval hQ hq hqQ ha hs0 (hs (Nat.zero_le k))
      ((hs hk).trans hshort)
  simp_rw [hstep]
  exact weighted_sum_le_variation w _ N _ hprefix

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SimultaneousSquares.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem unitsMap_eq_iff_modEq {q Q : ℕ} [NeZero Q] (h : q ∣ Q)
    (x y : (ZMod Q)ˣ) :
    ZMod.unitsMap h x = ZMod.unitsMap h y ↔
      Nat.ModEq q (x : ZMod Q).val (y : ZMod Q).val := by
  rw [← Units.val_inj]
  change ZMod.castHom h (ZMod q) (x : ZMod Q) =
    ZMod.castHom h (ZMod q) (y : ZMod Q) ↔ _
  nth_rw 1 [← ZMod.natCast_zmod_val (x : ZMod Q), ← ZMod.natCast_zmod_val (y : ZMod Q)]
  simp only [map_natCast, ZMod.natCast_eq_natCast_iff]

theorem lcm_units_ext {a b : ℕ} [NeZero (a.lcm b)] (x y : (ZMod (a.lcm b))ˣ)
    (ha : ZMod.unitsMap (Nat.dvd_lcm_left a b) x = ZMod.unitsMap (Nat.dvd_lcm_left a b) y)
    (hb : ZMod.unitsMap (Nat.dvd_lcm_right a b) x = ZMod.unitsMap (Nat.dvd_lcm_right a b) y) :
    x = y := by
  have hma := (unitsMap_eq_iff_modEq (Nat.dvd_lcm_left a b) x y).mp ha
  have hmb := (unitsMap_eq_iff_modEq (Nat.dvd_lcm_right a b) x y).mp hb
  have hm := Nat.mod_lcm hma hmb
  apply Units.ext
  simpa only [ZMod.natCast_zmod_val] using
    (ZMod.natCast_eq_natCast_iff (x : ZMod (a.lcm b)).val
      (y : ZMod (a.lcm b)).val (a.lcm b)).mpr hm

theorem simultaneous_square_probability_le {a b : ℕ} [NeZero a] [NeZero b]
    [NeZero (a.lcm b)] (A : (ZMod a)ˣ) (B : (ZMod b)ˣ) :
    (Fintype.card (ZMod (a.lcm b))ˣ : ℝ)⁻¹ *
        (∑ x : (ZMod (a.lcm b))ˣ,
          if (ZMod.unitsMap (Nat.dvd_lcm_left a b) x) ^ 2 = A ∧
            (ZMod.unitsMap (Nat.dvd_lcm_right a b) x) ^ 2 = B then (1 : ℝ) else 0) ≤
      2 * ((a.lcm b).divisors.card : ℝ) ^ 2 / (a.lcm b) := by
  let P := fun x : (ZMod (a.lcm b))ˣ =>
    (ZMod.unitsMap (Nat.dvd_lcm_left a b) x) ^ 2 = A ∧
      (ZMod.unitsMap (Nat.dvd_lcm_right a b) x) ^ 2 = B
  by_cases hex : ∃ r, P r
  · obtain ⟨r, hr⟩ := hex
    have heq (x : (ZMod (a.lcm b))ˣ) : P x ↔ x ^ 2 = r ^ 2 := by
      constructor
      · intro hx
        apply lcm_units_ext
        · simp only [map_pow]
          exact hx.1.trans hr.1.symm
        · simp only [map_pow]
          exact hx.2.trans hr.2.symm
      · intro hx
        constructor
        · have ht := congrArg (ZMod.unitsMap (Nat.dvd_lcm_left a b)) hx
          rw [map_pow, map_pow] at ht
          exact ht.trans hr.1
        · have ht := congrArg (ZMod.unitsMap (Nat.dvd_lcm_right a b)) hx
          rw [map_pow, map_pow] at ht
          exact ht.trans hr.2
    change (Fintype.card (ZMod (a.lcm b))ˣ : ℝ)⁻¹ * (∑ x, if P x then 1 else 0) ≤ _
    simp_rw [heq]
    have hs : (∑ x : (ZMod (a.lcm b))ˣ, if x ^ 2 = r ^ 2 then (1 : ℝ) else 0) =
        (Nat.card {x : (ZMod (a.lcm b))ˣ // x ^ 2 = r ^ 2} : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hs, mul_comm, ← div_eq_mul_inv]
    exact unit_square_probability_le (a.lcm b) (r ^ 2)
  · have hn : ∀ x, ¬P x := by simpa only [not_exists] using hex
    change (Fintype.card (ZMod (a.lcm b))ˣ : ℝ)⁻¹ * (∑ x, if P x then 1 else 0) ≤ _
    simp only [hn, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    positivity


theorem reduced_simultaneous_square_probability_le {a b Q : ℕ}
    [NeZero a] [NeZero b] [NeZero Q]
    (ha : a ∣ Q) (hb : b ∣ Q) (A : (ZMod a)ˣ) (B : (ZMod b)ˣ) :
    (Fintype.card (ZMod Q)ˣ : ℝ)⁻¹ *
        (∑ x : (ZMod Q)ˣ,
          if (ZMod.unitsMap ha x) ^ 2 = A ∧ (ZMod.unitsMap hb x) ^ 2 = B then (1 : ℝ) else 0) ≤
      2 * ((a.lcm b).divisors.card : ℝ) ^ 2 / (a.lcm b) := by
  let _ : NeZero (a.lcm b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  have hL : a.lcm b ∣ Q := Nat.lcm_dvd ha hb
  have hleft (x : (ZMod Q)ˣ) : ZMod.unitsMap (Nat.dvd_lcm_left a b) (ZMod.unitsMap hL x) =
      ZMod.unitsMap ha x := DFunLike.congr_fun (ZMod.unitsMap_comp (Nat.dvd_lcm_left a b) hL) x
  have hright (x : (ZMod Q)ˣ) : ZMod.unitsMap (Nat.dvd_lcm_right a b) (ZMod.unitsMap hL x) =
      ZMod.unitsMap hb x := DFunLike.congr_fun (ZMod.unitsMap_comp (Nat.dvd_lcm_right a b) hL) x
  have heq := unit_reduction_average hL (fun x =>
    if (ZMod.unitsMap (Nat.dvd_lcm_left a b) x) ^ 2 = A ∧
      (ZMod.unitsMap (Nat.dvd_lcm_right a b) x) ^ 2 = B then (1 : ℝ) else 0)
  simp only [hleft, hright] at heq
  exact heq.trans_le (simultaneous_square_probability_le A B)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SplitSquareSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem split_relation_gcd_eq {s v w x y : ℕ}
    (hx : x.Coprime s) (hy : y.Coprime s)
    (h : Nat.ModEq s (v * x) (w * y)) : v.gcd s = w.gcd s := by
  simpa only [hx.gcd_mul_right_cancel, hy.gcd_mul_right_cancel] using h.gcd_eq

theorem split_relation_common_gcd {s v w x y : ℕ}
    (hx : x.Coprime s) (hy : y.Coprime s)
    (h : Nat.ModEq s (v * x) (w * y)) : (v.gcd w).gcd s = v.gcd s := by
  rw [Nat.gcd_assoc, ← split_relation_gcd_eq hx hy h, ← Nat.gcd_assoc, Nat.gcd_self]

theorem split_relation_divide_gcd {s v w x y : ℕ} (hs : s ≠ 0)
    (hgcd : v.gcd s = w.gcd s) :
    Nat.ModEq s (v * x) (w * y) ↔
      Nat.ModEq (s / v.gcd s) ((v / v.gcd s) * x) ((w / v.gcd s) * y) := by
  have hd : v.gcd s ≠ 0 := Nat.gcd_ne_zero_right hs
  have hdv : v.gcd s ∣ v := Nat.gcd_dvd_left v s
  have hdw : v.gcd s ∣ w := hgcd ▸ Nat.gcd_dvd_left w s
  have hds : v.gcd s ∣ s := Nat.gcd_dvd_right v s
  simpa only [← Nat.mul_assoc, Nat.mul_div_cancel' hds,
    Nat.mul_div_cancel' hdv, Nat.mul_div_cancel' hdw] using
    (Nat.ModEq.mul_left_cancel_iff' (a := (v / v.gcd s) * x)
      (b := (w / v.gcd s) * y) (m := s / v.gcd s) hd)

theorem reduced_split_coefficients_coprime {s v w : ℕ} (hs : s ≠ 0)
    (hgcd : v.gcd s = w.gcd s) :
    (v / v.gcd s).Coprime (s / v.gcd s) ∧
      (w / v.gcd s).Coprime (s / v.gcd s) := by
  have hv := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right v (Nat.pos_of_ne_zero hs))
  have hw := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right w (Nat.pos_of_ne_zero hs))
  exact ⟨hv, hgcd ▸ hw⟩

theorem unit_coefficient_equation_iff {s : ℕ} [NeZero s]
    (v w : ℕ) (x y : (ZMod s)ˣ) :
    (v : ZMod s) * x = (w : ZMod s) * y ↔
      Nat.ModEq s (v * (x : ZMod s).val) (w * (y : ZMod s).val) := by
  simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using
    ZMod.natCast_eq_natCast_iff (v * (x : ZMod s).val) (w * (y : ZMod s).val) s

theorem unit_coefficient_gcd_eq {s : ℕ} [NeZero s]
    (v w : ℕ) (x y : (ZMod s)ˣ)
    (h : (v : ZMod s) * x = (w : ZMod s) * y) : v.gcd s = w.gcd s :=
  split_relation_gcd_eq (ZMod.val_coe_unit_coprime x) (ZMod.val_coe_unit_coprime y)
    ((unit_coefficient_equation_iff v w x y).mp h)

theorem unit_coefficient_reduce {s : ℕ} [NeZero s]
    (v w : ℕ) (hgcd : v.gcd s = w.gcd s) (x y : (ZMod s)ˣ) :
    (v : ZMod s) * x = (w : ZMod s) * y ↔
      (v / v.gcd s : ZMod (s / v.gcd s)) *
          ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right v s)) x =
        (w / v.gcd s : ZMod (s / v.gcd s)) *
          ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right v s)) y := by
  rw [unit_coefficient_equation_iff,
    split_relation_divide_gcd (NeZero.ne s) hgcd]
  have hcast (u : (ZMod s)ˣ) :
      (ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right v s)) u :
          ZMod (s / v.gcd s)) = ((u : ZMod s).val : ZMod (s / v.gcd s)) := by
    change ZMod.castHom (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right v s)) _ (u : ZMod s) = _
    nth_rw 1 [← ZMod.natCast_zmod_val (u : ZMod s)]
    exact map_natCast _ _
  rw [hcast, hcast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).symm.trans (by simp only [Nat.cast_mul])


theorem split_relation_iff_square {G : Type*} [CommGroup G]
    (A B P x : G) : A * (P / x) = B * x ↔ x ^ 2 = A * P / B := by
  constructor
  · intro h
    have hm := congrArg (fun y => y * x / B) h
    calc
      x ^ 2 = B * x * x / B := by rw [mul_assoc, mul_div_cancel_left, pow_two]
      _ = A * (P / x) * x / B := hm.symm
      _ = A * P / B := by rw [mul_assoc A, div_mul_cancel]
  · intro h
    have hm := congrArg (fun y => B * y / x) h
    calc
      A * (P / x) = B * (A * P / B) / x := by
        rw [mul_div_cancel, mul_div_assoc]
      _ = B * x ^ 2 / x := hm.symm
      _ = B * x := by rw [pow_two, ← mul_assoc, mul_div_cancel_right]

noncomputable def splitSquareTarget {s : ℕ} [NeZero s]
    (v w : ℕ) (hgcd : v.gcd s = w.gcd s) (A B P : (ZMod s)ˣ) :
    (ZMod (s / v.gcd s))ˣ :=
  let f := ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right v s))
  let h := reduced_split_coefficients_coprime (NeZero.ne s) hgcd
  (ZMod.unitOfCoprime (v / v.gcd s) h.1 * f A) * f P /
    (ZMod.unitOfCoprime (w / v.gcd s) h.2 * f B)

theorem unit_split_iff_square {s : ℕ} [NeZero s]
    (v w : ℕ) (hgcd : v.gcd s = w.gcd s) (A B P x : (ZMod s)ˣ) :
    (v : ZMod s) * (A * (P / x) : (ZMod s)ˣ) =
        (w : ZMod s) * (B * x : (ZMod s)ˣ) ↔
      (ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right v s)) x) ^ 2 =
        splitSquareTarget v w hgcd A B P := by
  let f := ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right v s))
  let h := reduced_split_coefficients_coprime (NeZero.ne s) hgcd
  have heq := split_relation_iff_square
    (ZMod.unitOfCoprime (v / v.gcd s) h.1 * f A)
    (ZMod.unitOfCoprime (w / v.gcd s) h.2 * f B) (f P) (f x)
  rw [← Units.val_inj] at heq
  apply (unit_coefficient_reduce v w hgcd (A * (P / x)) (B * x)).trans
  simpa only [f, splitSquareTarget, map_mul, map_div, Units.val_mul,
    Units.val_div_eq_div_val, ZMod.coe_unitOfCoprime, mul_assoc] using heq

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/JointSplitProbability.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem reduced_modulus_pos {s v : ℕ} (hs : s ≠ 0) : 0 < s / v.gcd s :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hs) (Nat.gcd_dvd_right v s))
    (Nat.gcd_pos_of_pos_right v (Nat.pos_of_ne_zero hs))


theorem joint_split_probability_le {s t Q : ℕ} [NeZero s] [NeZero t] [NeZero Q]
    (hs : s ∣ Q) (ht : t ∣ Q) (v w v' w' : ℕ)
    (hgcd : v.gcd s = w.gcd s) (hgcd' : v'.gcd t = w'.gcd t)
    (A B P : (ZMod s)ˣ) (A' B' P' : (ZMod t)ˣ) :
    (Fintype.card (ZMod Q)ˣ : ℝ)⁻¹ * (∑ x : (ZMod Q)ˣ,
      if (v : ZMod s) * (A * (P / ZMod.unitsMap hs x) : (ZMod s)ˣ) =
          (w : ZMod s) * (B * ZMod.unitsMap hs x : (ZMod s)ˣ) ∧
        (v' : ZMod t) * (A' * (P' / ZMod.unitsMap ht x) : (ZMod t)ˣ) =
          (w' : ZMod t) * (B' * ZMod.unitsMap ht x : (ZMod t)ˣ)
      then (1 : ℝ) else 0) ≤
      2 * (((s / v.gcd s).lcm (t / v'.gcd t)).divisors.card : ℝ) ^ 2 /
        (s / v.gcd s).lcm (t / v'.gcd t) := by
  let a := s / v.gcd s
  let b := t / v'.gcd t
  let _ : NeZero a := ⟨Nat.ne_of_gt (reduced_modulus_pos (v := v) (NeZero.ne s))⟩
  let _ : NeZero b := ⟨Nat.ne_of_gt (reduced_modulus_pos (v := v') (NeZero.ne t))⟩
  have ha : a ∣ s := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right v s)
  have hb : b ∣ t := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right v' t)
  have hleft (x : (ZMod Q)ˣ) :
      ZMod.unitsMap ha (ZMod.unitsMap hs x) = ZMod.unitsMap (ha.trans hs) x :=
    DFunLike.congr_fun (ZMod.unitsMap_comp ha hs) x
  have hright (x : (ZMod Q)ˣ) :
      ZMod.unitsMap hb (ZMod.unitsMap ht x) = ZMod.unitsMap (hb.trans ht) x :=
    DFunLike.congr_fun (ZMod.unitsMap_comp hb ht) x
  simp_rw [unit_split_iff_square v w hgcd, unit_split_iff_square v' w' hgcd',
    hleft, hright]
  exact reduced_simultaneous_square_probability_le (ha.trans hs) (hb.trans ht)
    (splitSquareTarget v w hgcd A B P) (splitSquareTarget v' w' hgcd' A' B' P')

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SignedSplitSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def frequencySignUnit (q : ℕ) (v : ℤ) : (ZMod q)ˣ := if 0 ≤ v then 1 else -1

theorem intCast_frequencySign (q : ℕ) (v : ℤ) :
    (v : ZMod q) = (v.natAbs : ZMod q) * frequencySignUnit q v := by
  by_cases hv : 0 ≤ v
  · have he := congrArg (Int.castRingHom (ZMod q)) (Int.eq_natAbs_of_nonneg hv)
    simpa only [frequencySignUnit, hv, ↓reduceIte, Units.val_one, mul_one,
      Int.coe_castRingHom, Int.cast_natCast] using he
  · have he := congrArg (Int.castRingHom (ZMod q))
      (Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hv))
    simpa only [frequencySignUnit, hv, ↓reduceIte, Units.val_neg, Units.val_one,
      Int.coe_castRingHom, Int.cast_neg, Int.cast_natCast, mul_neg, mul_one] using he

theorem signed_coefficient_equation_iff {q : ℕ} (v w : ℤ) (x y : (ZMod q)ˣ) :
    (v : ZMod q) * x = (w : ZMod q) * y ↔
      (v.natAbs : ZMod q) * (frequencySignUnit q v * x : (ZMod q)ˣ) =
        (w.natAbs : ZMod q) * (frequencySignUnit q w * y : (ZMod q)ˣ) := by
  rw [intCast_frequencySign q v, intCast_frequencySign q w]
  simp only [Units.val_mul, mul_assoc]

theorem common_reduced_modulus {s v w : ℕ} (h : v.gcd s = w.gcd s) :
    reducedFrequency (v.gcd w) s = s / v.gcd s := by
  have hg : (v.gcd w).gcd s = v.gcd s := by
    rw [Nat.gcd_assoc, ← h, ← Nat.gcd_assoc, Nat.gcd_self]
  simp only [reducedFrequency, Nat.gcd_comm s, hg]


theorem signed_joint_split_probability_le {s t Q : ℕ} [NeZero s] [NeZero t] [NeZero Q]
    (hs : s ∣ Q) (ht : t ∣ Q) (v w v' w' : ℤ)
    (A B P : (ZMod s)ˣ) (A' B' P' : (ZMod t)ˣ) :
    (Fintype.card (ZMod Q)ˣ : ℝ)⁻¹ * (∑ x : (ZMod Q)ˣ,
      if (v : ZMod s) * (A * (P / ZMod.unitsMap hs x) : (ZMod s)ˣ) =
          (w : ZMod s) * (B * ZMod.unitsMap hs x : (ZMod s)ˣ) ∧
        (v' : ZMod t) * (A' * (P' / ZMod.unitsMap ht x) : (ZMod t)ˣ) =
          (w' : ZMod t) * (B' * ZMod.unitsMap ht x : (ZMod t)ˣ)
      then (1 : ℝ) else 0) ≤
      2 * (((reducedFrequency (v.natAbs.gcd w.natAbs) s).lcm
          (reducedFrequency (v'.natAbs.gcd w'.natAbs) t)).divisors.card : ℝ) ^ 2 /
        (reducedFrequency (v.natAbs.gcd w.natAbs) s).lcm
          (reducedFrequency (v'.natAbs.gcd w'.natAbs) t) := by
  simp_rw [signed_coefficient_equation_iff, ← mul_assoc]
  by_cases h : v.natAbs.gcd s = w.natAbs.gcd s
  · by_cases h' : v'.natAbs.gcd t = w'.natAbs.gcd t
    · rw [common_reduced_modulus h, common_reduced_modulus h']
      exact joint_split_probability_le hs ht v.natAbs w.natAbs v'.natAbs w'.natAbs h h'
        (frequencySignUnit s v * A) (frequencySignUnit s w * B) P
        (frequencySignUnit t v' * A') (frequencySignUnit t w' * B') P'
    · have hz (x : (ZMod Q)ˣ) : ¬((v'.natAbs : ZMod t) *
          ((frequencySignUnit t v' * A') * (P' / ZMod.unitsMap ht x) : (ZMod t)ˣ) =
        (w'.natAbs : ZMod t) *
          ((frequencySignUnit t w' * B') * ZMod.unitsMap ht x : (ZMod t)ˣ)) := by
        intro he
        exact h' (unit_coefficient_gcd_eq _ _ _ _ he)
      simp only [hz, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      positivity
  · have hz (x : (ZMod Q)ˣ) : ¬((v.natAbs : ZMod s) *
          ((frequencySignUnit s v * A) * (P / ZMod.unitsMap hs x) : (ZMod s)ˣ) =
        (w.natAbs : ZMod s) *
          ((frequencySignUnit s w * B) * ZMod.unitsMap hs x : (ZMod s)ˣ)) := by
        intro he
        exact h (unit_coefficient_gcd_eq _ _ _ _ he)
    simp only [hz, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    positivity

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticSplitData.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


structure ArithmeticSplitData (Q : ℕ) where
  frequency : ℤ
  frequency_ne_zero : frequency ≠ 0
  frequency_dvd : frequency.natAbs ∣ Q
  leftFrequency : ℤ
  rightFrequency : ℤ
  leftFactor : (ZMod frequency.natAbs)ˣ
  rightFactor : (ZMod frequency.natAbs)ˣ
  parentProduct : (ZMod frequency.natAbs)ˣ

instance ArithmeticSplitData.modulusNeZero {Q : ℕ} (d : ArithmeticSplitData Q) :
    NeZero d.frequency.natAbs := ⟨Int.natAbs_ne_zero.mpr d.frequency_ne_zero⟩

def ArithmeticSplitData.reducedModulus {Q : ℕ} (d : ArithmeticSplitData Q) : ℕ :=
  reducedFrequency (d.leftFrequency.natAbs.gcd d.rightFrequency.natAbs) d.frequency.natAbs

def ArithmeticSplitData.test {Q : ℕ} (d : ArithmeticSplitData Q) (x : (ZMod Q)ˣ) : Prop :=
  (d.leftFrequency : ZMod d.frequency.natAbs) *
      (d.leftFactor * (d.parentProduct / ZMod.unitsMap d.frequency_dvd x) :
        (ZMod d.frequency.natAbs)ˣ) =
    (d.rightFrequency : ZMod d.frequency.natAbs) *
      (d.rightFactor * ZMod.unitsMap d.frequency_dvd x : (ZMod d.frequency.natAbs)ˣ)

theorem ArithmeticSplitData.pair_probability_le {Q : ℕ} [NeZero Q]
    (d e : ArithmeticSplitData Q) :
    (Fintype.card (ZMod Q)ˣ : ℝ)⁻¹ *
        (∑ x : (ZMod Q)ˣ, if d.test x ∧ e.test x then (1 : ℝ) else 0) ≤
      2 * ((d.reducedModulus.lcm e.reducedModulus).divisors.card : ℝ) ^ 2 /
        d.reducedModulus.lcm e.reducedModulus := by
  have h := signed_joint_split_probability_le d.frequency_dvd e.frequency_dvd
    d.leftFrequency d.rightFrequency e.leftFrequency e.rightFrequency
    d.leftFactor d.rightFactor d.parentProduct e.leftFactor e.rightFactor e.parentProduct
  convert h using 1
  · congr 1
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [ArithmeticSplitData.test]
    split_ifs with ht
    · exact ite_eq_left ht
    · exact ite_eq_right ht
  · rfl


def arithmeticPairSplitTest {Q : ℕ} (d : Option (ArithmeticSplitData Q × ArithmeticSplitData Q))
    (x : (ZMod Q)ˣ) : Prop :=
  match d with
  | none => False
  | some (d, e) => d.test x ∧ e.test x

theorem arithmeticPairSplit_probability_le {Q : ℕ} [NeZero Q]
    (d : Option (ArithmeticSplitData Q × ArithmeticSplitData Q)) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ d₁ d₂, d = some (d₁, d₂) →
      2 * ((d₁.reducedModulus.lcm d₂.reducedModulus).divisors.card : ℝ) ^ 2 /
        d₁.reducedModulus.lcm d₂.reducedModulus ≤ B) :
    (Fintype.card (ZMod Q)ˣ : ℝ)⁻¹ *
        (∑ x : (ZMod Q)ˣ, if arithmeticPairSplitTest d x then (1 : ℝ) else 0) ≤ B := by
  cases d with
  | none => simpa only [arithmeticPairSplitTest, ↓reduceIte, Finset.sum_const_zero, mul_zero] using hB
  | some d =>
      have h := (d.1.pair_probability_le d.2).trans (hbound d.1 d.2 rfl)
      convert h using 1
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [arithmeticPairSplitTest]
      split_ifs with ht
      · exact ite_eq_left ht
      · exact ite_eq_right ht


theorem arithmetic_sequential_support_le {Q : ℕ} [NeZero Q]
    (data : List (ZMod Q)ˣ → Option (ArithmeticSplitData Q × ArithmeticSplitData Q))
    (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hbound : ∀ past d e, data past = some (d, e) →
      2 * ((d.reducedModulus.lcm e.reducedModulus).divisors.card : ℝ) ^ 2 /
        d.reducedModulus.lcm e.reducedModulus ≤ B past.length)
    (n : ℕ) :
    (Fintype.card (ZMod Q)ˣ : ℝ)⁻¹ ^ n *
        (∑ x : SplitSamples (ZMod Q)ˣ n,
          sequentialSupport (fun past y => arithmeticPairSplitTest (data past) y) [] n x) ≤
      ∏ j ∈ Finset.range n, B j := by
  have h := sequentialSupport_average_le_product
    (fun past y => arithmeticPairSplitTest (data past) y) B hB
    (fun past => arithmeticPairSplit_probability_le (data past) (B past.length) (hB _)
      (hbound past)) [] n
  simpa only [List.length_nil, Nat.zero_add] using h

end Ostmann

end OAI

end
