import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Mathlib.Algebra.Order.Floor.Ring
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TreeComparisonError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CenteredProjectionPairing
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseKernelMeans
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareCharacterMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetTreeSmallParameters.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def quartetTreeConstant (n : ℕ) : ℝ :=
  (3 : ℝ) ^ (2 ^ (n + 2)) * (2 : ℝ) ^ (2 ^ n - 1) * 16384 *
    (128 : ℝ) ^ (2 ^ n - 1)

theorem quartetTreeConstant_pos (n : ℕ) : 0 < quartetTreeConstant n := by
  unfold quartetTreeConstant
  positivity

theorem quartetTree_error_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (3 : ℝ) ^ (2 ^ (n + 2)) * ((2 : ℝ) ^ (2 ^ n - 1) * (quartetLocalMeanError p ε *
      (8 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 4) ^ (2 ^ n - 1))) ≤
    quartetTreeConstant n * (ε ^ 2 + Real.sqrt (3 / (p : ℝ))) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hu : (Fintype.card (ZMod p)ˣ : ℝ) = (p : ℝ) - 1 := by
    rw [ZMod.card_units, Nat.cast_sub (by omega), Nat.cast_one]
  have hratio : (p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ) ≤ 2 := by
    rw [hu]
    exact (div_le_iff₀ (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith)
  have hr0 : 0 ≤ (p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ) := by positivity
  have hb : 8 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 4 ≤ 128 := by
    have h : ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 4 ≤ 16 := by
      calc
        _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ hr0 hratio 4
        _ = 16 := by norm_num
    linarith
  calc
    _ ≤ (3 : ℝ) ^ (2 ^ (n + 2)) * ((2 : ℝ) ^ (2 ^ n - 1) *
        ((16384 * (ε ^ 2 + Real.sqrt (3 / (p : ℝ)))) * (128 : ℝ) ^ (2 ^ n - 1))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (quartetLocalMeanError_le hp ε hε hε1)
        (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (by positivity)
    _ = _ := by unfold quartetTreeConstant; ring

theorem exists_quartet_small_parameters (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ p : ℕ, N ≤ p → K * (ε ^ 2 + Real.sqrt (3 / (p : ℝ))) ≤ δ ^ 2 := by
  let t := min 1 (δ ^ 2 / (2 * K))
  have ht : 0 < t := lt_min (by norm_num) (div_pos (sq_pos_of_pos hδ) (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htδ : 2 * K * t ≤ δ ^ 2 := by
    have htl : t ≤ δ ^ 2 / (2 * K) := min_le_right _ _
    have h := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp htl
    nlinarith
  refine ⟨Real.sqrt t, Real.sqrt_pos.2 ht, ?_, max 3 ⌈3 / t ^ 2⌉₊, le_max_left _ _, ?_⟩
  · exact (Real.sqrt_le_one).mpr ht1
  · intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (le_max_left 3 ⌈3 / t ^ 2⌉₊).trans hp
    have hp0 : (0 : ℝ) < p := by linarith
    have hpt : 3 / t ^ 2 ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hp))
    have hdiv : 3 / (p : ℝ) ≤ t ^ 2 := by
      apply (div_le_iff₀ hp0).mpr
      have h := (div_le_iff₀ (sq_pos_of_pos ht)).mp hpt
      nlinarith
    have hsqrt : Real.sqrt (3 / (p : ℝ)) ≤ t := (Real.sqrt_le_iff).mpr ⟨ht.le, hdiv⟩
    rw [Real.sq_sqrt ht.le]
    nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/FiniteKernelBlocks.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def residueKernelSide {p : ℕ} [NeZero p]
    (S T : Finset (ZMod p)) (k : ZMod p → ℂ) : ZMod p → ℂ :=
  centeredSupportProjection S (rawAdditiveKernelAction k (uniformResidueVector T))

noncomputable def residueKernelLower {p : ℕ} [NeZero p]
    (S T : Finset (ZMod p)) (k : ZMod p → ℂ) (f : ZMod p → ℂ) : ZMod p → ℂ :=
  centeredSupportProjection S (rawAdditiveKernelAction k (centeredSupportProjection T f))

theorem residueKernel_row_pairing {p : ℕ} [NeZero p]
    (S T : Finset (ZMod p)) (k : ZMod p → ℂ)
    (hk : ∀ a, conj ((p : ℂ) * additiveFourier k a) = (p : ℂ) * additiveFourier k a)
    (f : ZMod p → ℂ) :
    (∑ x, conj (uniformResidueVector S x) *
      rawAdditiveKernelAction k (centeredSupportProjection T f) x) =
      ∑ x, conj (residueKernelSide T S k x) * f x := by
  rw [rawAdditiveKernelAction_selfAdjoint k hk,
    centeredSupportProjection_pairing T]
  rfl

theorem residueKernelSide_sparse_norm {p : ℕ} [NeZero p]
    (S T E : Finset (ZMod p)) (t : ℝ) :
    residueVectorNorm (residueKernelSide S T (sparseAdditiveKernel E t)) =
      |t| * residueVectorNorm (centeredSupportProjection S
        (finiteSpectralProjection E (uniformResidueVector T))) := by
  have he : rawAdditiveKernelAction (sparseAdditiveKernel E t) (uniformResidueVector T) =
      fun x => (t : ℂ) * finiteSpectralProjection E (uniformResidueVector T) x := by
    funext x
    exact sparseAdditiveKernel_action E t _ x
  rw [residueKernelSide, he, centeredSupportProjection_const_mul, residueVectorNorm_smul]
  simp only [Complex.norm_real, Real.norm_eq_abs]

theorem residueKernelSide_square_norm_le {p : ℕ} [NeZero p]
    (S T E : Finset (ZMod p)) (t ε : ℝ) (hε : 0 ≤ ε) (hE : (E.card : ℝ) ≤ ε * p) :
    residueVectorNorm (residueKernelSide S T
      (fun x => sparseAdditiveKernel E t x * sparseAdditiveKernel E t x)) ≤
      (t ^ 2 * ε) * residueVectorNorm (uniformResidueVector T) := by
  apply (residueVectorNorm_centered_le _ _).trans
  exact residueVectorNorm_raw_le _ _ _ (mul_nonneg (sq_nonneg _) hε)
    (sparseAdditiveKernel_square_multiplier_le E t ε hE)

theorem sparseAdditiveKernel_multiplier_real {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (t : ℝ) (a : ZMod p) :
    conj ((p : ℂ) * additiveFourier (sparseAdditiveKernel E t) a) =
      (p : ℂ) * additiveFourier (sparseAdditiveKernel E t) a := by
  rw [sparseAdditiveKernel_fourier]
  simp only [map_mul, map_natCast, map_inv₀, Complex.conj_ofReal]
  by_cases ha : a ∈ E <;> simp [ha]

theorem sparseAdditiveKernel_square_multiplier_real {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (t : ℝ) (a : ZMod p) :
    conj ((p : ℂ) * additiveFourier
      (fun x => sparseAdditiveKernel E t x * sparseAdditiveKernel E t x) a) =
      (p : ℂ) * additiveFourier
        (fun x => sparseAdditiveKernel E t x * sparseAdditiveKernel E t x) a := by
  rw [sparseAdditiveKernel_square_fourier]
  simp only [map_mul, map_natCast, map_pow, map_inv₀, Complex.conj_ofReal]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseKernelLocalBlocks.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def localSparseKernel {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) : ZMod p → ℂ := sparseAdditiveKernel E (17 / 20)

noncomputable def localSparseSquare {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (x : ZMod p) : ℂ := localSparseKernel E x * localSparseKernel E x

noncomputable def localSparseScalar {p : ℕ} [NeZero p]
    (S E : Finset (ZMod p)) : ℂ :=
  1 + 2 * residueKernelScalar S (localSparseKernel E) + residueKernelScalar S (localSparseSquare E)

noncomputable def localSparseSide {p : ℕ} [NeZero p]
    (S T E : Finset (ZMod p)) (x : ZMod p) : ℂ :=
  2 * residueKernelSide S T (localSparseKernel E) x + residueKernelSide S T (localSparseSquare E) x

noncomputable def localSparseLower {p : ℕ} [NeZero p]
    (S T E : Finset (ZMod p)) (f : ZMod p → ℂ) (x : ZMod p) : ℂ :=
  2 * residueKernelLower S T (localSparseKernel E) f x +
    residueKernelLower S T (localSparseSquare E) f x

theorem localSparseSide_norm_le {p : ℕ} [NeZero p]
    (S T E : Finset (ZMod p)) (ε : ℝ) (hε : 0 ≤ ε) (hE : (E.card : ℝ) ≤ ε * p)
    (hproj : residueVectorNorm (centeredSupportProjection S
      (finiteSpectralProjection E (uniformResidueVector T))) ≤ 2 * ε / Real.sqrt (p : ℝ))
    (hu : residueVectorNorm (uniformResidueVector T) ≤ 2 / Real.sqrt (p : ℝ)) :
    residueVectorNorm (localSparseSide S T E) ≤ 6 * ε / Real.sqrt (p : ℝ) := by
  apply (residueVectorNorm_add_le _ _).trans
  rw [residueVectorNorm_smul]
  rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  have h1 := residueKernelSide_sparse_norm S T E (17 / 20)
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 17 / 20)] at h1
  have h2 := residueKernelSide_square_norm_le S T E (17 / 20) ε hε hE
  change residueVectorNorm (residueKernelSide S T (localSparseSquare E)) ≤ _ at h2
  have h3 := mul_le_mul_of_nonneg_left hproj (by norm_num : (0 : ℝ) ≤ 17 / 20)
  rw [← h1] at h3
  have h4 := h2.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have hn : 0 ≤ ε / Real.sqrt (p : ℝ) := by positivity
  dsimp only [localSparseKernel] at *
  calc
    _ ≤ 2 * ((17 / 20) * (2 * ε / Real.sqrt (p : ℝ))) +
        (17 / 20) ^ 2 * ε * (2 / Real.sqrt (p : ℝ)) :=
      (add_le_add) (mul_le_mul_of_nonneg_left h3 (by norm_num)) h4
    _ = (969 / 200 : ℝ) * (ε / Real.sqrt (p : ℝ)) := by ring
    _ ≤ 6 * (ε / Real.sqrt (p : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hn
    _ = _ := by ring

theorem localSparseLower_norm_le {p : ℕ} [NeZero p]
    (S T E : Finset (ZMod p)) (hST : Disjoint S T)
    (ε : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000) (hE : (E.card : ℝ) ≤ ε * p)
    (f : ZMod p → ℂ) :
    residueVectorNorm (localSparseLower S T E f) ≤ (9 / 10 : ℝ) * residueVectorNorm f := by
  apply (residueVectorNorm_add_le _ _).trans
  rw [residueVectorNorm_smul]
  rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  have h1 := residueVectorNorm_cross_kernel_le S T E hST (17 / 20) (by norm_num) f
  have h2 := residueVectorNorm_square_kernel_le S T E (17 / 20) ε hε hE f
  change residueVectorNorm (residueKernelLower S T (localSparseKernel E) f) ≤ _ at h1
  change residueVectorNorm (residueKernelLower S T (localSparseSquare E) f) ≤ _ at h2
  have hcoef : (2 : ℝ) * ((17 / 20) / 2) + (17 / 20) ^ 2 * ε ≤ 9 / 10 := by linarith
  have hh := mul_le_mul_of_nonneg_right hcoef (residueVectorNorm_nonneg f)
  nlinarith only [h1, h2, hh]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseKernelUnitFactor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def sparseKernelUnitFactor (p e : ℝ) : ℝ :=
  1 + (((17 / 20 : ℝ) ^ 2) * (e - e ^ 2) - (17 / 10) * e) / (p - 1)

theorem sparseKernelUnitFactor_lower (p e ε : ℝ) (hp : 2 ≤ p)
    (he : 0 ≤ e) (heε : e ≤ ε) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - 4 * ε / p ≤ sparseKernelUnitFactor p e := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hn : -2 * ε ≤ ((17 / 20 : ℝ) ^ 2) * (e - e ^ 2) - (17 / 10) * e := by
    have he1 : e ≤ 1 := heε.trans hε1
    nlinarith
  have hfrac : -4 * ε / p ≤ -2 * ε / (p - 1) := by
    apply (div_le_div_iff₀ hp0 hp1).mpr
    nlinarith [mul_nonneg hε0 (sub_nonneg.mpr hp)]
  unfold sparseKernelUnitFactor
  calc
    1 - 4 * ε / p = 1 + (-4 * ε / p) := by ring
    _ ≤ 1 + (-2 * ε / (p - 1)) := add_le_add le_rfl hfrac
    _ ≤ _ := add_le_add le_rfl ((div_le_div_iff_of_pos_right hp1).mpr hn)

theorem sparseKernelUnitFactor_positive (p e ε : ℝ) (hp : 100 ≤ p)
    (he : 0 ≤ e) (heε : e ≤ ε) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 1000000) :
    0 < sparseKernelUnitFactor p e := by
  have hp0 : 0 < p := by linarith
  have hh := sparseKernelUnitFactor_lower p e ε (by linarith) he heε hε0 (by linarith)
  have heps : 4 * ε / p < 1 := (div_lt_one hp0).mpr (by linarith)
  linarith


theorem sparseKernelUnitFactor_mean {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (hE : 0 ∉ E) (hsym : ∀ b, -b ∈ E ↔ b ∈ E)
    (hp : 1 < p) :
    ((sparseKernelUnitFactor p ((E.card : ℝ) / p) : ℝ) : ℂ) =
      ((p : ℂ) - 1)⁻¹ * ∑ x ∈ Finset.univ.erase 0,
        (1 + sparseAdditiveKernel E (17 / 20) x) ^ 2 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hp1 : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne')
  have hc : ((Finset.univ.erase (0 : ZMod p)).card : ℂ) = (p : ℂ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have he (x : ZMod p) : (1 + sparseAdditiveKernel E (17 / 20) x) ^ 2 =
      1 + 2 * sparseAdditiveKernel E (17 / 20) x +
        sparseAdditiveKernel E (17 / 20) x * sparseAdditiveKernel E (17 / 20) x := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sparseAdditiveKernel_sum_nonzero E hE, sparseAdditiveKernel_square_sum_nonzero E hsym]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hc]
  unfold sparseKernelUnitFactor
  push_cast
  field_simp
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/FiniteKernelCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def residuePointVector {p : ℕ} (a x : ZMod p) : ℂ :=
  if x = a then 1 else 0

theorem centeredSupportProjection_sum {α : Type*}
    (S : Finset α) (f : α → ℂ) :
    (∑ x ∈ S, centeredSupportProjection S f x) = 0 := by
  have he : (∑ x ∈ S, centeredSupportProjection S f x) =
      (∑ x ∈ S, f x) - (S.card : ℂ) * finiteSupportMean S f := by
    simp only [centeredSupportProjection]
    rw [Finset.sum_congr rfl (fun x hx => ite_eq_left hx), Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
  rw [he, finiteSupportMean_spec, sub_self]

theorem centeredSupportProjection_idempotent {α : Type*}
    (S : Finset α) (f : α → ℂ) :
    centeredSupportProjection S (centeredSupportProjection S f) = centeredSupportProjection S f := by
  have hm : finiteSupportMean S (centeredSupportProjection S f) = 0 := by
    rw [finiteSupportMean, centeredSupportProjection_sum, mul_zero]
  funext x
  by_cases hx : x ∈ S
  · simp only [centeredSupportProjection, ite_eq_left hx, hm, sub_zero]
  · simp only [centeredSupportProjection, ite_eq_right hx]

theorem uniformResidueVector_ite {p : ℕ} (S : Finset (ZMod p)) (x : ZMod p) :
    uniformResidueVector S x = if x ∈ S then (S.card : ℂ)⁻¹ else 0 := by
  by_cases hx : x ∈ S <;> simp [uniformResidueVector, hx]

theorem residuePointVector_decomposition {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (a : ZMod p) (ha : a ∈ S) :
    residuePointVector a = fun x => uniformResidueVector S x +
      centeredSupportProjection S (residuePointVector a) x := by
  have hm : finiteSupportMean S (residuePointVector a) = (S.card : ℂ)⁻¹ := by
    simp [finiteSupportMean, residuePointVector, ha]
  funext x
  by_cases hx : x ∈ S
  · simp only [uniformResidueVector_ite, centeredSupportProjection, ite_eq_left hx, hm]
    ring
  · have hxa : x ≠ a := by intro h; subst x; exact hx ha
    simp only [residuePointVector, ite_eq_right hxa, uniformResidueVector_ite,
      ite_eq_right hx, centeredSupportProjection, add_zero]

theorem rawAdditiveKernelAction_add_input {p : ℕ} [NeZero p]
    (k f g : ZMod p → ℂ) :
    rawAdditiveKernelAction k (fun x => f x + g x) =
      fun x => rawAdditiveKernelAction k f x + rawAdditiveKernelAction k g x := by
  funext x
  simp only [rawAdditiveKernelAction, add_mul, Finset.sum_add_distrib]

theorem residuePointVector_kernel {p : ℕ} [NeZero p]
    (k : ZMod p → ℂ) (a b : ZMod p) :
    (∑ x, conj (residuePointVector a x) * rawAdditiveKernelAction k (residuePointVector b) x) =
      k (a - b) := by
  simp [residuePointVector, rawAdditiveKernelAction]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TensorKernelEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def tensorKernel {α β γ δ : Type*}
    (M : α → β → ℂ) (N : γ → δ → ℂ) (x : α × γ) (y : β × δ) : ℂ :=
  M x.1 y.1 * N x.2 y.2


theorem tensorKernel_energy_le {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (M : α → β → ℂ) (N : γ → δ → ℂ) (A B : ℝ)
    (hM : ∀ f : β → ℂ, (∑ x, ‖∑ y, M x y * f y‖ ^ 2) ≤ A ^ 2 * ∑ y, ‖f y‖ ^ 2)
    (hN : ∀ f : δ → ℂ, (∑ x, ‖∑ y, N x y * f y‖ ^ 2) ≤ B ^ 2 * ∑ y, ‖f y‖ ^ 2)
    (f : β × δ → ℂ) :
    (∑ x, ‖∑ y, tensorKernel M N x y * f y‖ ^ 2) ≤
      (A * B) ^ 2 * ∑ y, ‖f y‖ ^ 2 := by
  have he (x : α) (z : γ) : (∑ y, tensorKernel M N (x, z) y * f y) =
      ∑ y, M x y * ∑ w, N z w * f (y, w) := by
    rw [Fintype.sum_prod_type]
    simp only [tensorKernel, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ z, A ^ 2 * ∑ y, ‖∑ w, N z w * f (y, w)‖ ^ 2 :=
      Finset.sum_le_sum fun z _ => hM (fun y => ∑ w, N z w * f (y, w))
    _ = A ^ 2 * ∑ y, ∑ z, ‖∑ w, N z w * f (y, w)‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ A ^ 2 * ∑ y, B ^ 2 * ∑ w, ‖f (y, w)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hN (fun w => f (y, w))) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, Fintype.sum_prod_type, mul_pow]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseMellinCoefficients.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

open scoped OAI.Ostmann.CharacterInstances

theorem sum_units_eq_sum_nonzero {p : ℕ} [Fact p.Prime]
    {R : Type*} [AddCommMonoid R] (f : ZMod p → R) :
    (∑ u : (ZMod p)ˣ, f u) = ∑ x ∈ Finset.univ.erase 0, f x := by
  apply Finset.sum_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p))
  · intro u _
    exact Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩
  · intro u _ v _ huv
    exact Units.val_injective huv
  · intro x hx
    exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

theorem sparseAdditiveKernel_total_energy {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (t : ℝ) :
    (∑ x, ‖sparseAdditiveKernel E t x‖ ^ 2) = t ^ 2 * E.card / p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hh := additiveFourier_parseval (sparseAdditiveKernel E t)
  simp_rw [sparseAdditiveKernel_fourier, norm_mul, norm_inv, Complex.norm_real,
    Complex.norm_natCast, Real.norm_eq_abs, mul_pow, sq_abs] at hh
  have hs : (∑ a : ZMod p, ‖if a ∈ E then (1 : ℂ) else 0‖ ^ 2) = (E.card : ℝ) := by
    calc
      _ = ∑ a : ZMod p, if a ∈ E then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        split_ifs <;> simp_all
      _ = _ := by simp
  simp_rw [← Finset.mul_sum, hs] at hh
  field_simp at hh
  apply (eq_div_iff hp.ne').mpr
  nlinarith

theorem mellinCoefficient_sq_le_energy {p : ℕ} [Fact p.Prime]
    (f : (ZMod p)ˣ → ℂ) (χ : MulChar (ZMod p) ℂ) :
    ‖mellinCoefficient f χ‖ ^ 2 ≤
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2 := by
  rw [← mellin_parseval]
  exact Finset.single_le_sum (fun ψ _ => sq_nonneg ‖mellinCoefficient f ψ‖) (Finset.mem_univ χ)


theorem sparse_power_mellin_sq_le {p : ℕ} [Fact p.Prime]
    (E : Finset (ZMod p)) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (j : ℕ) (hj : j = 1 ∨ j = 2) (χ : MulChar (ZMod p) ℂ) :
    ‖mellinCoefficient (fun x : (ZMod p)ˣ => sparseAdditiveKernel E t x ^ j) χ‖ ^ 2 ≤
      2 / p := by
  have hpN := (Fact.out : p.Prime).two_le
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast hpN
  have hp0 : (0 : ℝ) < p := by linarith
  have hcard : (E.card : ℝ) ≤ p := by
    have hh := Finset.card_le_card (Finset.subset_univ E)
    have hh' : E.card ≤ p := by simpa only [Finset.card_univ, ZMod.card] using hh
    exact_mod_cast hh'
  have hnorm (x : ZMod p) : ‖sparseAdditiveKernel E t x‖ ≤ 1 := by
    have hh := sparseAdditiveKernel_norm_le E t ht x
    have hh' : t / p * E.card ≤ 1 := by
      have hc := (div_le_one hp0).mpr hcard
      calc
        _ = t * ((E.card : ℝ) / p) := by ring
        _ ≤ 1 * 1 := mul_le_mul ht1 hc (by positivity) (by norm_num)
        _ = 1 := by ring
    exact hh.trans hh'
  have henergy : (∑ u : (ZMod p)ˣ, ‖sparseAdditiveKernel E t u ^ j‖ ^ 2) ≤ 1 := by
    calc
      _ ≤ ∑ u : (ZMod p)ˣ, ‖sparseAdditiveKernel E t u‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro u _
        rcases hj with rfl | rfl
        · simp
        · rw [norm_pow]
          have hsq : ‖sparseAdditiveKernel E t u‖ ^ 2 ≤ 1 := by
            nlinarith [hnorm u, norm_nonneg (sparseAdditiveKernel E t u)]
          nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖sparseAdditiveKernel E t u‖)]
      _ = ∑ x ∈ Finset.univ.erase 0, ‖sparseAdditiveKernel E t x‖ ^ 2 :=
        sum_units_eq_sum_nonzero (fun x : ZMod p => ‖sparseAdditiveKernel E t x‖ ^ 2)
      _ ≤ ∑ x, ‖sparseAdditiveKernel E t x‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => sq_nonneg _)
      _ = t ^ 2 * E.card / p := sparseAdditiveKernel_total_energy E t
      _ ≤ 1 := by
        apply (div_le_one hp0).mpr
        have ht2 : t ^ 2 ≤ 1 := by nlinarith
        nlinarith
  have hh := mellinCoefficient_sq_le_energy
    (fun x : (ZMod p)ˣ => sparseAdditiveKernel E t x ^ j) χ
  have hc : (Fintype.card (ZMod p)ˣ : ℝ) = (p : ℝ) - 1 := by
    rw [ZMod.card_units, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hc] at hh
  calc
    _ ≤ ((p : ℝ) - 1)⁻¹ * 1 := hh.trans (mul_le_mul_of_nonneg_left henergy (inv_nonneg.mpr (by linarith)))
    _ ≤ 2 / p := by
      rw [mul_one, inv_eq_one_div]
      apply (div_le_div_iff₀ (by linarith) hp0).mpr
      linarith

theorem sparse_power_mellin_le {p : ℕ} [Fact p.Prime]
    (E : Finset (ZMod p)) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (j : ℕ) (hj : j = 1 ∨ j = 2) (χ : MulChar (ZMod p) ℂ) :
    ‖mellinCoefficient (fun x : (ZMod p)ˣ => sparseAdditiveKernel E t x ^ j) χ‖ ≤
      2 / Real.sqrt (p : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs := Real.sqrt_pos.mpr hp
  have hh := sparse_power_mellin_sq_le E t ht ht1 j hj χ
  have hm := (le_div_iff₀ hp).mp hh
  apply (le_div_iff₀ hs).mpr
  have he : (‖mellinCoefficient (fun x : (ZMod p)ˣ =>
      sparseAdditiveKernel E t x ^ j) χ‖ * Real.sqrt (p : ℝ)) ^ 2 ≤ 2 := by
    rw [mul_pow, Real.sq_sqrt hp.le]
    exact hm
  nlinarith [mul_nonneg (norm_nonneg (mellinCoefficient
    (fun x : (ZMod p)ˣ => sparseAdditiveKernel E t x ^ j) χ)) hs.le]

end Ostmann

end OAI

end
