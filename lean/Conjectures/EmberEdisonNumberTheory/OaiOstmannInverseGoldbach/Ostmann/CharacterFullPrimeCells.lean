import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WeightedRieszRectangle
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseCoverageContradiction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstantModeBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeFamilyCard
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScaledWordLeaves
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternNormKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialWordPriorIntervals
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotRatioPair
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteZeroPolynomialLogDerivative
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSampledProductWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedBulkCoordinates

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterCompletedRightGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem PrimitiveComplexCharacter.completed_eq_L_mul_gamma
    (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : 0 < s.re) :
    χ.completed s = χ.L s * DirichletCharacter.gammaFactor χ.character s := by
  have hgne : DirichletCharacter.gammaFactor χ.character s ≠ 0 := by
    intro h
    have hh := χ.gammaInverse_ne_zero s hs
    apply hh
    change (DirichletCharacter.gammaFactor χ.character s)⁻¹ = 0
    rw [h, inv_zero]
  have hL := congrFun χ.L_eq_completed_mul_all s
  change χ.L s = χ.completed s / DirichletCharacter.gammaFactor χ.character s at hL
  exact ((eq_div_iff hgne).mp hL).symm

theorem character_completed_right_growth : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (N : ℕ) (s : ℂ),
      (1 / 2 : ℝ) ≤ s.re → ‖s‖ ≤ (N : ℝ) + 1 →
      ‖χ.completed s‖ ≤ 2 * ((N : ℝ) + 1) * ((χ.modulus : ℝ) + 1) *
        (C + ((N + 1).factorial : ℝ)) := by
  obtain ⟨C, hC, hgamma⟩ := characterGamma_factorial_growth
  refine ⟨C, hC, ?_⟩
  intro χ N s hs hn
  have hspos : 0 < s.re := by linarith
  have hl : ‖χ.L s‖ ≤ 2 * ((N : ℝ) + 1) * ((χ.modulus : ℝ) + 1) := by
    apply (χ.L_norm_bound_positive s hspos).trans
    apply (div_le_iff₀ hspos).mpr
    have hb := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (χ.modulus : ℝ) + 1)
    have hc := mul_le_mul_of_nonneg_left hs (by positivity :
      0 ≤ 2 * ((N : ℝ) + 1) * ((χ.modulus : ℝ) + 1))
    nlinarith
  have hg := hgamma χ N s hs ((le_abs_self s.re).trans ((abs_re_le_norm s).trans hn))
  rw [χ.completed_eq_L_mul_gamma s hspos, norm_mul]
  exact mul_le_mul hl hg (norm_nonneg _) (by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterCompletedDiskGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem character_completed_disk_growth : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (N : ℕ) (s : ℂ), ‖s‖ ≤ (N : ℝ) + 1 →
      ‖χ.completed s‖ ≤ 2 * ((N : ℝ) + 2) * ((χ.modulus : ℝ) + 1) *
        (χ.modulus : ℝ) ^ (N + 3) * (C + ((N + 2).factorial : ℝ)) := by
  obtain ⟨C, hC, hright⟩ := character_completed_right_growth
  refine ⟨C, hC, ?_⟩
  intro χ N s hs
  have hq : 1 ≤ (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hqpos : 0 < (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hn : ‖s‖ ≤ ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  by_cases hr : 1 / 2 ≤ s.re
  · have hh := hright χ (N + 1) s hr hn
    push_cast at hh
    calc
      _ ≤ 2 * ((N : ℝ) + 2) * ((χ.modulus : ℝ) + 1) * (C + ((N + 2).factorial : ℝ)) := by
        simpa only [show N + 1 + 1 = N + 2 by omega,
          show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring] using hh
      _ ≤ _ := by
        have hp : 1 ≤ (χ.modulus : ℝ) ^ (N + 3) := one_le_pow₀ hq
        nlinarith [mul_le_mul_of_nonneg_left hp (by positivity :
          0 ≤ 2 * ((N : ℝ) + 2) * ((χ.modulus : ℝ) + 1) * (C + ((N + 2).factorial : ℝ)))]
  · let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
    have hns : ‖1 - s‖ ≤ ((N + 1 : ℕ) : ℝ) + 1 := by
      have hh := norm_sub_le (1 : ℂ) s
      norm_num at hh
      push_cast
      linarith
    have hw := hright χ.inverse (N + 1) (1 - s) (by simp; linarith) hns
    simp only [PrimitiveComplexCharacter.inverse_modulus, Nat.cast_add, Nat.cast_one] at hw
    have hp : ‖(χ.modulus : ℂ) ^ (1 / 2 - s)‖ ≤ (χ.modulus : ℝ) ^ (N + 2) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hqpos]
      calc
        _ ≤ (χ.modulus : ℝ) ^ ((N + 2 : ℕ) : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hq
          have hh := abs_re_le_norm s
          simp only [sub_re, div_ofNat_re, one_re]
          push_cast
          linarith [(abs_le.mp (hh.trans hs)).1]
        _ = _ := Real.rpow_natCast _ _
    have hf := χ.primitive.completedLFunction_one_sub (1 - s)
    rw [show (1 : ℂ) - (1 - s) = s by ring,
      show (1 : ℂ) - s - 1 / 2 = 1 / 2 - s by ring] at hf
    change χ.completed s = (χ.modulus : ℂ) ^ (1 / 2 - s) *
      DirichletCharacter.rootNumber χ.character * χ.inverse.completed (1 - s) at hf
    rw [hf, norm_mul, norm_mul]
    calc
      _ ≤ (χ.modulus : ℝ) ^ (N + 2) * (χ.modulus : ℝ) *
          (2 * ((N : ℝ) + 1 + 1) * ((χ.modulus : ℝ) + 1) *
            (C + ((N + 1 + 1).factorial : ℝ))) := by
        exact mul_le_mul (mul_le_mul hp χ.rootNumber_norm_le (norm_nonneg _) (by positivity))
          hw (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [show N + 1 + 1 = N + 2 by omega,
          show N + 3 = (N + 2) + 1 by omega, pow_succ]
        ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterCompletedLogGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem character_completed_log_growth (χ : PrimitiveComplexCharacter) :
    ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ) (s : ℂ), ‖s‖ ≤ (N : ℝ) + 1 →
      Real.log ‖χ.completed s‖ ≤
        A * ((N : ℝ) + 3) * (1 + Real.log ((N : ℝ) + 3)) := by
  obtain ⟨C, hC, hbound⟩ := character_completed_disk_growth
  let B := 2 * ((χ.modulus : ℝ) + 1) * (C + 1)
  let A := |Real.log B| + Real.log (χ.modulus : ℝ) + 1
  have hq : 1 ≤ (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hqpos : 0 < (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hlogq : 0 ≤ Real.log (χ.modulus : ℝ) := Real.log_nonneg hq
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro N s hs
  have hN : 1 ≤ (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hpow : 1 ≤ ((N : ℝ) + 2) ^ (N + 2) := one_le_pow₀ hN
  have hfac : ((N + 2).factorial : ℝ) ≤ ((N : ℝ) + 2) ^ (N + 2) := by
    exact_mod_cast Nat.factorial_le_pow (N + 2)
  have hcf : C + ((N + 2).factorial : ℝ) ≤ (C + 1) * ((N : ℝ) + 2) ^ (N + 2) := by
    nlinarith
  have hnorm : ‖χ.completed s‖ ≤ B * (χ.modulus : ℝ) ^ (N + 3) * ((N : ℝ) + 2) ^ (N + 3) := by
    apply (hbound χ N s hs).trans
    apply (mul_le_mul_of_nonneg_left hcf (by positivity)).trans_eq
    dsimp [B]
    rw [show N + 3 = (N + 2) + 1 by omega, pow_succ]
    ring
  have hlogN : 0 ≤ Real.log ((N : ℝ) + 3) := Real.log_nonneg (by linarith)
  by_cases hzero : χ.completed s = 0
  · rw [hzero, norm_zero, Real.log_zero]
    positivity
  · have hl := Real.log_le_log (norm_pos_iff.mpr hzero) hnorm
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
    have hn : Real.log ((N : ℝ) + 2) ≤ Real.log ((N : ℝ) + 3) :=
      Real.log_le_log (by linarith) (by linarith)
    have hb : Real.log B ≤ |Real.log B| * ((N : ℝ) + 3) := by
      apply (le_abs_self _).trans
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    have hpos : 0 ≤ (|Real.log B| + Real.log (χ.modulus : ℝ)) *
        ((N : ℝ) + 3) * Real.log ((N : ℝ) + 3) := by positivity
    dsimp [A]
    push_cast at hl
    nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (N : ℝ) + 3)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparsePairEnergyBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem complementary_field_card_ratio {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p) :
    ((p : ℝ) / S.card - 1)⁻¹ = (p : ℝ) / (Finset.univ \ S).card - 1 := by
  have hs : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have htNat : (Finset.univ \ S).card = p - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, ZMod.card]
  have ht : (0 : ℝ) < (Finset.univ \ S).card := by
    rw [htNat]
    exact_mod_cast Nat.sub_pos_of_lt hSp
  have hsum : ((S.card : ℕ) : ℝ) + (Finset.univ \ S).card = p := by
    rw [htNat]
    exact_mod_cast Nat.add_sub_of_le hSp.le
  have he : (p : ℝ) / S.card - 1 = ((Finset.univ \ S).card : ℝ) / S.card := by
    apply (eq_div_iff hs.ne').mpr
    field_simp
    linarith
  rw [he, inv_div]
  apply (eq_sub_iff_add_eq).mpr
  apply (div_add_one ht.ne').trans
  congr 1

theorem weighted_pair_square_bound (w α O a b E F : ℝ)
    (hw : 0 ≤ w) (hα : 0 ≤ α) (hO : 0 ≤ O) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hEF : 0 ≤ E)
    (hp : w ≤ O * a * b) (hA : α * a ^ 2 ≤ E) (hB : α * b ^ 2 ≤ F) :
    α ^ 2 * w ^ 2 ≤ O ^ 2 * E * F := by
  have hs := (sq_le_sq₀ hw (mul_nonneg (mul_nonneg hO ha) hb)).mpr hp
  have he := mul_le_mul hA hB (mul_nonneg hα (sq_nonneg b)) hEF
  calc
    _ ≤ α ^ 2 * (O * a * b) ^ 2 := mul_le_mul_of_nonneg_left hs (sq_nonneg α)
    _ = O ^ 2 * ((α * a ^ 2) * (α * b ^ 2)) := by ring
    _ ≤ O ^ 2 * (E * F) := mul_le_mul_of_nonneg_left he (sq_nonneg O)
    _ = _ := by ring


theorem sparse_pair_average_energy_budget {n : ℕ}
    (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (S : ∀ i, Finset (ZMod (p i)))
    (hS : ∀ i, (S i).Nonempty) (hSp : ∀ i, (S i).card < p i)
    (hp : ∀ i, (100 : ℝ) ≤ p i)
    (hlo : ∀ i, (1 / 3 : ℝ) ≤ residueDensity (S i))
    (hhi : ∀ i, residueDensity (S i) ≤ 2 / 3)
    (ε : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000)
    (hL1 : ∀ i, (p i : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (S i) b‖ ≤ ε ^ 2)
    (L : ℝ) (hL : 1 ≤ L) (hH : (∑ i, (p i : ℝ)⁻¹) ≤ L)
    (K : ℕ) (hK : 1000 * L ≤ K)
    {ι κ : Type*} (A : Finset ι) (B : Finset κ)
    (a : ι → ∀ i, ZMod (p i)) (b : κ → ∀ i, ZMod (p i))
    (ha : ∀ x ∈ A, ∀ i, a x i ∈ S i)
    (hb : ∀ y ∈ B, ∀ i, b y i ∈ Finset.univ \ S i)
    (α E F : ℝ) (hα : 0 ≤ α) (hE : 0 ≤ E)
    (hEA : α * countingVectorNorm (lowModeVector (2 * K)
      (averagedCoordinates A (fun x => tensorPointCoordinates p S (a x)))) ^ 2 ≤ E)
    (hEB : α * countingVectorNorm (lowModeVector (2 * K)
      (averagedCoordinates B (fun y => tensorPointCoordinates p
        (fun i => Finset.univ \ S i) (b y)))) ^ 2 ≤ F) :
    let U := ∏ i, sparseKernelUnitFactor (p i)
      (((largeTransformSpectrum (normalizedResidueTransform (S i))).card : ℝ) / p i)
    0 < U ∧ U / 2 ≤ tensorRealUnitMean p (sparseSubsetWeight p S K) ∧
      α ^ 2 * (sparseWeightPairAverage p S K A B a b) ^ 2 ≤
        (2 * U * Real.exp (-(8 / 5) * ∑ i, (p i : ℝ)⁻¹)) ^ 2 * E * F := by
  intro U
  obtain ⟨hU, hmean, hop⟩ := sparse_finite_contraction p S hS hSp hp hlo hhi
    ε hε hεsmall hL1 L hL hH K hK
  refine ⟨hU, hmean, ?_⟩
  apply weighted_pair_square_bound _ _ _ _ _ E F
    (sparseWeightPairAverage_nonneg p S K A B a b) hα (by positivity)
    (by unfold countingVectorNorm; positivity) (by unfold countingVectorNorm; positivity) hE
    ?_ hEA hEB
  exact (sparseWeightPairAverage_le p S K A B a b ha hb).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hop (by unfold countingVectorNorm; positivity))
      (by unfold countingVectorNorm; positivity))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparsePairSizeBound.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem normalized_pair_energy_bound (s w α r D a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hw : w = a⁻¹ * b⁻¹ * s)
    (henergy : α ^ 2 * w ^ 2 ≤ r ^ 2 * (D / a) * (D / b)) :
    α ^ 2 * s ^ 2 ≤ r ^ 2 * D ^ 2 * (a * b) := by
  have hh := mul_le_mul_of_nonneg_right henergy (sq_nonneg (a * b))
  rw [hw] at hh
  convert hh using 1 <;> field_simp

theorem sparse_pair_coverage_size_bound {n : ℕ}
    (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (S : ∀ i, Finset (ZMod (p i)))
    (hS : ∀ i, (S i).Nonempty) (hSp : ∀ i, (S i).card < p i)
    (hp : ∀ i, (100 : ℝ) ≤ p i)
    (hlo : ∀ i, (1 / 3 : ℝ) ≤ residueDensity (S i))
    (hhi : ∀ i, residueDensity (S i) ≤ 2 / 3)
    (ε : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000)
    (hL1 : ∀ i, (p i : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (S i) b‖ ≤ ε ^ 2)
    (L : ℝ) (hL : 1 ≤ L) (hH : (∑ i, (p i : ℝ)⁻¹) ≤ L)
    (K : ℕ) (hK : 1000 * L ≤ K)
    {ι κ : Type*} (A : Finset ι) (B : Finset κ) (hA : A.Nonempty) (hB : B.Nonempty)
    (a : ι → ∀ i, ZMod (p i)) (b : κ → ∀ i, ZMod (p i))
    (ha : ∀ x ∈ A, ∀ i, a x i ∈ S i)
    (hb : ∀ y ∈ B, ∀ i, b y i ∈ Finset.univ \ S i)
    (α D c X T : ℝ) (hα : 0 ≤ α) (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hX : 0 ≤ X) (hT : 0 ≤ T)
    (hEA : α * countingVectorNorm (lowModeVector (2 * K)
      (averagedCoordinates A (fun x => tensorPointCoordinates p S (a x)))) ^ 2 ≤ D / A.card)
    (hEB : α * countingVectorNorm (lowModeVector (2 * K)
      (averagedCoordinates B (fun y => tensorPointCoordinates p
        (fun i => Finset.univ \ S i) (b y)))) ^ 2 ≤ D / B.card)
    (hcover : c * (∏ i, sparseKernelUnitFactor (p i)
        (((largeTransformSpectrum (normalizedResidueTransform (S i))).card : ℝ) / p i)) * X ≤
      T * ∑ x ∈ A, ∑ y ∈ B, sparseSubsetWeight p S K (fun i => a x i - b y i)) :
    let U := ∏ i, sparseKernelUnitFactor (p i)
      (((largeTransformSpectrum (normalizedResidueTransform (S i))).card : ℝ) / p i)
    c * U * X * α ^ 2 ≤
      T * (2 * U * Real.exp (-(8 / 5) * ∑ i, (p i : ℝ)⁻¹)) * D ^ 2 := by
  intro U
  have hmA : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hmB : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  obtain ⟨hU, _, he⟩ := sparse_pair_average_energy_budget p S hS hSp hp hlo hhi
    ε hε hεsmall hL1 L hL hH K hK A B a b ha hb α (D / A.card) (D / B.card)
      hα (div_nonneg hD hmA.le) hEA hEB
  have hAsize := constant_mode_card_bound α D A.card _ hα hmA
    (lowMode_tensor_energy_one_le p S A hA a (2 * K)) hEA
  have hBsize := constant_mode_card_bound α D B.card _ hα hmB
    (lowMode_tensor_energy_one_le p (fun i => Finset.univ \ S i) B hB b (2 * K)) hEB
  have hsize : α ^ 2 * ((A.card : ℝ) * B.card) ≤ D ^ 2 := by
    have hh := mul_le_mul hAsize hBsize (mul_nonneg hα hmB.le) hD
    nlinarith only [hh]
  apply coverage_energy_size_bound _ c U X α T _ D ((A.card : ℝ) * B.card)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sparseSubsetWeight_nonneg p S K _)
    hc hU.le hX hα hT (by positivity) hD hcover _ hsize
  exact normalized_pair_energy_bound _ _ _ _ _ _ _ hmA hmB rfl he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterScheduleRoles.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

abbrev CharacterCell (k : ℕ) := Fin k ⊕ ((Fin k × Bool) ⊕ Unit)
abbrev CharacterRole (k : ℕ) := Bool × Option (CharacterCell k)

def characterPositiveRole (k : ℕ) : Option (CharacterCell k) → CopyScheduleRole
  | none => .word
  | some (.inl j) => .pivot j.val
  | some (.inr (.inl (j, _))) => .anchor j.val
  | some (.inr (.inr _)) => .outside

def characterRole (k : ℕ) : CharacterRole k → CopyScheduleRole :=
  signedAtomRole (characterPositiveRole k)

def characterCellSize {k : ℕ} (r : Fin k → ℕ) (f : ℕ) : CharacterCell k → ℕ
  | .inl j => r j
  | .inr (.inl _) => 1
  | .inr (.inr _) => f

def characterSize {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ) : CharacterRole k → ℕ :=
  fun v => initialWordSize (m + 1) (characterCellSize r f) v.2

def characterPivotAtom {k : ℕ} (j : Fin k) : CharacterRole k :=
  (true, some (.inl j))

def characterAnchorAtom {k : ℕ} (j : Fin k) (b : Bool) : CharacterRole k :=
  (true, some (.inr (.inl (j, b))))

@[simp] theorem characterRole_word (k : ℕ) : characterRole k (true, none) = .word := rfl
@[simp] theorem characterRole_pivot {k : ℕ} (j : Fin k) :
    characterRole k (characterPivotAtom j) = .pivot j.val := rfl
@[simp] theorem characterRole_anchor {k : ℕ} (j : Fin k) (b : Bool) :
    characterRole k (characterAnchorAtom j b) = .anchor j.val := rfl

@[simp] theorem characterSize_word {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ) :
    characterSize m r f (true, none) = m + 1 := rfl
@[simp] theorem characterSize_pivot {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ) (j : Fin k) :
    characterSize m r f (characterPivotAtom j) = r j := rfl
@[simp] theorem characterSize_anchor {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (j : Fin k) (b : Bool) : characterSize m r f (characterAnchorAtom j b) = 1 := rfl

noncomputable def characterWordEquiv {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ) :
    Fin (m + 1) ≃ {i : Σ v, Fin (characterSize m r f v) // characterRole k i.1 = .word} :=
  Equiv.ofBijective (fun t => ⟨⟨(true, none), t⟩, rfl⟩) (by
    constructor
    · intro a b h
      have hs : (⟨(true, none), a⟩ : Σ v, Fin (characterSize m r f v)) = ⟨(true, none), b⟩ :=
        congrArg Subtype.val h
      cases hs
      rfl
    · rintro ⟨⟨⟨b, c⟩, t⟩, ht⟩
      cases b with
      | false => simp [characterRole, signedAtomRole] at ht
      | true =>
        cases c with
        | none => exact ⟨t, rfl⟩
        | some c =>
          rcases c with j | a | u <;>
            simp [characterRole, signedAtomRole, characterPositiveRole] at ht)

theorem characterPivotAtom_unique {k : ℕ} (j : Fin k) (v : CharacterRole k)
    (hv : characterRole k v = .pivot j.val) : v = characterPivotAtom j := by
  rcases v with ⟨b, c⟩
  cases b with
  | false => simp [characterRole, signedAtomRole] at hv
  | true =>
    cases c with
    | none => simp [characterRole, signedAtomRole, characterPositiveRole] at hv
    | some c =>
      rcases c with i | a | u
      · have hi : i = j := Fin.ext (CopyScheduleRole.pivot.inj hv)
        subst i
        rfl
      · simp [characterRole, signedAtomRole, characterPositiveRole] at hv
      · simp [characterRole, signedAtomRole, characterPositiveRole] at hv


noncomputable def characterPivot {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (hr : ∀ j, 0 < r j) (j : ℕ) : Σ v, Fin (characterSize m r f v) :=
  if h : j < k then ⟨characterPivotAtom ⟨j, h⟩, ⟨0, hr ⟨j, h⟩⟩⟩
  else ⟨(true, none), ⟨0, Nat.succ_pos m⟩⟩

@[simp] theorem characterPivot_role {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (hr : ∀ j, 0 < r j) (j : ℕ) (hj : j < k) :
    characterRole k (characterPivot m r f hr j).1 = .pivot j := by
  simp [characterPivot, hj]

def characterAnchor {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (j : Fin k) (b : Bool) : Σ v, Fin (characterSize m r f v) :=
  ⟨characterAnchorAtom j b, ⟨0, Nat.zero_lt_one⟩⟩

@[simp] theorem characterAnchor_role {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (j : Fin k) (b : Bool) : characterRole k (characterAnchor m r f j b).1 = .anchor j.val := rfl

theorem characterAnchor_ne {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ) (j : Fin k) :
    characterAnchor m r f j false ≠ characterAnchor m r f j true := by
  intro h
  have he := congrArg (fun i => i.1) h
  simp only [characterAnchor, characterAnchorAtom, Prod.mk.injEq, Option.some.injEq,
    Sum.inr.injEq, Sum.inl.injEq, true_and] at he
  exact Bool.false_ne_true he

theorem characterSchedule_matching {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (n : ℕ)
    (e : Equiv.Perm (CopyScheduleH
      (fun i : Σ v, Fin (characterSize m r f v) => characterRole k i.1) n))
    (h : CopyScheduleH
      (fun i : Σ v, Fin (characterSize m r f v) => characterRole k i.1) n) :
    signedAtomCharacter (initialWordSize (m + 1) (characterCellSize r f)) χ
        (copyScheduleOrigin n (e h).val) =
      signedAtomCharacter (initialWordSize (m + 1) (characterCellSize r f)) χ
        (copyScheduleOrigin n h.val) :=
  signedAtomCharacter_matching (characterPositiveRole k)
    (initialWordSize (m + 1) (characterCellSize r f)) χ n e h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterHCoordinates.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem surviving_anchor_is_reserved {I : Type*} (role : I → CopyScheduleRole)
    (n k : ℕ) (v : CopyScheduleVertex I n)
    (hv : CopyScheduleSurvives role n v) (ha : copyScheduleRole role n v = .anchor k) :
    n ≤ k ∧ ∃ i, role i = .anchor k ∧ v = copyScheduleOutside n i := by
  induction n with
  | zero => exact ⟨Nat.zero_le _, v, ha, rfl⟩
  | succ n ih =>
    cases v with
    | inl q =>
      rcases q with ⟨b, v⟩
      change (copyScheduleRole role n v).afterCopy b = .anchor k at ha
      cases h : copyScheduleRole role n v <;> cases b <;>
        simp [h, CopyScheduleRole.afterCopy] at ha
    | inr v =>
      change copyScheduleRole role n v = .anchor k at ha
      obtain ⟨hn, i, hi, he⟩ := ih v hv.1 ha
      have hne : n ≠ k := by
        have hh := hv.2.1
        change (copyScheduleRole role n v).copiedAt n = false at hh
        rw [ha] at hh
        change decide (n = k) = false at hh
        exact of_decide_eq_false hh
      exact ⟨by omega, i, hi, congrArg Sum.inr he⟩

theorem characterRole_word_unique {k : ℕ} (i : CharacterRole k)
    (hi : characterRole k i = .word) : i = (true, none) := by
  rcases i with ⟨b, c⟩
  cases b with
  | false => simp [characterRole, signedAtomRole] at hi
  | true =>
    cases c with
    | none => rfl
    | some c =>
      rcases c with j | ⟨j, b⟩ | u <;>
        simp [characterRole, signedAtomRole, characterPositiveRole] at hi

theorem characterRole_pivot_exists {k j : ℕ} (i : CharacterRole k)
    (hi : characterRole k i = .pivot j) : ∃ t : Fin k, t.val = j ∧ i = characterPivotAtom t := by
  rcases i with ⟨b, c⟩
  cases b with
  | false => simp [characterRole, signedAtomRole] at hi
  | true =>
    cases c with
    | none => simp [characterRole, signedAtomRole, characterPositiveRole] at hi
    | some c =>
      rcases c with t | ⟨t, b⟩ | u
      · exact ⟨t, CopyScheduleRole.pivot.inj hi, rfl⟩
      · simp [characterRole, signedAtomRole, characterPositiveRole] at hi
      · simp [characterRole, signedAtomRole, characterPositiveRole] at hi

theorem characterRole_anchor_exists {k j : ℕ} (i : CharacterRole k)
    (hi : characterRole k i = .anchor j) :
    ∃ t : Fin k, ∃ b : Bool, t.val = j ∧ i = characterAnchorAtom t b := by
  rcases i with ⟨b, c⟩
  cases b with
  | false => simp [characterRole, signedAtomRole] at hi
  | true =>
    cases c with
    | none => simp [characterRole, signedAtomRole, characterPositiveRole] at hi
    | some c =>
      rcases c with t | ⟨t, b⟩ | u
      · simp [characterRole, signedAtomRole, characterPositiveRole] at hi
      · exact ⟨t, b, CopyScheduleRole.anchor.inj hi, rfl⟩
      · simp [characterRole, signedAtomRole, characterPositiveRole] at hi

abbrev CharacterHIndex (k n : ℕ) := (Fin n → Bool) ⊕ ({j : Fin k // n < j.val} ⊕ Bool)

noncomputable def characterHCoordinate {k n : ℕ} (hn : n < k) :
    CharacterHIndex k n → CopyScheduleH (characterRole k) n
  | .inl t => scheduledWordH (characterRole k) n t ⟨(true, none), rfl⟩
  | .inr (.inl j) => ⟨copySchedulePositive n (characterPivotAtom j.val),
      copyScheduleSurvives_positive _ _ j.val.val (characterRole_pivot _) n j.property.le,
      by rw [copyScheduleRole_positive _ _ j.val.val (characterRole_pivot _)];
         simpa only [CopyScheduleRole.copiedAt, decide_eq_true_eq] using j.property⟩
  | .inr (.inr b) => ⟨copyScheduleOutside n (characterAnchorAtom ⟨n, hn⟩ b),
      copyScheduleSurvives_reserved _ _ n (characterRole_anchor _ _) n le_rfl,
      by rw [copyScheduleRole_outside, characterRole_anchor];
         simp only [CopyScheduleRole.copiedAt, decide_true]⟩

@[simp] theorem characterHCoordinate_role {k n : ℕ} (hn : n < k) (x : CharacterHIndex k n) :
    copyScheduleRole (characterRole k) n (characterHCoordinate hn x).val =
      match x with
      | .inl _ => .word
      | .inr (.inl j) => .pivot j.val.val
      | .inr (.inr _) => .anchor n := by
  rcases x with t | (j | b)
  · exact copyScheduleRole_path _ _ rfl n t
  · exact copyScheduleRole_positive _ _ j.val.val (characterRole_pivot _) n
  · exact copyScheduleRole_outside _ n _

@[simp] theorem characterHCoordinate_origin {k n : ℕ} (hn : n < k) (x : CharacterHIndex k n) :
    copyScheduleOrigin n (characterHCoordinate hn x).val =
      match x with
      | .inl _ => (true, none)
      | .inr (.inl j) => characterPivotAtom j.val
      | .inr (.inr b) => characterAnchorAtom ⟨n, hn⟩ b := by
  rcases x with t | (j | b)
  · exact copyScheduleOrigin_path n t _
  · exact copyScheduleOrigin_positive n _
  · exact copyScheduleOrigin_outside n _

theorem characterHCoordinate_injective {k n : ℕ} (hn : n < k) :
    Function.Injective (characterHCoordinate hn) := by
  intro x y h
  have hr := congrArg (fun h : CopyScheduleH (characterRole k) n =>
    copyScheduleRole (characterRole k) n h.val) h
  simp only [characterHCoordinate_role] at hr
  rcases x with t | (j | b) <;> rcases y with u | (l | c)
  · have ht := @copySchedulePath_injective (CharacterRole k) n (t, (true, none))
      (u, (true, none)) (congrArg Subtype.val h)
    exact congrArg Sum.inl (congrArg Prod.fst ht)
  · cases hr
  · cases hr
  · cases hr
  · have he : j = l := Subtype.ext (Fin.ext (CopyScheduleRole.pivot.inj hr))
    exact congrArg (fun j => Sum.inr (Sum.inl j)) he
  · cases hr
  · cases hr
  · cases hr
  · have ho := congrArg (fun h : CopyScheduleH (characterRole k) n =>
      copyScheduleOrigin n h.val) h
    simp only [characterHCoordinate_origin, characterAnchorAtom, Prod.mk.injEq,
      Option.some.injEq, Sum.inr.injEq, Sum.inl.injEq, true_and] at ho
    exact congrArg (fun b => Sum.inr (Sum.inr b)) ho

theorem characterHCoordinate_surjective {k n : ℕ} (hn : n < k) :
    Function.Surjective (characterHCoordinate hn) := by
  intro h
  cases hr : copyScheduleRole (characterRole k) n h.val with
  | word =>
    obtain ⟨t, i, hi, he⟩ := surviving_word_is_path _ n h.val h.property.1 hr
    have hi' := characterRole_word_unique i hi
    subst i
    exact ⟨.inl t, Subtype.ext he.symm⟩
  | pivot j =>
    obtain ⟨_, i, hi, he⟩ := surviving_pivot_is_positive _ n j h.val h.property.1 hr
    obtain ⟨t, ht, rfl⟩ := characterRole_pivot_exists i hi
    have hnj : n < j := by
      have hh := h.property.2
      rw [hr] at hh
      simpa only [CopyScheduleRole.copiedAt, decide_eq_true_eq] using hh
    refine ⟨.inr (.inl ⟨t, by omega⟩), Subtype.ext he.symm⟩
  | anchor j =>
    obtain ⟨_, i, hi, he⟩ := surviving_anchor_is_reserved _ n j h.val h.property.1 hr
    obtain ⟨t, b, ht, rfl⟩ := characterRole_anchor_exists i hi
    have hnj : n = j := by
      have hh := h.property.2
      rw [hr] at hh
      simpa only [CopyScheduleRole.copiedAt, decide_eq_true_eq] using hh
    have ht' : t = ⟨n, hn⟩ := Fin.ext (ht.trans hnj.symm)
    subst t
    exact ⟨.inr (.inr b), Subtype.ext he.symm⟩
  | outside =>
    have hh := h.property.2
    rw [hr] at hh
    cases hh

noncomputable def characterHEquiv {k n : ℕ} (hn : n < k) :
    CharacterHIndex k n ≃ CopyScheduleH (characterRole k) n :=
  Equiv.ofBijective (characterHCoordinate hn)
    ⟨characterHCoordinate_injective hn, characterHCoordinate_surjective hn⟩


theorem character_H_product {k n : ℕ} (hn : n < k) {M : Type*} [CommMonoid M]
    (w : CharacterRole k → M) :
    (∏ h : CopyScheduleH (characterRole k) n, w (copyScheduleOrigin n h.val)) =
      w (true, none) ^ (2 ^ n) *
        ((∏ j : {j : Fin k // n < j.val}, w (characterPivotAtom j.val)) *
          ∏ b : Bool, w (characterAnchorAtom ⟨n, hn⟩ b)) := by
  rw [← (characterHEquiv hn).prod_comp]
  change (∏ x : CharacterHIndex k n,
    w (copyScheduleOrigin n (characterHCoordinate hn x).val)) = _
  simp only [characterHCoordinate_origin, Fintype.prod_sum_type, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterHBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators
open Filter

theorem character_H_card_le {k n : ℕ} (hn : n < k) :
    Fintype.card (CopyScheduleH (characterRole k) n) ≤ 2 ^ n + k + 2 := by
  rw [← Fintype.card_congr (characterHEquiv hn)]
  change Fintype.card ((Fin n → Bool) ⊕ ({j : Fin k // n < j.val} ⊕ Bool)) ≤ _
  simp only [Fintype.card_sum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h := Fintype.card_subtype_le (fun j : Fin k => n < j.val)
  simp only [Fintype.card_fin] at h
  omega

theorem character_H_sum {k n : ℕ} (hn : n < k) (w : CharacterRole k → ℝ) :
    (∑ h : CopyScheduleH (characterRole k) n, w (copyScheduleOrigin n h.val)) =
      (2 : ℝ) ^ n * w (true, none) +
        ((∑ j : {j : Fin k // n < j.val}, w (characterPivotAtom j.val)) +
          ∑ b : Bool, w (characterAnchorAtom ⟨n, hn⟩ b)) := by
  rw [← (characterHEquiv hn).sum_comp]
  change (∑ x : CharacterHIndex k n,
    w (copyScheduleOrigin n (characterHCoordinate hn x).val)) = _
  simp only [characterHCoordinate_origin, Fintype.sum_sum_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]


theorem character_H_product_bounds {k n : ℕ} (hn : n < k)
    (w : CharacterRole k → ℝ) (lo hi : CharacterRole k → ℕ)
    (c : ℝ) (hc : 0 ≤ c)
    (hlo : ∀ i, Real.exp (w i - c) ≤ lo i)
    (hhi : ∀ i, (hi i : ℝ) ≤ Real.exp (w i + c)) :
    let T := (2 : ℝ) ^ n * w (true, none) +
      ((∑ j : {j : Fin k // n < j.val}, w (characterPivotAtom j.val)) +
        ∑ b : Bool, w (characterAnchorAtom ⟨n, hn⟩ b))
    let C := ((2 : ℝ) ^ k + k + 2) * c
    Real.exp (T - C) ≤
      (∏ h : CopyScheduleH (characterRole k) n, lo (copyScheduleOrigin n h.val) : ℕ) ∧
    (∏ h : CopyScheduleH (characterRole k) n, hi (copyScheduleOrigin n h.val) : ℕ) ≤
      Real.exp (T + C) := by
  intro T C
  have hcard : (Fintype.card (CopyScheduleH (characterRole k) n) : ℝ) ≤
      (2 : ℝ) ^ k + k + 2 := by
    have h : (Fintype.card (CopyScheduleH (characterRole k) n) : ℝ) ≤
        (2 : ℝ) ^ n + k + 2 := by exact_mod_cast character_H_card_le hn
    have hp : (2 : ℝ) ^ n ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hn.le
    linarith
  have hcost := mul_le_mul_of_nonneg_right hcard hc
  have hsum : (∑ h : CopyScheduleH (characterRole k) n,
      w (copyScheduleOrigin n h.val)) = T := character_H_sum hn w
  constructor
  · calc
      Real.exp (T - C) ≤ Real.exp (T - Fintype.card (CopyScheduleH (characterRole k) n) * c) :=
        Real.exp_le_exp.mpr (by dsimp [C] at hcost ⊢; linarith)
      _ = ∏ h : CopyScheduleH (characterRole k) n, Real.exp (w (copyScheduleOrigin n h.val) - c) := by
        rw [← Real.exp_sum, Finset.sum_sub_distrib, hsum]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by
        rw [Nat.cast_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun i _ => hlo _)
  · calc
      _ ≤ ∏ h : CopyScheduleH (characterRole k) n, Real.exp (w (copyScheduleOrigin n h.val) + c) := by
        rw [Nat.cast_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hhi _)
      _ = Real.exp (T + Fintype.card (CopyScheduleH (characterRole k) n) * c) := by
        rw [← Real.exp_sum, Finset.sum_add_distrib, hsum]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Real.exp (T + C) := Real.exp_le_exp.mpr (by dsimp [C] at hcost ⊢; linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterCompletedFiniteFactors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Set
open scoped Classical

theorem character_completed_finite_factors (χ : PrimitiveComplexCharacter)
    (hfinite : (complexCharacterZeros χ).Finite) :
    ∃ g : ℂ → ℂ, (∀ s, AnalyticAt ℂ g s) ∧ (∀ s, g s ≠ 0) ∧
      ∀ s, χ.completed s = finiteZeroPolynomial χ.completed hfinite.toFinset s * g s := by
  obtain ⟨g, hg, he, hgne⟩ := remove_finite_analytic_zeros χ.completed
    χ.completed_analytic χ.completed_order_ne_top hfinite.toFinset
  refine ⟨g, hg, ?_, he⟩
  intro s
  by_cases hs : s ∈ hfinite.toFinset
  · exact hgne s hs
  · intro hzero
    have hc : χ.completed s = 0 := by rw [he, hzero, mul_zero]
    exact hs (hfinite.mem_toFinset.mpr ((χ.completed_zero_iff s).mp hc))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterCompletedFiniteBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators Classical

theorem completed_logDeriv_bounded_of_finite_zeros (χ : PrimitiveComplexCharacter)
    (hfinite : (complexCharacterZeros χ).Finite) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ s : ℂ, R ≤ s.re →
      ‖logDeriv χ.completed s‖ ≤ C := by
  obtain ⟨g, hg, hgne, he⟩ := character_completed_finite_factors χ hfinite
  obtain ⟨A, hA, hgrowth⟩ := character_completed_log_growth χ
  let S := hfinite.toFinset
  obtain ⟨c, hc⟩ := finite_zero_quotient_logDeriv_constant χ.completed g S hg hgne he A hA hgrowth
  obtain ⟨R, hR⟩ := exists_nat_gt (∑ z ∈ S, ‖z‖)
  let D : ℝ := ∑ z ∈ S, (analyticOrderNatAt χ.completed z : ℝ)
  have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  refine ⟨(R : ℝ) + 1, ‖c‖ + D + 1, by positivity, by positivity, ?_⟩
  intro s hs
  have hdist (z : ℂ) (hz : z ∈ S) : 1 ≤ ‖s - z‖ := by
    have hzR : ‖z‖ ≤ (R : ℝ) :=
      (Finset.single_le_sum (fun w _ => norm_nonneg w) hz).trans hR.le
    have ha := abs_re_le_norm (s - z)
    have hb := (le_abs_self z.re).trans (abs_re_le_norm z)
    have hh := le_abs_self ((s - z).re)
    simp only [sub_re] at ha hh
    linarith
  have hsnot : s ∉ S := by
    intro hz
    have hh := hdist s hz
    simp only [sub_self, norm_zero] at hh
    linarith
  have hsum : ‖∑ z ∈ S, (analyticOrderNatAt χ.completed z : ℂ) / (s - z)‖ ≤ D := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro z hz
    rw [norm_div, Complex.norm_natCast]
    exact div_le_self (Nat.cast_nonneg _) (hdist z hz)
  have hfun : χ.completed = fun z => finiteZeroPolynomial χ.completed S z * g z := funext he
  have hsplit : logDeriv χ.completed s = logDeriv (finiteZeroPolynomial χ.completed S) s + logDeriv g s := by
    conv_lhs => rw [hfun]
    exact logDeriv_fun_mul s (finiteZeroPolynomial_ne_zero χ.completed S s hsnot) (hgne s)
      (finiteZeroPolynomial_analytic χ.completed S s).differentiableAt (hg s).differentiableAt
  rw [hsplit, hc s, finiteZeroPolynomial_logDeriv χ.completed S s hsnot]
  exact (norm_add_le _ _).trans (by linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PrimeMomentFactors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem prime_moment_factorial_bound (J k : ℕ) (a : ℝ) (hJ : 0 < J)
    (hk : (k : ℝ) ≤ Real.exp a * J) :
    2 * (k.factorial : ℝ) / (J : ℝ) ^ k ≤ 2 * Real.exp ((k : ℝ) * a) := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hk k
  rw [mul_pow, ← Real.exp_nat_mul] at hp
  apply (div_le_iff₀ (pow_pos hJ0 _)).mpr
  nlinarith only [hfac, hp]

theorem prime_moment_square_factor_bound (J Z k l I : ℕ) (a t C : ℝ)
    (hJ : 0 < J) (hk : (k : ℝ) ≤ Real.exp (a - t) * J)
    (hZ : (Z : ℝ) ≤ Real.exp t) (hZ1 : 1 ≤ Z)
    (hI : (I : ℝ) ≤ Real.exp C) :
    (2 * (k.factorial : ℝ) / (J : ℝ) ^ k) *
      ((I : ℝ) * (2 : ℝ) ^ (2 * l)) * ((Z ^ k + 1 : ℕ) : ℝ) ≤
      Real.exp (2 + C + 2 * l + (k : ℝ) * a) := by
  have hfac := prime_moment_factorial_bound J k (a - t) hJ hk
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow2 : (2 : ℝ) ^ (2 * l) ≤ Real.exp (2 * l) := by
    simpa only [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 (2 * l)
  have hZpow : ((Z ^ k + 1 : ℕ) : ℝ) ≤ 2 * Real.exp ((k : ℝ) * t) := by
    have h1 : (1 : ℝ) ≤ (Z : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hZ1)
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg Z : (0 : ℝ) ≤ Z) hZ k
    rw [← Real.exp_nat_mul] at hp
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    linarith
  calc
    _ ≤ (2 * Real.exp ((k : ℝ) * (a - t))) *
        (Real.exp C * Real.exp (2 * l)) * (2 * Real.exp ((k : ℝ) * t)) := by
      gcongr
    _ ≤ (Real.exp 1 * Real.exp ((k : ℝ) * (a - t))) *
        (Real.exp C * Real.exp (2 * l)) * (Real.exp 1 * Real.exp ((k : ℝ) * t)) := by
      gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem prime_moment_nonsquare_factor_bound (J k l I U : ℕ) (a t C A B : ℝ)
    (hJ : 0 < J) (hk : (k : ℝ) ≤ Real.exp (a - t) * J)
    (hI : (I : ℝ) ≤ Real.exp C) (hU : (U : ℝ) ≤ Real.exp B)
    (hA : 0 ≤ A) (hmass : A ≤ Real.exp B) :
    (2 * (k.factorial : ℝ) / (J : ℝ) ^ k) *
      ((I : ℝ) * (2 : ℝ) ^ (2 * l)) *
      ((8 * (U : ℝ) ^ (2 * l)) * A ^ (2 * l)) ≤
      Real.exp (4 + C + 2 * l + 4 * l * B + (k : ℝ) * (a - t)) := by
  have hfac := prime_moment_factorial_bound J k (a - t) hJ hk
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 3
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one,
      show (2 : ℝ) ^ 3 = 8 by norm_num] using hh
  have hfac' : 2 * (k.factorial : ℝ) / (J : ℝ) ^ k ≤
      Real.exp 1 * Real.exp ((k : ℝ) * (a - t)) :=
    hfac.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _))
  have hpow2 : (2 : ℝ) ^ (2 * l) ≤ Real.exp (2 * l) := by
    simpa only [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 (2 * l)
  have hUp := pow_le_pow_left₀ (Nat.cast_nonneg U : (0 : ℝ) ≤ U) hU (2 * l)
  have hAp := pow_le_pow_left₀ hA hmass (2 * l)
  rw [← Real.exp_nat_mul] at hUp hAp
  calc
    _ ≤ (Real.exp 1 * Real.exp ((k : ℝ) * (a - t))) *
        (Real.exp C * Real.exp (2 * l)) *
        ((Real.exp 3 * Real.exp ((2 * l : ℕ) * B)) * Real.exp ((2 * l : ℕ) * B)) := by
      gcongr
    _ = _ := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      simp only [← Real.exp_add]
      congr 1
      ring

theorem prime_moment_sampling_ratio (C T : ℝ) (J k : ℕ)
    (hC : 0 ≤ C) (hT : 1 ≤ T)
    (hJ : Real.exp T ≤ C * T * J)
    (hk : (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ)) :
    (k : ℝ) ≤ Real.exp (2 * C + 3 * Real.log T - T) * J := by
  have hT0 : 0 < T := by linarith
  have hkT : (k : ℝ) ≤ 2 * T := by
    apply hk.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hT (show (3 / 5 : ℝ) ≤ 1 by norm_num)
  have hconst : 2 * C ≤ Real.exp (2 * C) := by linarith [Real.add_one_le_exp (2 * C)]
  have hpower : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ hT (by omega)
  have hbound : 2 * C * T ^ 2 ≤ Real.exp (2 * C + 3 * Real.log T) := by
    calc
      _ ≤ Real.exp (2 * C) * T ^ 3 := mul_le_mul hconst hpower (by positivity) (Real.exp_nonneg _)
      _ = _ := by
        have hx : Real.exp (3 * Real.log T) = T ^ 3 := by
          calc
            _ = Real.exp ((3 : ℕ) * Real.log T) := by norm_num
            _ = (Real.exp (Real.log T)) ^ 3 := Real.exp_nat_mul _ _
            _ = _ := by rw [Real.exp_log hT0]
        rw [Real.exp_add, hx]
  have hscaled : (k : ℝ) * Real.exp T ≤ Real.exp (2 * C + 3 * Real.log T) * J := by
    calc
      _ ≤ (k : ℝ) * (C * T * J) := mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg _)
      _ ≤ (2 * T) * (C * T * J) := mul_le_mul_of_nonneg_right hkT (by positivity)
      _ = (2 * C * T ^ 2) * J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg _)
  have heq : (Real.exp (2 * C + 3 * Real.log T - T) * J) * Real.exp T =
      Real.exp (2 * C + 3 * Real.log T) * J := by
    calc
      _ = (Real.exp (2 * C + 3 * Real.log T - T) * Real.exp T) * J := by ring
      _ = _ := by rw [← Real.exp_add, sub_add_cancel]
  exact (mul_le_mul_iff_left₀ (Real.exp_pos T)).mp (hscaled.trans_eq heq.symm)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PrimeMomentAsymptotics.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem eventual_prime_moment_factors (C ε : ℝ) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ J Z k l I U : ℕ, ∀ A : ℝ,
      0 < J → 1 ≤ Z → Real.exp T ≤ C * T * J →
      (Z : ℝ) ≤ Real.exp (T + 1) →
      T ^ (3 / 5 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (I : ℝ) ≤ Real.exp (C * T) → (U : ℝ) ≤ Real.exp (C * T) →
      0 ≤ A → A ≤ Real.exp (C * T) →
      ((2 * (k.factorial : ℝ) / (J : ℝ) ^ k) *
        ((I : ℝ) * (2 : ℝ) ^ (2 * l)) * ((Z ^ k + 1 : ℕ) : ℝ) ≤
        (Real.exp (ε * T ^ (9999999 / 10000000 : ℝ))) ^ (2 * l)) ∧
      ((2 * (k.factorial : ℝ) / (J : ℝ) ^ k) *
        ((I : ℝ) * (2 : ℝ) ^ (2 * l)) *
        ((8 * (U : ℝ) ^ (2 * l)) * A ^ (2 * l)) ≤
        (Real.exp (-10 * T)) ^ (2 * l)) := by
  let D := 4 * C + 10
  have hC0 : 0 ≤ C := by linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  filter_upwards [eventual_prime_product_parameter_budget D (2 * ε) hD (by positivity),
    eventual_prime_product_error_budget D hD, eventually_ge_atTop (1 : ℝ)] with T hs he hT
  intro J Z k l I U A hJ hZ1 hpop hZ hkL hkU hl1 hlL hlU hI hU hA hmass
  have hT0 : 0 ≤ T := by linarith
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hratio := prime_moment_sampling_ratio C T J k hC0 hT hpop hkU
  have hratio' : (k : ℝ) ≤ Real.exp ((2 * C + 1 + 3 * Real.log T) - (T + 1)) * J := by
    have heq : (2 * C + 1 + 3 * Real.log T) - (T + 1) = 2 * C + 3 * Real.log T - T := by ring
    simpa only [heq] using hratio
  constructor
  · apply (prime_moment_square_factor_bound J Z k l I (2 * C + 1 + 3 * Real.log T)
      (T + 1) (C * T) hJ hratio' hZ hZ1 hI).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hb := hs k l hk0 hkU hlL hlU
    have hconst : 2 + C * T ≤ D * T := by dsimp [D]; nlinarith
    have hlconst : 2 * (l : ℝ) ≤ D * l := by dsimp [D]; nlinarith
    have hkconst : (k : ℝ) * (2 * C + 1 + 3 * Real.log T) ≤
        k * (D + 3 * Real.log T) := by dsimp [D]; nlinarith
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    nlinarith only [hb, hconst, hlconst, hkconst]
  · apply (prime_moment_nonsquare_factor_bound J k l I U (2 * C + 3 * Real.log T)
      T (C * T) A (C * T) hJ hratio hI hU hA hmass).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hb := he k l hkL hl1' hlU
    have hconst : 4 + C * T ≤ D * T := by dsimp [D]; nlinarith
    have hlconst : 2 * (l : ℝ) ≤ D * l := by dsimp [D]; nlinarith
    have hlT : 4 * (l : ℝ) * (C * T) ≤ 2 * D * l * T := by
      have hh : 4 * C ≤ 2 * D := by dsimp [D]; linarith
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hl0) hT0
      nlinarith only [hmul]
    have hkconst : (k : ℝ) * (2 * C + 3 * Real.log T - T) ≤
        k * (D + 3 * Real.log T - T) := by dsimp [D]; nlinarith
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    nlinarith only [hb, hconst, hlconst, hlT, hkconst]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterDiskIndices.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Topology BigOperators Classical

noncomputable def ComplexZeroEnumeration.diskIndices {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) (R : ℝ) : Finset ℕ :=
  (Z.heightIndices (2 * R)).filter (fun i => ‖Z.zeros i‖ ≤ 2 * R)

@[simp] theorem ComplexZeroEnumeration.mem_diskIndices {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) (R : ℝ) (i : ℕ) :
    i ∈ Z.diskIndices R ↔ ‖Z.zeros i‖ ≤ 2 * R := by
  simp only [ComplexZeroEnumeration.diskIndices, Finset.mem_filter, Z.mem_heightIndices]
  exact and_iff_right_of_imp (fun h => (Complex.abs_im_le_norm _).trans h)

theorem ComplexZeroEnumeration.tendsto_diskIndices {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) : Tendsto Z.diskIndices atTop atTop := by
  apply tendsto_atTop.2
  intro S
  have hh : ∀ᶠ R : ℝ in atTop, ∀ i ∈ S, ‖Z.zeros i‖ ≤ R :=
    (Filter.eventually_all_finset S).mpr (fun i _ => eventually_ge_atTop _)
  filter_upwards [hh, eventually_ge_atTop 0] with R hR hR0
  intro i hi
  exact (Z.mem_diskIndices R i).mpr (by linarith [hR i hi])

theorem characterZeroEnumeration_disk_sum (χ : PrimitiveComplexCharacter)
    (e : ℕ ≃ CharacterZeroCopy χ) (R : ℝ) (W : ℂ → ℂ) :
    (∑ z ∈ completedDiskZeros χ R, (analyticOrderNatAt χ.completed z : ℂ) * W z) =
      ∑ i ∈ (characterZeroEnumeration χ e).diskIndices R,
        W ((characterZeroEnumeration χ e).zeros i) := by
  let Z := characterZeroEnumeration χ e
  have ho (z : ℂ) (hz : z ∈ criticalZerosUpTo χ (2 * R)) :
      analyticOrderNatAt χ.completed z = analyticOrderNatAt χ.L z :=
    (congrArg ENat.toNat (χ.L_order_eq_completed z (mem_criticalZerosUpTo.mp hz).1.1)).symm
  unfold completedDiskZeros ComplexZeroEnumeration.diskIndices
  rw [Finset.sum_filter, Finset.sum_filter]
  calc
    _ = ∑ z ∈ criticalZerosUpTo χ (2 * R),
        (analyticOrderNatAt χ.L z : ℂ) * (if ‖z‖ ≤ 2 * R then W z else 0) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [ho z hz]
      split_ifs <;> simp
    _ = _ := characterZeroEnumeration_height_sum χ e (2 * R) _

theorem completedZeroPartialFraction_index_sum (χ : PrimitiveComplexCharacter)
    (e : ℕ ≃ CharacterZeroCopy χ) (R : ℝ) (s : ℂ) :
    completedZeroPartialFraction χ R s =
      ∑ i ∈ (characterZeroEnumeration χ e).diskIndices R,
        (s - (characterZeroEnumeration χ e).zeros i)⁻¹ := by
  simpa only [completedZeroPartialFraction, div_eq_mul_inv] using
    characterZeroEnumeration_disk_sum χ e R (fun z => (s - z)⁻¹)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterScheduleCounts.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def characterActiveSlotEquiv {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ) :
    ((Σ j : Fin k, Fin (r j)) ⊕ (Fin k × Bool)) ≃
      {i : Σ v, Fin (characterSize m r f v) //
        characterRole k i.1 ≠ .word ∧ characterRole k i.1 ≠ .outside} := by
  let toSlot : ((Σ j : Fin k, Fin (r j)) ⊕ (Fin k × Bool)) →
      {i : Σ v, Fin (characterSize m r f v) //
        characterRole k i.1 ≠ .word ∧ characterRole k i.1 ≠ .outside} := fun x =>
    match x with
    | .inl ⟨j, t⟩ => ⟨⟨characterPivotAtom j, t⟩, by simp⟩
    | .inr (j, b) => ⟨characterAnchor m r f j b, by simp⟩
  refine Equiv.ofBijective toSlot ⟨?_, ?_⟩
  · rintro (⟨i, t⟩ | ⟨i, b⟩) (⟨j, u⟩ | ⟨j, c⟩) h
    · have hp := congrArg (fun x => x.val.1) h
      have hij : i = j := by simpa [toSlot, characterPivotAtom] using hp
      subst j
      have ht : t = u := by
        have hh := congrArg Subtype.val h
        exact eq_of_heq (Sigma.mk.inj hh).2
      subst u
      rfl
    · have hp := congrArg (fun x => x.val.1) h
      simp [toSlot, characterPivotAtom, characterAnchor, characterAnchorAtom] at hp
    · have hp := congrArg (fun x => x.val.1) h
      simp [toSlot, characterPivotAtom, characterAnchor, characterAnchorAtom] at hp
    · have hp := congrArg (fun x => x.val.1) h
      have hij : i = j ∧ b = c := by
        simpa [toSlot, characterAnchor, characterAnchorAtom] using hp
      rcases hij with ⟨rfl, rfl⟩
      rfl
  · rintro ⟨⟨⟨b, c⟩, t⟩, hw, ho⟩
    cases b with
    | false => simp [characterRole, signedAtomRole] at ho
    | true =>
      cases c with
      | none => simp at hw
      | some c =>
        rcases c with j | ⟨j, b⟩ | u
        · exact ⟨.inl ⟨j, t⟩, rfl⟩
        · refine ⟨.inr (j, b), ?_⟩
          have ht : t = (⟨0, Nat.zero_lt_one⟩ : Fin 1) := by
            apply Fin.ext
            have hlt : t.val < 1 := t.isLt
            change t.val = 0
            omega
          subst t
          rfl
        · simp [characterRole, signedAtomRole, characterPositiveRole] at ho

theorem characterActiveSlot_card {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ) :
    Fintype.card {i : Σ v, Fin (characterSize m r f v) //
      characterRole k i.1 ≠ .word ∧ characterRole k i.1 ≠ .outside} =
        (∑ j, r j) + 2 * k := by
  rw [← Fintype.card_congr (characterActiveSlotEquiv m r f)]
  simp [Fintype.card_sigma, Nat.mul_comm]

theorem characterNonbulkH_card {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f n : ℕ) :
    Fintype.card (ScheduledNonbulkH
      (fun i : Σ v, Fin (characterSize m r f v) => characterRole k i.1) n) ≤
        2 ^ n * ((∑ j, r j) + 2 * k) := by
  simpa only [characterActiveSlot_card] using
    scheduledNonbulkH_card_active
      (fun i : Σ v, Fin (characterSize m r f v) => characterRole k i.1) n

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterSelectedBulk.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

def characterBulk {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ) :
    Fin m ↪ (Σ v, Fin (characterSize m r f v)) where
  toFun i := ⟨(true, none), i.succ⟩
  inj' := by
    intro i j h
    have ht : i.succ = j.succ := eq_of_heq (Sigma.mk.inj h).2
    exact Fin.succ_injective m ht

def characterTop {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ) :
    Σ v, Fin (characterSize m r f v) := ⟨(true, none), ⟨0, Nat.succ_pos m⟩⟩

@[simp] theorem characterBulk_role {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (i : Fin m) : characterRole k (characterBulk m r f i).1 = .word := rfl

@[simp] theorem characterTop_role {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ) :
    characterRole k (characterTop m r f).1 = .word := rfl

theorem character_word_not_bulk {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (i : Σ v, Fin (characterSize m r f v))
    (hw : characterRole k i.1 = .word) (hb : i ∉ Set.range (characterBulk m r f)) :
    i = characterTop m r f := by
  obtain ⟨t, ht⟩ := (characterWordEquiv m r f).surjective ⟨i, hw⟩
  have hti : (⟨(true, none), t⟩ : Σ v, Fin (characterSize m r f v)) = i :=
    congrArg Subtype.val ht
  rw [← hti] at hb ⊢
  by_cases hz : t = 0
  · subst t
    rfl
  · obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hz
    subst t
    exact False.elim (hb ⟨j, rfl⟩)

theorem character_original_nonbulk_card {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ) :
    Fintype.card {i : Σ v, Fin (characterSize m r f v) //
      i ∉ Set.range (characterBulk m r f) ∧ characterRole k i.1 ≠ .outside} ≤
        1 + ((∑ j, r j) + 2 * k) := by
  let A := {i : Σ v, Fin (characterSize m r f v) //
    characterRole k i.1 ≠ .word ∧ characterRole k i.1 ≠ .outside}
  let g : {i : Σ v, Fin (characterSize m r f v) //
      i ∉ Set.range (characterBulk m r f) ∧ characterRole k i.1 ≠ .outside} → Option A :=
    fun i => if h : characterRole k i.val.1 = .word then none
      else some ⟨i.val, h, i.property.2⟩
  have hg : Function.Injective g := by
    intro i j h
    by_cases hi : characterRole k i.val.1 = .word
    · by_cases hj : characterRole k j.val.1 = .word
      · apply Subtype.ext
        exact (character_word_not_bulk m r f i.val hi i.property.1).trans
          (character_word_not_bulk m r f j.val hj j.property.1).symm
      · simp [g, hi, hj] at h
    · by_cases hj : characterRole k j.val.1 = .word
      · simp [g, hi, hj] at h
      · have hh := Option.some.inj (show
          some (⟨i.val, hi, i.property.2⟩ : A) = some ⟨j.val, hj, j.property.2⟩ by
            simpa only [g, dite_eq_right hi, dite_eq_right hj] using h)
        exact Subtype.ext (congrArg (fun x : A => x.val) hh)
  have hc := Fintype.card_le_of_injective g hg
  simpa only [Fintype.card_option, A, characterActiveSlot_card, Nat.add_comm] using hc

theorem character_selected_nonbulk_card {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f n : ℕ) :
    Fintype.card (SelectedNonbulkH
      (fun i : Σ v, Fin (characterSize m r f v) => characterRole k i.1)
      n m (characterBulk m r f) (characterBulk_role m r f)) ≤
        2 ^ n * (1 + ((∑ j, r j) + 2 * k)) :=
by
  have h := selectedNonbulkH_card_active
    (fun i : Σ v, Fin (characterSize m r f v) => characterRole k i.1)
    n m (characterBulk m r f) (characterBulk_role m r f)
  have hc := character_original_nonbulk_card m r f
  simp only [← Nat.card_eq_fintype_card] at h hc ⊢
  exact h.trans (Nat.mul_le_mul_left _ hc)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterFullPrimeCells.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators


noncomputable def characterFullPrimeCells {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (Q : Fin (m + 1) → Finset ℕ)
    (R : (v : CharacterCell k) → Fin (characterCellSize r f v) → Finset ℕ) :
    (Σ v, Fin (characterSize m r f v)) → Finset ℕ
  | ⟨(_, none), i⟩ => Q i
  | ⟨(_, some v), i⟩ => R v i

@[simp] theorem characterFullPrimeCells_bulk {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (Q : Fin (m + 1) → Finset ℕ)
    (R : (v : CharacterCell k) → Fin (characterCellSize r f v) → Finset ℕ) (i : Fin m) :
    characterFullPrimeCells m r f Q R (characterBulk m r f i) = Q i.succ := rfl

@[simp] theorem characterFullPrimeCells_top {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (Q : Fin (m + 1) → Finset ℕ)
    (R : (v : CharacterCell k) → Fin (characterCellSize r f v) → Finset ℕ) :
    characterFullPrimeCells m r f Q R (characterTop m r f) = Q 0 := rfl

@[simp] theorem characterFullPrimeCells_anchor {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (Q : Fin (m + 1) → Finset ℕ)
    (R : (v : CharacterCell k) → Fin (characterCellSize r f v) → Finset ℕ)
    (j : Fin k) (b : Bool) :
    characterFullPrimeCells m r f Q R (characterAnchor m r f j b) =
      R (.inr (.inl (j, b))) ⟨0, by change 0 < 1; omega⟩ := rfl

theorem characterFullPrimeCells_subset {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (P : Finset ℕ) (Q : Fin (m + 1) → Finset ℕ)
    (R : (v : CharacterCell k) → Fin (characterCellSize r f v) → Finset ℕ)
    (hQ : ∀ i, Q i ⊆ P) (hR : ∀ v i, R v i ⊆ P) :
    ∀ i, characterFullPrimeCells m r f Q R i ⊆ P := by
  rintro ⟨⟨b, v⟩, i⟩
  cases v with
  | none => exact hQ i
  | some v => exact hR v i

theorem characterFullPrimeCells_mass {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (Q : Fin (m + 1) → Finset ℕ)
    (R : (v : CharacterCell k) → Fin (characterCellSize r f v) → Finset ℕ)
    (hQ : ∀ i, 0 < ∑ p ∈ Q i, (p : ℝ)⁻¹)
    (hR : ∀ v i, 0 < ∑ p ∈ R v i, (p : ℝ)⁻¹) :
    ∀ i, 0 < ∑ p ∈ characterFullPrimeCells m r f Q R i, (p : ℝ)⁻¹ := by
  rintro ⟨⟨b, v⟩, i⟩
  cases v with
  | none => exact hQ i
  | some v => exact hR v i


theorem characterFullPrimeCells_source {k : ℕ} (m nc : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (cell : (Σ v, Fin (characterCellSize r f v)) ≃ Fin nc)
    (Q : Fin (m + 1) → Finset ℕ)
    (R : (v : CharacterCell k) → Fin (characterCellSize r f v) → Finset ℕ)
    (i : Σ v, Fin (characterSize m r f v)) :
    Fin.append
      (Fin.append Q (fun j => R (cell.symm j).1 (cell.symm j).2))
      (Fin.append Q (fun j => R (cell.symm j).1 (cell.symm j).2))
      (initialWordTupleEquiv (m + 1) nc (characterCellSize r f) cell i) =
        characterFullPrimeCells m r f Q R i := by
  rcases i with ⟨⟨b, v⟩, i⟩
  cases v with
  | none =>
    cases b with
    | false =>
      change Fin.append
        (Fin.append Q (fun j => R (cell.symm j).1 (cell.symm j).2))
        (Fin.append Q (fun j => R (cell.symm j).1 (cell.symm j).2))
        ((((show Fin (m + 1) from i).castAdd nc).natAdd ((m + 1) + nc))) = Q i
      rw [Fin.append_right]
      exact Fin.append_left Q _ (show Fin (m + 1) from i)
    | true =>
      change Fin.append
        (Fin.append Q (fun j => R (cell.symm j).1 (cell.symm j).2))
        (Fin.append Q (fun j => R (cell.symm j).1 (cell.symm j).2))
        ((((show Fin (m + 1) from i).castAdd nc).castAdd ((m + 1) + nc))) = Q i
      rw [Fin.append_left]
      exact Fin.append_left Q _ (show Fin (m + 1) from i)
  | some v =>
    have h := initialWordTuple_cell_set (m + 1) nc
      (characterCellSize r f) cell Q (fun j => R (cell.symm j).1 (cell.symm j).2) b v i
    rw [cell.symm_apply_apply] at h
    exact h

theorem characterFullPrimeCells_probability {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (P : Finset ℕ) (Q : Fin (m + 1) → Finset ℕ)
    (R : (v : CharacterCell k) → Fin (characterCellSize r f v) → Finset ℕ)
    (hQ : ∀ i, Q i ⊆ P) (hR : ∀ v i, R v i ⊆ P)
    (hQmass : ∀ i, 0 < ∑ p ∈ Q i, (p : ℝ)⁻¹)
    (hRmass : ∀ v i, 0 < ∑ p ∈ R v i, (p : ℝ)⁻¹) :
    ∀ i, (∑ p : P, primeSubsetPrior P (characterFullPrimeCells m r f Q R i) p) = 1 := by
  intro i
  exact primeSubsetPrior_mass P _ (characterFullPrimeCells_subset m r f P Q R hQ hR i)
    (characterFullPrimeCells_mass m r f Q R hQmass hRmass i).ne'

end Ostmann

end OAI

end
