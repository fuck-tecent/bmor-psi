import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterLogDerivativeSeparated
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicQuadraticSmallness
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterHorizontalGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseIntegerExpansion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityKernelLineBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeIdentity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RieszFiniteSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLogBlockMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeFamilyCard
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BalancedHalfInitialStatistic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimitiveCharacterLifts

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/AllCharacterDecorrelation.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators Topology

noncomputable def tailCharacterBias (A : Set ℕ) (N p : ℕ) : ℝ :=
  maximalQuadraticBias (tailSupport A N p) p + higherCharacterBias A N p

noncomputable def tailCharacterBandMass (A : Set ℕ) (N : ℕ) (α β L : ℝ) : ℝ :=
  ∑ p ∈ closedLogLogPrimeBand α β L, (p : ℝ)⁻¹ * tailCharacterBias A N p

theorem closedLogLogPrimeBand_eq_iterated (α β L : ℝ) :
    closedLogLogPrimeBand α β L = iteratedLogPrimeBand α β L := by
  ext p
  rw [mem_closedLogLogPrimeBand_iff, mem_iteratedLogPrimeBand_iff]

theorem tailCharacterBandMass_eq (A : Set ℕ) (N : ℕ) (α β L : ℝ) :
    tailCharacterBandMass A N α β L =
      harmonicQuadraticBandMass A N α β L + higherCharacterBandMass A N α β L := by
  simp only [tailCharacterBandMass, tailCharacterBias, mul_add, Finset.sum_add_distrib,
    harmonicQuadraticBandMass, harmonicQuadraticBias, higherCharacterBandMass,
    ← closedLogLogPrimeBand_eq_iterated, div_eq_mul_inv, mul_comm]

theorem tailCharacterBias_nonneg (A : Set ℕ) (N p : ℕ) : 0 ≤ tailCharacterBias A N p :=
  (add_nonneg) (maximalQuadraticBias_nonneg _ _) (higherCharacterBias_nonneg _ _ _)

theorem PublishedProgressionInput.all_character_decorrelation
    (P0 : PublishedProgressionInput)
    (hsize : PublishedSummandSizeBound) {CM : ℝ} (hM : MertensEstimate CM)
    {Aset Bset : Set ℕ} (hAset : Aset.Infinite) (hBset : Bset.Infinite)
    (hsum : EventuallyPrimeSumset Aset Bset) (N₀ : ℕ)
    (hN₀ : ∀ p, p.Prime → Disjoint (tailResidues Aset N₀ p) (negTailResidues Bset N₀ p))
    (hquad : (fun T => closedQuadraticBandMass Aset N₀ T) =o[atTop] (fun T : ℝ => T))
    (α β : ℝ) (hα : 0 < α) (hαβ : α < β) :
    (fun L => tailCharacterBandMass Aset N₀ α β L) =o[atTop] (fun L : ℝ => L) := by
  have hh := (harmonicQuadraticBandMass_isLittleO Aset N₀ α β hα (hα.trans hαβ) hquad).add
    (P0.higher_character_decorrelation hsize hM hAset hBset hsum N₀ hN₀ α β hα hαβ)
  simpa only [← tailCharacterBandMass_eq] using hh

theorem eventual_bad_tail_character_mass (A : Set ℕ) (N : ℕ) (α β δ ε : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hsmall : (fun L => tailCharacterBandMass A N α β L) =o[atTop] (fun L : ℝ => L)) :
    ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ, P ⊆ closedLogLogPrimeBand α β L →
      (∑ p ∈ P.filter (fun p => δ < tailCharacterBias A N p), (p : ℝ)⁻¹) ≤ ε * L := by
  have hh := hsmall.bound (mul_pos hδ hε)
  filter_upwards [hh, eventually_ge_atTop (0 : ℝ)] with L hh hL P hP
  have hnonneg : 0 ≤ tailCharacterBandMass A N α β L :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (by positivity) (tailCharacterBias_nonneg _ _ _))
  have hmass : tailCharacterBandMass A N α β L ≤ δ * ε * L := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_of_nonneg hL] using hh
  apply (mul_le_mul_iff_right₀ hδ).mp
  calc
    δ * (∑ p ∈ P.filter (fun p => δ < tailCharacterBias A N p), (p : ℝ)⁻¹) =
        ∑ p ∈ P.filter (fun p => δ < tailCharacterBias A N p), δ * (p : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ P.filter (fun p => δ < tailCharacterBias A N p),
        (p : ℝ)⁻¹ * tailCharacterBias A N p := by
      apply Finset.sum_le_sum
      intro p hp
      have hh := (Finset.mem_filter.mp hp).2.le
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hh (show 0 ≤ (p : ℝ)⁻¹ by positivity)
    _ ≤ tailCharacterBandMass A N α β L :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => hP (Finset.mem_filter.mp hp).1)
        (fun p _ _ => mul_nonneg (by positivity) (tailCharacterBias_nonneg A N p))
    _ ≤ δ * (ε * L) := by simpa only [mul_assoc] using hmass

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseExpandedMean.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

noncomputable def sparseExpandedMangoldtMean {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (E : ∀ i, Finset (ZMod (p i))) (t : ℝ) (K : ℕ) (X : ℝ) : ℂ :=
  sparsePrimitiveCoefficient p E t K none * smoothMangoldtMean 1 1 X +
    ∑ ρ ∈ (sparsePrimitiveSupport p E t K).eraseNone,
      sparsePrimitiveCoefficient p E t K (some ρ) * smoothMangoldtMean ρ.modulus ρ.character X

theorem sparseExpandedMangoldtMean_decay (Z : ∀ χ, ComplexZeroEnumeration χ)
    (hD : PublishedComplexZeroDensity Z) (hR : PublishedComplexZeroRegion Z)
    (P : PublishedSmoothExplicitFormula Z) (hPNT : PublishedSmoothPrincipalPNT)
    (C D : ℝ) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∃ exception : Option PrimitiveComplexCharacter,
      ∀ (n : ℕ) (p : Fin n → ℕ) [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
        (E : ∀ i, Finset (ZMod (p i))) (t : ℝ),
        (∀ i, 0 ∉ E i) → (∀ i b, -b ∈ E i ↔ b ∈ E i) →
        0 ≤ t → t ≤ 1 → (∀ i, (36 : ℝ) ≤ p i) →
        (∑ i, (p i : ℝ)⁻¹) ≤ L →
        (∀ i, Real.log (p i) ≤ Real.exp ((9 / 10 : ℝ) * L)) →
        (∀ ρ, exception = some ρ → ¬ ρ.modulus ∣ ∏ i, p i) →
        ‖sparseExpandedMangoldtMean p E t (sparseTruncationDegree C L) (Real.exp (Real.exp L)) -
          sparsePrimitiveCoefficient p E t (sparseTruncationDegree C L) none *
            smoothPrincipalMain (Real.exp (Real.exp L))‖ ≤
          Real.exp (Real.exp L) * Real.exp (-D * L) := by
  filter_upwards [weighted_sparse_character_decay Z hD hR P hPNT C 6 D hC] with L hL
  obtain ⟨exception, he⟩ := hL
  refine ⟨exception, ?_⟩
  intro n p hp hprod E t hE hsym ht ht1 hp36 hmass hlog havoid
  have hcoeff (e : Option PrimitiveComplexCharacter) :
      ‖sparsePrimitiveCoefficient p E t (sparseTruncationDegree C L) e‖ ≤ Real.exp (6 * L) := by
    exact (sparsePrimitiveCoefficient_norm_le p E hE hsym t ht ht1 hp36 _ e).trans
      (Real.exp_le_exp.mpr (by linarith))
  exact he (sparsePrimitiveSupport p E t (sparseTruncationDegree C L)).eraseNone
    (fun ρ => sparsePrimitiveCoefficient p E t (sparseTruncationDegree C L) (some ρ))
    (sparsePrimitiveCoefficient p E t (sparseTruncationDegree C L) none)
    (fun ρ hρ => sparsePrimitiveSupport_modulus_le p E C L t hlog ρ hρ)
    (sparsePrimitiveSupport_avoids p E t _ exception havoid) (hcoeff none)
    (fun ρ _ => hcoeff (some ρ))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparsePrimeMean.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

noncomputable def sparseWeightedPrimeSum {n : ℕ} (p : Fin n → ℕ)
    [∀ i, NeZero (p i)] (S : ∀ i, Finset (ZMod (p i))) (K : ℕ) (X : ℝ) : ℝ :=
  ∑ q ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime,
    Real.log q * sparseSubsetWeight p S K (fun i => (q : ZMod (p i))) * primeMeanTest (q / X)

 theorem sparseWeightedPrimeSum_decay (Z : ∀ χ, ComplexZeroEnumeration χ)
    (hD : PublishedComplexZeroDensity Z) (hR : PublishedComplexZeroRegion Z)
    (P : PublishedSmoothExplicitFormula Z) (hPNT : PublishedSmoothPrincipalPNT)
    (C D : ℝ) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∃ exception : Option PrimitiveComplexCharacter,
      ∀ (n : ℕ) (p : Fin n → ℕ) [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
        (S : ∀ i, Finset (ZMod (p i))),
        Pairwise (fun i j => (p i).Coprime (p j)) →
        (∀ i, (36 : ℝ) ≤ p i) → (∑ i, (p i : ℝ)⁻¹) ≤ L →
        (∀ i, Real.log (p i) ≤ Real.exp ((9 / 10 : ℝ) * L)) →
        (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp L) / 2) →
        (∀ ρ, exception = some ρ → ¬ ρ.modulus ∣ ∏ i, p i) →
        |sparseWeightedPrimeSum p S (sparseTruncationDegree C L) (Real.exp (Real.exp L)) -
          tensorRealUnitMean p (sparseSubsetWeight p S (sparseTruncationDegree C L)) *
            (Real.exp (Real.exp L) * ∫ t : ℝ, primeMeanTest t)| ≤
          2 * Real.exp (Real.exp L) * Real.exp (-D * L) := by
  filter_upwards [sparseExpandedMangoldtMean_decay Z hD hR P hPNT C D hC,
    eventual_prime_power_error (2 * C + 3) 6 D (by linarith),
    eventually_ge_atTop (1 : ℝ)] with L hmean hpp hL
  obtain ⟨exception, he⟩ := hmean
  refine ⟨exception, ?_⟩
  intro n p hp hprod S hc hp36 hmass hlog hbound havoid
  let E := fun i => largeTransformSpectrum (normalizedResidueTransform (S i))
  let K := sparseTruncationDegree C L
  let X := Real.exp (Real.exp L)
  let F := (sparsePrimitiveSupport p E (17 / 20) K).eraseNone
  let c := fun ρ => sparsePrimitiveCoefficient p E (17 / 20) K (some ρ)
  let c₀ := sparsePrimitiveCoefficient p E (17 / 20) K none
  have hE (i) : 0 ∉ E i :=
    largeTransformSpectrum_zero_not_mem _ (normalizedResidueTransform_zero (S i))
  have hsym (i) : ∀ b, -b ∈ E i ↔ b ∈ E i :=
    largeTransformSpectrum_neg _ (normalizedResidueTransform_neg (S i))
  have hcoeff (e : Option PrimitiveComplexCharacter) :
      ‖sparsePrimitiveCoefficient p E (17 / 20) K e‖ ≤ Real.exp (6 * L) := by
    exact (sparsePrimitiveCoefficient_norm_le p E hE hsym (17 / 20) (by norm_num)
      (by norm_num) hp36 K e).trans (Real.exp_le_exp.mpr (by linarith))
  have hQ (ρ) (hρ : ρ ∈ F) : ρ.modulus ≤ sparseConductorCutoff C L :=
    sparsePrimitiveSupport_modulus_le p E C L (17 / 20) hlog ρ hρ
  have hX : 1 ≤ X := Real.one_le_exp (Real.exp_nonneg L)
  have hA := he n p E (17 / 20) hE hsym (by norm_num) (by norm_num) hp36 hmass hlog havoid
  have hB := character_prime_power_error_of_conductor F c c₀ X (Real.exp (6 * L)) hX
    (Real.exp_nonneg _) (hcoeff none) (fun ρ _ => hcoeff (some ρ))
    (sparseConductorCutoff C L) hQ
  have hrate := hpp (sparseConductorCutoff C L) (sparseConductorCutoff_pos C L)
    (sparseConductorCutoff_log_upper C L hC.le hL)
  have hid := sparsePrimeSum_identity p hc S K X (Real.exp_pos _) hbound
  change smoothPrimeSum (primitiveCharacterPolynomial F c c₀) X =
    (sparseWeightedPrimeSum p S K X : ℂ) at hid
  have hcmean := sparsePrimitiveCoefficient_real_mean p hc S K
  have hmain : c₀ * smoothPrincipalMain X =
      ((tensorRealUnitMean p (sparseSubsetWeight p S K) *
        (X * ∫ t : ℝ, primeMeanTest t) : ℝ) : ℂ) := by
    rw [show c₀ = _ from hcmean]
    simp only [smoothPrincipalMain, Complex.ofReal_mul]
  have htri := (norm_sub_le_norm_sub_add_norm_sub (smoothPrimeSum (primitiveCharacterPolynomial F c c₀) X)
    (sparseExpandedMangoldtMean p E (17 / 20) K X) (c₀ * smoothPrincipalMain X)).trans
      (add_le_add (by simpa only [norm_sub_rev, sparseExpandedMangoldtMean, F, c, c₀] using hB.trans hrate) hA)
  rw [hid, hmain, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htri
  convert htri using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparsePrimeLowerBound.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

 theorem sparseWeightedPrimeSum_lower (Z : ∀ χ, ComplexZeroEnumeration χ)
    (hD : PublishedComplexZeroDensity Z) (hR : PublishedComplexZeroRegion Z)
    (P : PublishedSmoothExplicitFormula Z) (hPNT : PublishedSmoothPrincipalPNT)
    (C : ℝ) (hC : 1000 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∃ exception : Option PrimitiveComplexCharacter,
      ∀ (n : ℕ) (p : Fin n → ℕ) [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
        (S : ∀ i, Finset (ZMod (p i))),
        Pairwise (fun i j => (p i).Coprime (p j)) →
        (∀ i, (S i).Nonempty) → (∀ i, (S i).card < p i) →
        (∀ i, (100 : ℝ) ≤ p i) →
        (∀ i, (1 / 3 : ℝ) ≤ residueDensity (S i)) →
        (∀ i, residueDensity (S i) ≤ 2 / 3) →
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 1000000 →
        (∀ i, (p i : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (S i) b‖ ≤ ε ^ 2) →
        (∑ i, (p i : ℝ)⁻¹) ≤ L →
        (∀ i, Real.log (p i) ≤ Real.exp ((9 / 10 : ℝ) * L)) →
        (∀ ρ, exception = some ρ → ¬ ρ.modulus ∣ ∏ i, p i) →
        let U := ∏ i, sparseKernelUnitFactor (p i)
          (((largeTransformSpectrum (normalizedResidueTransform (S i))).card : ℝ) / p i)
        0 < U ∧ Real.exp (-L) ≤ U ∧ ((∫ t : ℝ, primeMeanTest t) / 4) * U * Real.exp (Real.exp L) ≤
          sparseWeightedPrimeSum p S (sparseTruncationDegree C L) (Real.exp (Real.exp L)) := by
  filter_upwards [sparseWeightedPrimeSum_decay Z hD hR P hPNT C 10 (by linarith),
    eventual_sparse_prime_error_margin (∫ t : ℝ, primeMeanTest t) primeMeanTest_integral_pos,
    eventual_sparse_prime_below_half, eventually_ge_atTop (1 : ℝ)] with L hmean hmargin hhalf hL
  obtain ⟨exception, he⟩ := hmean
  refine ⟨exception, ?_⟩
  intro n p hp hprod S hc hS hSp hp100 hlo hhi ε hε hεsmall hL1 hH hlog havoid U
  let K := sparseTruncationDegree C L
  let H := ∑ i, (p i : ℝ)⁻¹
  let E := fun i => largeTransformSpectrum (normalizedResidueTransform (S i))
  let X := Real.exp (Real.exp L)
  let I := ∫ t : ℝ, primeMeanTest t
  have hK : 1000 * L ≤ K :=
    (mul_le_mul_of_nonneg_right hC (by linarith)).trans (Nat.le_ceil _)
  obtain ⟨hU, hunit, _⟩ := sparse_finite_contraction p S hS hSp hp100 hlo hhi ε hε hεsmall
    hL1 L hL hH K hK
  have hspec (i) := normalizedResidueTransform_sparse (S i) (hS i) (hSp i)
    ε (ε ^ 2) (by nlinarith) le_rfl (hL1 i)
  have hlow := (sparse_unit_mass_range p E hp100 ε hε hεsmall
    (fun i => (hspec i).2.2.1)).1
  have hH0 : 0 ≤ H := Finset.sum_nonneg (fun _ _ => by positivity)
  have hucoarse : Real.exp (-L) ≤ U := by
    apply le_trans _ hlow
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right (show 8 * ε ≤ 1 by linarith) hH0
    change _ ≤ -8 * ε * H
    dsimp [H] at hh ⊢
    linarith
  refine ⟨hU, hucoarse, ?_⟩
  have hm := he n p S hc (fun i => by linarith [hp100 i]) hH hlog
    (fun i => hhalf (p i) (Fact.out : (p i).Prime).one_le (hlog i)) havoid
  change |sparseWeightedPrimeSum p S K X - tensorRealUnitMean p (sparseSubsetWeight p S K) *
    (X * I)| ≤ 2 * X * Real.exp (-10 * L) at hm
  have herr : 2 * X * Real.exp (-10 * L) ≤ (I / 4) * U * X := by
    calc
      _ = (2 * Real.exp (-10 * L)) * X := by ring
      _ ≤ ((I / 4) * Real.exp (-L)) * X :=
        mul_le_mul_of_nonneg_right hmargin (Real.exp_nonneg _)
      _ ≤ (I / 4) * U * X := by
        gcongr
        exact div_nonneg primeMeanTest_integral_pos.le (by norm_num)
  have hbase := mul_le_mul_of_nonneg_right hunit
    (mul_nonneg (Real.exp_nonneg (Real.exp L)) primeMeanTest_integral_pos.le)
  have helo := (abs_le.mp hm).1
  change U / 2 * (X * I) ≤ _ at hbase
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseTailCoverage.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

 theorem EventuallyPrimeSumset.sparse_tail_coverage
    (hsize : PublishedSummandSizeBound) {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (Z : ∀ χ, ComplexZeroEnumeration χ) (hD : PublishedComplexZeroDensity Z)
    (hR : PublishedComplexZeroRegion Z) (P : PublishedSmoothExplicitFormula Z)
    (hPNT : PublishedSmoothPrincipalPNT) (C : ℝ) (hC : 1000 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∃ exception : Option PrimitiveComplexCharacter,
      ∀ X : ℕ, (X : ℝ) = Real.exp (Real.exp L) →
      ∀ (n : ℕ) (p : Fin n → ℕ) [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
        (S : ∀ i, Finset (ZMod (p i))),
        Pairwise (fun i j => (p i).Coprime (p j)) →
        (∀ i, (S i).Nonempty) → (∀ i, (S i).card < p i) →
        (∀ i, (100 : ℝ) ≤ p i) →
        (∀ i, (1 / 3 : ℝ) ≤ residueDensity (S i)) →
        (∀ i, residueDensity (S i) ≤ 2 / 3) →
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 1000000 →
        (∀ i, (p i : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (S i) b‖ ≤ ε ^ 2) →
        (∑ i, (p i : ℝ)⁻¹) ≤ L →
        (∀ i, Real.log (p i) ≤ Real.exp ((9 / 10 : ℝ) * L)) →
        (∀ ρ, exception = some ρ → ¬ ρ.modulus ∣ ∏ i, p i) →
        let U := ∏ i, sparseKernelUnitFactor (p i)
          (((largeTransformSpectrum (normalizedResidueTransform (S i))).card : ℝ) / p i)
        0 < U ∧ ((∫ t : ℝ, primeMeanTest t) / 8) * U * X ≤
          Real.log X * ∑ a ∈ summandTail A (summandTailCutoff (Real.exp L)) X,
            ∑ b ∈ summandTail B (summandTailCutoff (Real.exp L)) X,
              sparseSubsetWeight p S (sparseTruncationDegree C L)
                (fun i => ((a + b : ℕ) : ZMod (p i))) := by
  obtain ⟨N, hcoverage⟩ := h.smooth_coverage
  have hlim : Tendsto (fun L : ℝ => Real.exp (Real.exp L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp Real.tendsto_exp_atTop
  filter_upwards [sparseWeightedPrimeSum_lower Z hD hR P hPNT C hC,
    h.small_endpoint_budget hsize hA hB 10,
    eventual_sparse_weight_subpower C (1 / 100) (by linarith) (by norm_num),
    eventual_sparse_prime_error_margin (∫ t : ℝ, primeMeanTest t) primeMeanTest_integral_pos,
    hlim.eventually_ge_atTop (2 * (N : ℝ)), eventually_ge_atTop (1 : ℝ)]
    with L hprime hdelete hweight hmargin hlarge hL
  obtain ⟨exception, he⟩ := hprime
  refine ⟨exception, ?_⟩
  intro X hX n p hp hprod S hc hS hSp hp100 hlo hhi ε hε hεsmall hL1 hH hlog havoid U
  obtain ⟨hU, hUlow, hprime⟩ := he n p S hc hS hSp hp100 hlo hhi ε hε hεsmall hL1 hH hlog havoid
  refine ⟨hU, ?_⟩
  let K := sparseTruncationDegree C L
  let lo := summandTailCutoff (Real.exp L)
  let W := fun q : ℕ => sparseSubsetWeight p S K (fun i => (q : ZMod (p i)))
  let M : ℝ := ((K + 1 : ℝ) * (n + 1 : ℝ) ^ K) ^ 2
  have hW (q : ℕ) : W q ≤ M := sparseSubsetWeight_uniform_bound p S K _
  have hWpos (q : ℕ) : 0 ≤ W q := sparseSubsetWeight_nonneg p S K _
  have hX1 : 1 ≤ (X : ℝ) := by rw [hX]; exact Real.one_le_exp (Real.exp_nonneg _)
  have hlog0 := Real.log_nonneg hX1
  have hcov := hcoverage X hX1 (by simpa only [hX] using hlarge) W hWpos
  have hMw : M ≤ Real.exp (Real.exp L / 100) := by
    simpa only [M, K, div_eq_mul_inv, one_mul, mul_comm] using hweight n (sparse_prime_family_card p hc L hlog)
  have hdel := hdelete X hX M (sq_nonneg _) hMw
  have hloX : lo ≤ X := by
    have he : (lo : ℝ) ≤ Real.exp (9 * Real.exp L / 10) := Nat.floor_le (Real.exp_nonneg _)
    have hle : Real.exp (9 * Real.exp L / 10) ≤ Real.exp (Real.exp L) :=
      Real.exp_le_exp.mpr (by linarith [Real.exp_pos L])
    have hh := he.trans hle
    rw [← hX] at hh
    exact_mod_cast hh
  have hsplit := mul_le_mul_of_nonneg_left
    (prefix_pair_sum_le_tail A B lo X hloX W M (sq_nonneg _) hW) hlog0
  rw [mul_add] at hsplit
  have hecost : (X : ℝ) * Real.exp (-10 * L) ≤
      ((∫ t : ℝ, primeMeanTest t) / 8) * U * X := by
    have hmar : Real.exp (-10 * L) ≤ ((∫ t : ℝ, primeMeanTest t) / 8) * U := by
      have hpos : 0 ≤ (∫ t : ℝ, primeMeanTest t) / 4 :=
        div_nonneg primeMeanTest_integral_pos.le (by norm_num)
      have hh := mul_le_mul_of_nonneg_left hUlow hpos
      linarith
    have hh := mul_le_mul_of_nonneg_right hmar (Nat.cast_nonneg X)
    nlinarith only [hh]
  have hprime' : ((∫ t : ℝ, primeMeanTest t) / 4) * U * X ≤
      ∑ q ∈ (Finset.Ioc 0 ⌊(X : ℝ)⌋₊).filter Nat.Prime,
        Real.log q * W q * primeMeanTest (q / X) := by
    simpa only [← hX, sparseWeightedPrimeSum] using hprime
  have herr : Real.log X * (M *
      (((summandPrefix A lo).card : ℝ) * (summandPrefix B X).card +
        ((summandPrefix A X).card : ℝ) * (summandPrefix B lo).card)) ≤
      ((∫ t : ℝ, primeMeanTest t) / 8) * U * X := by
    have hh : Real.log X * (M *
        (((summandPrefix A lo).card : ℝ) * (summandPrefix B X).card +
          ((summandPrefix A X).card : ℝ) * (summandPrefix B lo).card)) ≤
        (X : ℝ) * Real.exp (-10 * L) := by
      simpa only [lo, mul_assoc] using hdel
    exact hh.trans hecost
  change _ ≤ Real.log X * ∑ a ∈ summandTail A lo X, ∑ b ∈ summandTail B lo X, W (a + b)
  simp only [Nat.floor_natCast] at hcov hprime'
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PrimitiveLiftReduction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem primitiveCharacterReduction_lift (q : ℕ) [NeZero q]
    (ρ : PrimitiveComplexCharacter) (hd : ρ.modulus ∣ q) :
    primitiveCharacterReduction (DirichletCharacter.changeLevel hd ρ.character) = some ρ := by
  let χ := DirichletCharacter.changeLevel hd ρ.character
  have hne : χ ≠ 1 := by
    change DirichletCharacter.changeLevel hd ρ.character ≠ 1
    exact mt (DirichletCharacter.changeLevel_eq_one_iff hd).mp ρ.nontrivial
  cases he : primitiveCharacterReduction χ with
  | none =>
    have hh := lift_primitiveCharacterReduction χ
    rw [he] at hh
    exact (hne hh.symm).elim
  | some τ =>
    have hτ := primitiveReduction_divides χ τ he
    have hh := lift_primitiveCharacterReduction χ
    rw [he] at hh
    simp only [liftPrimitiveCharacter, dite_eq_left hτ] at hh
    have hτρ : τ = ρ := τ.eq_of_changeLevel_eq ρ hτ hd hh
    simp only [hτρ]

theorem primitiveCharacterReduction_eq_some_iff (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (ρ : PrimitiveComplexCharacter) (hd : ρ.modulus ∣ q) :
    primitiveCharacterReduction χ = some ρ ↔
      χ = DirichletCharacter.changeLevel hd ρ.character := by
  constructor
  · intro he
    have hh := lift_primitiveCharacterReduction χ
    rw [he] at hh
    simpa only [liftPrimitiveCharacter, dite_eq_left hd] using hh.symm
  · rintro rfl
    exact primitiveCharacterReduction_lift q ρ hd

theorem primitiveCharacterReduction_eq_none_iff (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) : primitiveCharacterReduction χ = none ↔ χ = 1 := by
  constructor
  · intro he
    have hh := lift_primitiveCharacterReduction χ
    rw [he] at hh
    exact hh.symm
  · intro he
    simp [primitiveCharacterReduction, he]

end Ostmann

end OAI

end
