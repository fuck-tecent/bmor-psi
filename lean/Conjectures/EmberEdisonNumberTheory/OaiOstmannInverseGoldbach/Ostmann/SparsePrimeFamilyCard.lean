import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCoordinateEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TupleCRTFourier
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseTruncationRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScaledWordLeaves
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopSupport
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseIntegerExpansion
import Mathlib.Data.Nat.Choose.Bounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseConductorCutoff
import Mathlib.Data.Nat.GCD.BigOperators

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TensorRamanujanExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def centeredResidueGram {p : ℕ} [NeZero p] (S : Finset (ZMod p))
    (a b : ZMod p) : ℂ :=
  ∑ x, conj (centeredSupportProjection S (residuePointVector a) x) *
    centeredSupportProjection S (residuePointVector b) x

theorem tensorRamanujan_expansion {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (R : Finset (Fin n))
    (a b : ∀ i, ZMod (p i)) (ha : ∀ i ∈ R, a i ∈ S i) (hb : ∀ i ∈ R, b i ∈ S i) :
    (∏ i ∈ R, ∑ h ∈ Finset.univ.erase (0 : ZMod (p i)), ZMod.stdAddChar (h * (a i - b i))) =
      ∑ T ∈ R.powerset,
        (∏ i ∈ T, (p i : ℂ)) * (∏ i ∈ R \ T, ((p i : ℂ) / (S i).card - 1)) *
          ∏ i ∈ T, centeredResidueGram (S i) (a i) (b i) := by
  calc
    _ = ∏ i ∈ R, ((p i : ℂ) * centeredResidueGram (S i) (a i) (b i) +
        ((p i : ℂ) / (S i).card - 1)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [centeredRamanujanKernel (S i) (a i) (b i) (ha i hi) (hb i hi)]
      unfold centeredResidueGram
      ring
    _ = _ := by
      rw [Finset.prod_add]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.prod_mul_distrib]
      ring

theorem tensorRamanujan_energy_expansion {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (R : Finset (Fin n)) {ι : Type*}
    (A : Finset ι) (a : ι → ∀ i, ZMod (p i)) (ha : ∀ x ∈ A, ∀ i ∈ R, a x i ∈ S i) :
    (A.card : ℂ)⁻¹ * (A.card : ℂ)⁻¹ * ∑ x ∈ A, ∑ y ∈ A,
      (∏ i ∈ R, ∑ h ∈ Finset.univ.erase (0 : ZMod (p i)), ZMod.stdAddChar (h * (a x i - a y i))) =
        ∑ T ∈ R.powerset, (∏ i ∈ T, (p i : ℂ)) *
          (∏ i ∈ R \ T, ((p i : ℂ) / (S i).card - 1)) *
            (centeredSubsetEnergy p S T A a : ℂ) := by
  have he (x) (hx : x ∈ A) (y) (hy : y ∈ A) :=
    tensorRamanujan_expansion p S R (a x) (a y) (ha x hx) (ha y hy)
  calc
    _ = (A.card : ℂ)⁻¹ * (A.card : ℂ)⁻¹ * ∑ x ∈ A, ∑ y ∈ A,
        ∑ T ∈ R.powerset, (∏ i ∈ T, (p i : ℂ)) *
          (∏ i ∈ R \ T, ((p i : ℂ) / (S i).card - 1)) *
            ∏ i ∈ T, centeredResidueGram (S i) (a x i) (a y i) := by
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      exact Finset.sum_congr rfl (fun y hy => he x hx y hy)
    _ = _ := by
      simp_rw [Finset.sum_comm (s := A) (t := R.powerset)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      rw [centeredSubsetEnergy_formula]
      simp only [centeredResidueGram, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/UnitRamanujanProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def unitRamanujanKernel (q : ℕ) [NeZero q] (z : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((u : ZMod q) * z)

theorem unitRamanujanKernel_int_congr {q r : ℕ} [NeZero q] [NeZero r]
    (h : q = r) (z : ℤ) :
    unitRamanujanKernel q (z : ZMod q) = unitRamanujanKernel r (z : ZMod r) := by
  subst r
  rfl

theorem unitRamanujanKernel_scale (q : ℕ) [NeZero q] (c : (ZMod q)ˣ) (z : ZMod q) :
    (∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((c : ZMod q) * (u : ZMod q) * z)) =
      unitRamanujanKernel q z := by
  exact (Equiv.mulLeft c).bijective.sum_comp (fun u : (ZMod q)ˣ =>
    ZMod.stdAddChar ((u : ZMod q) * z))

theorem unitRamanujanKernel_prime {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    unitRamanujanKernel p z =
      ∑ h ∈ Finset.univ.erase (0 : ZMod p), ZMod.stdAddChar (h * z) := by
  apply Finset.sum_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p))
  · intro u _
    exact Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩
  · intro u _ v _ huv
    exact Units.val_injective huv
  · intro x hx
    exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

theorem unitRamanujanKernel_product {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, NeZero (p i)] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j))) (n : ℤ) :
    unitRamanujanKernel (∏ i, p i) (n : ZMod (∏ i, p i)) =
      ∏ i, unitRamanujanKernel (p i) (n : ZMod (p i)) := by
  have he (u : (ZMod (∏ i, p i))ˣ) :
      ZMod.stdAddChar ((u : ZMod (∏ i, p i)) * (n : ZMod (∏ i, p i))) =
        ∏ i, ZMod.stdAddChar ((tupleCofactor p i : ZMod (p i))⁻¹ *
          (crtUnitEquiv p hc u i : ZMod (p i)) * (n : ZMod (p i))) := by
    rw [tuple_stdAddChar p hc]
    apply Finset.prod_congr rfl
    intro i _
    simp only [map_mul, map_intCast, Pi.mul_apply, Pi.intCast_apply]
    change ZMod.stdAddChar ((tupleCofactor p i : ZMod (p i))⁻¹ *
      ((crtUnitEquiv p hc u i : ZMod (p i)) * (n : ZMod (p i)))) = _
    congr 1
    ring
  unfold unitRamanujanKernel
  simp_rw [he]
  have hh := (crtUnitEquiv p hc).toEquiv.sum_comp (fun u : ∀ i, (ZMod (p i))ˣ =>
    ∏ i, ZMod.stdAddChar ((tupleCofactor p i : ZMod (p i))⁻¹ *
      (u i : ZMod (p i)) * (n : ZMod (p i))))
  calc
    _ = ∑ u : (∀ i, (ZMod (p i))ˣ), ∏ i,
        ZMod.stdAddChar ((tupleCofactor p i : ZMod (p i))⁻¹ *
          (u i : ZMod (p i)) * (n : ZMod (p i))) := hh
    _ = ∏ i, ∑ u : (ZMod (p i))ˣ,
        ZMod.stdAddChar ((tupleCofactor p i : ZMod (p i))⁻¹ *
          (u : ZMod (p i)) * (n : ZMod (p i))) := (Fintype.prod_sum (fun i (u : (ZMod (p i))ˣ) =>
            ZMod.stdAddChar ((tupleCofactor p i : ZMod (p i))⁻¹ *
              (u : ZMod (p i)) * (n : ZMod (p i))))).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      let c := ZMod.unitOfCoprime (tupleCofactor p i) (tupleCofactor_coprime p hc i)
      have hcval : ((c⁻¹ : (ZMod (p i))ˣ) : ZMod (p i)) =
          (tupleCofactor p i : ZMod (p i))⁻¹ := by
        rw [← ZMod.inv_coe_unit]
        simp only [c, ZMod.coe_unitOfCoprime]
      rw [← hcval]
      exact unitRamanujanKernel_scale (p i) c⁻¹ (n : ZMod (p i))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseWeightUnitMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def tensorRealUnitMean {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (f : (∀ i, ZMod (p i)) → ℝ) : ℝ :=
  (∏ i, ((p i : ℝ) - 1)⁻¹) *
    ∑ x : (∀ i, NonzeroResidue (p i)), f (fun i => x i)

theorem tensorUnitMean_ofReal {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (f : (∀ i, ZMod (p i)) → ℝ) :
    tensorUnitMean p (fun x => (f x : ℂ)) = (tensorRealUnitMean p f : ℂ) := by
  unfold tensorUnitMean tensorRealUnitMean
  push_cast
  rfl

theorem sparseWeightUnitMean_close {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (S : ∀ i, Finset (ZMod (p i)))
    (hS : ∀ i, (S i).Nonempty) (hSp : ∀ i, (S i).card < p i)
    (ε : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000)
    (hL1 : ∀ i, (p i : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (S i) b‖ ≤ ε ^ 2)
    (L : ℝ) (hL : 1 ≤ L) (hH : (∑ i, (p i : ℝ)⁻¹) ≤ L)
    (K : ℕ) (hK : 1000 * L ≤ K) :
    let U := ∏ i, sparseKernelUnitFactor (p i)
      (((largeTransformSpectrum (normalizedResidueTransform (S i))).card : ℝ) / p i)
    |tensorRealUnitMean p (sparseSubsetWeight p S K) - U| ≤ Real.exp (-5 * L) := by
  intro U
  let E := fun i => largeTransformSpectrum (normalizedResidueTransform (S i))
  have hs (i : Fin n) := normalizedResidueTransform_sparse (S i) (hS i) (hSp i)
    ε (ε ^ 2) (by nlinarith) le_rfl (hL1 i)
  have he := tensorUnitMean_truncated_close p E (fun i => (hs i).1)
    (fun i => (hs i).2.1) ε hε (by linarith) (fun i => (hs i).2.2.1) K
  have hf : (fun x => elementaryTruncation (fun i => localSparseKernel (E i) (x i)) K ^ 2) =
      (fun x => (sparseSubsetWeight p S K x : ℂ)) := by
    funext x
    exact (sparseSubsetWeight_complex p S K x).symm
  rw [hf, tensorUnitMean_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at he
  exact he.trans (sparse_truncation_error_rate L _ K hL hH hK)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseFiniteContraction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem sparse_normalizer_error_bounds (L H ε U : ℝ)
    (hL : 1 ≤ L) (hH0 : 0 ≤ H) (hH : H ≤ L)
    (hεsmall : ε ≤ 1 / 1000000)
    (hU : Real.exp (-8 * ε * H) ≤ U) :
    0 < U ∧ Real.exp (-5 * L) ≤ U / 2 ∧
      Real.exp (-5 * L) ≤ U * Real.exp (-(8 / 5) * H) := by
  have hcoarse : Real.exp (-L) ≤ U := by
    apply le_trans _ hU
    apply Real.exp_le_exp.mpr
    have hh : 8 * ε * H ≤ H := by
      have he : 8 * ε ≤ 1 := by linarith
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he hH0
    linarith
  have hhalf : Real.exp (-(4 * L)) ≤ 1 / 2 := by
    have he : (2 : ℝ) ≤ Real.exp (4 * L) := by
      linarith [Real.add_one_le_exp (4 * L)]
    rw [Real.exp_neg, ← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) he
  refine ⟨(Real.exp_pos _).trans_le hcoarse, ?_, ?_⟩
  · calc
      Real.exp (-5 * L) = Real.exp (-L) * Real.exp (-(4 * L)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ U * (1 / 2) := mul_le_mul hcoarse hhalf (Real.exp_pos _).le
        ((Real.exp_pos _).trans_le hcoarse).le
      _ = U / 2 := by ring
  · calc
      Real.exp (-5 * L) ≤ Real.exp (-L - (8 / 5) * H) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-L) * Real.exp (-(8 / 5) * H) := by rw [sub_eq_add_neg, Real.exp_add, neg_mul]
      _ ≤ U * Real.exp (-(8 / 5) * H) :=
        mul_le_mul_of_nonneg_right hcoarse (Real.exp_pos _).le


theorem sparse_finite_contraction {n : ℕ}
    (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (S : ∀ i, Finset (ZMod (p i)))
    (hS : ∀ i, (S i).Nonempty) (hSp : ∀ i, (S i).card < p i)
    (hp : ∀ i, (100 : ℝ) ≤ p i)
    (hlo : ∀ i, (1 / 3 : ℝ) ≤ residueDensity (S i))
    (hhi : ∀ i, residueDensity (S i) ≤ 2 / 3)
    (ε : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000)
    (hL1 : ∀ i, (p i : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (S i) b‖ ≤ ε ^ 2)
    (L : ℝ) (hL : 1 ≤ L) (hH : (∑ i, (p i : ℝ)⁻¹) ≤ L)
    (K : ℕ) (hK : 1000 * L ≤ K) :
    let U := ∏ i, sparseKernelUnitFactor (p i)
      (((largeTransformSpectrum (normalizedResidueTransform (S i))).card : ℝ) / p i)
    0 < U ∧ U / 2 ≤ tensorRealUnitMean p (sparseSubsetWeight p S K) ∧
      ‖finiteKernelOperator (truncatedSparseTensorKernel p S K)‖ ≤
        2 * U * Real.exp (-(8 / 5) * ∑ i, (p i : ℝ)⁻¹) := by
  intro U
  let H := ∑ i, (p i : ℝ)⁻¹
  let E := fun i => largeTransformSpectrum (normalizedResidueTransform (S i))
  have hs (i : Fin n) := normalizedResidueTransform_sparse (S i) (hS i) (hSp i)
    ε (ε ^ 2) (by nlinarith) le_rfl (hL1 i)
  have hU := (sparse_unit_mass_range p E hp ε hε hεsmall (fun i => (hs i).2.2.1)).1
  have hH0 : 0 ≤ H := Finset.sum_nonneg (fun i _ => by positivity)
  obtain ⟨hpos, hehalf, heratio⟩ := sparse_normalizer_error_bounds L H ε U hL hH0 hH hεsmall hU
  refine ⟨hpos, ?_, ?_⟩
  · have hm := sparseWeightUnitMean_close p S hS hSp ε hε hεsmall hL1 L hL hH K hK
    have hh := (abs_le.mp hm).1
    linarith
  · have ht := truncatedSparseTensorKernel_norm_le p S hS hSp hp hlo hhi ε hε hεsmall hL1 K
    have he := sparse_truncation_error_rate L (H / 2) K hL (by dsimp [H]; linarith) hK
    rw [show 6 * (H / 2) = 3 * H by ring] at he
    have herr := he.trans heratio
    change ‖finiteKernelOperator (truncatedSparseTensorKernel p S K)‖ ≤
      U * Real.exp (-(8 / 5) * H) +
        2 * Real.exp (3 * H) * (100 / 103 : ℝ) ^ (K + 1) / (1 - 100 / 103) ^ 2 at ht
    linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseWeightPairAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def sparseWeightPairAverage {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (K : ℕ) {ι κ : Type*}
    (A : Finset ι) (B : Finset κ) (a : ι → ∀ i, ZMod (p i)) (b : κ → ∀ i, ZMod (p i)) : ℝ :=
  (A.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹ * ∑ x ∈ A, ∑ y ∈ B,
    sparseSubsetWeight p S K (fun i => a x i - b y i)

theorem sparseWeightPairAverage_nonneg {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (K : ℕ) {ι κ : Type*}
    (A : Finset ι) (B : Finset κ) (a : ι → ∀ i, ZMod (p i)) (b : κ → ∀ i, ZMod (p i)) :
    0 ≤ sparseWeightPairAverage p S K A B a b := by
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun x _ => Finset.sum_nonneg
    (fun y _ => sparseSubsetWeight_nonneg p S K _))

theorem sparseWeightPairAverage_identity {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (S : ∀ i, Finset (ZMod (p i))) (K : ℕ) {ι κ : Type*}
    (A : Finset ι) (B : Finset κ) (a : ι → ∀ i, ZMod (p i)) (b : κ → ∀ i, ZMod (p i))
    (ha : ∀ x ∈ A, ∀ i, a x i ∈ S i) (hb : ∀ y ∈ B, ∀ i, b y i ∈ Finset.univ \ S i) :
    kernelPairingLinearMap
      (averagedCoordinates A (fun x => tensorPointCoordinates p S (a x)))
      (averagedCoordinates B (fun y => tensorPointCoordinates p (fun i => Finset.univ \ S i) (b y)))
      (truncatedSparseTensorKernel p S K) =
        (sparseWeightPairAverage p S K A B a b : ℂ) := by
  rw [kernelPairing_averages]
  unfold sparseWeightPairAverage
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  exact sparseSubsetWeight_point_pairing p S K (a x) (b y) (ha x hx) (hb y hy)

theorem sparseWeightPairAverage_le {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (S : ∀ i, Finset (ZMod (p i))) (K : ℕ) {ι κ : Type*}
    (A : Finset ι) (B : Finset κ) (a : ι → ∀ i, ZMod (p i)) (b : κ → ∀ i, ZMod (p i))
    (ha : ∀ x ∈ A, ∀ i, a x i ∈ S i) (hb : ∀ y ∈ B, ∀ i, b y i ∈ Finset.univ \ S i) :
    sparseWeightPairAverage p S K A B a b ≤
      ‖finiteKernelOperator (truncatedSparseTensorKernel p S K)‖ *
        countingVectorNorm (lowModeVector (2 * K)
          (averagedCoordinates A (fun x => tensorPointCoordinates p S (a x)))) *
        countingVectorNorm (lowModeVector (2 * K)
          (averagedCoordinates B (fun y => tensorPointCoordinates p (fun i => Finset.univ \ S i) (b y)))) := by
  have he := sparseWeightPairAverage_identity p S K A B a b ha hb
  have hh := truncatedSparseTensorKernel_pairing_le p S K
    (averagedCoordinates A (fun x => tensorPointCoordinates p S (a x)))
    (averagedCoordinates B (fun y => tensorPointCoordinates p (fun i => Finset.univ \ S i) (b y)))
  change ‖kernelPairingLinearMap _ _ _‖ ≤ _ at hh
  rw [he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sparseWeightPairAverage_nonneg p S K A B a b)] at hh
  exact hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterLengthBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem eventual_character_length_bounds (z : ℝ) (hz : 1 < z) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ ⌊z * L⌋₊ ∧
      L ≤ (⌊z * L⌋₊ : ℝ) ∧ (⌊z * L⌋₊ : ℝ) ≤ z * L ∧
      z * L ≤ 2 * (⌊z * L⌋₊ : ℝ) := by
  filter_upwards [eventually_bulkCount_bounds z (by linarith),
    eventually_ge_atTop (1 / (z - 1))] with L hbounds hL
  refine ⟨hbounds.1, hbounds.2.1, ?_, hbounds.2.2.1, hbounds.2.2.2⟩
  have hz0 : 0 < z - 1 := by linarith
  have hh := (div_le_iff₀ hz0).mp hL
  have hf := Nat.lt_floor_add_one (z * L)
  nlinarith only [hh, hf]

theorem eventual_character_length_ge (z C : ℝ) (hz : 0 < z) :
    ∀ᶠ L : ℝ in atTop, C ≤ (⌊z * L⌋₊ : ℝ) := by
  exact eventually_bulkCount z hz _
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterRepeatRate.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators FourierTransform SchwartzMap


theorem character_wordRepeatFactor_eq {m c : ℕ} (P B T : Finset ℕ)
    (Q : Fin (m + 1) → Finset ℕ) (R : Fin c → Finset ℕ)
    (hzero : Q 0 = T) (hsucc : ∀ i : Fin m, Q i.succ = B)
    (ψ : 𝓢(ℝ, ℂ)) (D : ℝ) :
    wordRepeatFactor P Q R ψ D =
      wordRepeatFactor P (Fin.append (fun _ : Fin m => B) (fun _ : Fin 1 => T)) R ψ D := by
  have hprod : (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) =
      (∑ p ∈ T, (p : ℝ)⁻¹)⁻¹ * (∑ p ∈ B, (p : ℝ)⁻¹)⁻¹ ^ m := by
    rw [Fin.prod_univ_succ, hzero]
    simp only [hsucc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold wordRepeatFactor
  rw [doubledRole_normalizers, doubledRole_normalizers, hprod]
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_one]
  ring

theorem eventual_character_repeat_rate (c : ℕ) (a b z A C B₀ B_D E : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hz : 1 ≤ z) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hc : 4 * c * A ≤ z)
    (hgap : 2 * ((2 * Real.log (3 / a) + 3 + 2 * C) + B₀ + 2) ≤ B_D)
    (ψ : 𝓢(ℝ, ℂ)) :
    ∀ᶠ m : ℕ in atTop, ∀ L J : ℝ, 0 < L →
      (m : ℝ) ≤ z * L → z * L ≤ 2 * m →
      ∀ (P B T : Finset ℕ) (Q : Fin (m + 1) → Finset ℕ) (R : Fin c → Finset ℕ),
      Q 0 = T → (∀ i : Fin m, Q i.succ = B) →
      a * L ≤ ∑ p ∈ B, (p : ℝ)⁻¹ → b ≤ ∑ p ∈ T, (p : ℝ)⁻¹ →
      (∀ i, Real.exp (-J) ≤ ∑ p ∈ R i, (p : ℝ)⁻¹) → J ≤ A * L →
      (∑ p : P, (p : ℝ)⁻¹) ≤ C * L →
      wordRepeatFactor P Q R ψ ((B_D + 20 * Real.log z) * m - E) ≤
        Real.exp (-(B₀ + 1) * m) := by
  have hz0 : 0 < z := by linarith
  filter_upwards [eventual_wordRepeatFactor_bound c a b z A C ha hb hz0 hA hC ψ,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (E / 2)] with m hm hE
  intro L J hL hmL hLm P B T Q R hzero hsucc hB hT hR hJ hP
  rw [character_wordRepeatFactor_eq P B T Q R hzero hsucc]
  apply (hm L J _ hL hmL hLm P B T R hB hT hR hJ hP).trans
  exact initial_gap_rate _ _ B₀ B_D z E m hz
    (initial_repeat_coefficient a z A C c ha hz hC hc) hE hgap

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterWordBinSelection.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem character_word_bin_selection {P B : Type*} [Fintype P] [Fintype B] [Nonempty B]
    (m : ℕ) (L X A C δ : ℝ) (hm : 1 ≤ m) (hLm : L ≤ m)
    (hX : 0 < X) (hC : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (E : Finset ℕ) (hE : Real.sqrt X * Real.exp (-A * m) ≤ E.card)
    (μ : Fin (m + 1) → P → ℝ) (F : ℕ → Fin (m + 1) → P → ℂ)
    (bin : (Fin (m + 1) → P) → B)
    (hcount : (Fintype.card B : ℝ) ≤ Real.exp (C * L))
    (hmean : ∀ a ∈ E, ∀ i, δ ≤ ‖∑ p, (μ i p : ℂ) * F a i p‖) :
    ∃ b : B, ∃ S : Finset ℕ, S ⊆ E ∧ S.Nonempty ∧
      Real.sqrt X * Real.exp (-(A + C) * m) ≤ S.card ∧
      ∀ a ∈ S, Real.exp (-(C - 2 * Real.log δ) * m) ≤
        ‖binnedWordAverage μ (F a) bin b‖ := by
  obtain ⟨b, S, hSE, hcard, hword⟩ := common_large_word_bin_of_norm E μ F bin δ hδ.le hmean
  have hK : (Fintype.card B : ℝ) ≤ Real.exp (C * m) :=
    hcount.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLm hC))
  have hcard₀ : (E.card : ℝ) ≤ (Fintype.card B : ℝ) * S.card := by
    exact_mod_cast hcard
  have hcard' : (E.card : ℝ) ≤ Real.exp (C * m) * S.card :=
    hcard₀.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))
  have hS : Real.sqrt X * Real.exp (-(A + C) * m) ≤ S.card := by
    apply (mul_le_mul_iff_right₀ (Real.exp_pos (C * m))).mp
    calc
      _ = Real.sqrt X * Real.exp (-A * m) := by
        calc
          _ = Real.sqrt X * Real.exp (C * m + -(A + C) * m) := by
            rw [Real.exp_add]; ring
          _ = _ := by congr 2; ring
      _ ≤ E.card := hE
      _ ≤ _ := by simpa only [mul_comm] using hcard'
  have hSpos : 0 < (S.card : ℝ) :=
    (mul_pos (Real.sqrt_pos.mpr hX) (Real.exp_pos _)).trans_le hS
  refine ⟨b, S, hSE, Finset.card_pos.mp (by exact_mod_cast hSpos), hS, ?_⟩
  intro a ha
  have hlog : Real.log δ ≤ 0 := Real.log_nonpos hδ.le hδ1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : Real.exp (2 * Real.log δ * m) ≤ δ ^ (m + 1) := by
    calc
      _ ≤ Real.exp ((m + 1 : ℕ) * Real.log δ) := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith only [hlog, hm']
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log hδ]
  have hnorm := norm_nonneg (binnedWordAverage μ (F a) bin b)
  have he := (hpow.trans (hword a ha)).trans (mul_le_mul_of_nonneg_right hK hnorm)
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (C * m))).mp
  calc
    _ = Real.exp (2 * Real.log δ * m) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by simpa only [mul_comm] using he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterWordSupport.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem top_first_word_log_bounds (m : ℕ) (ℓ : Fin (m + 1) → ℝ) (b τ : ℝ)
    (hbulk : ∀ i : Fin m, 0 ≤ ℓ i.succ ∧ ℓ i.succ ≤ b)
    (hsize : (m : ℝ) * b ≤ τ) (htop : τ ≤ ℓ 0 ∧ ℓ 0 ≤ 3 * τ) :
    τ ≤ ∑ i, ℓ i ∧ (∑ i, ℓ i) ≤ 4 * τ := by
  have h₀ : 0 ≤ ∑ i : Fin m, ℓ i.succ :=
    Finset.sum_nonneg (fun i _ => (hbulk i).1)
  have h₁ : (∑ i : Fin m, ℓ i.succ) ≤ (m : ℝ) * b := by
    calc
      _ ≤ ∑ _i : Fin m, b := Finset.sum_le_sum (fun i _ => (hbulk i).2)
      _ = _ := by simp
  rw [Fin.sum_univ_succ]
  constructor <;> linarith [htop.1, htop.2]

theorem binnedWordAverage_support {A B : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (F : Fin n → A → ℂ) (bin : (Fin n → A) → B) (b : B)
    (h : binnedWordAverage μ F bin b ≠ 0) :
    ∃ w, bin w = b ∧ productPrior μ w ≠ 0 := by
  by_contra! hnone
  apply h
  unfold binnedWordAverage
  apply Finset.sum_eq_zero
  intro w _
  by_cases hw : bin w = b
  · simp only [hw, ite_true, hnone w hw, Complex.ofReal_zero, zero_mul]
  · simp only [hw, ite_false]

theorem supported_character_word_bounds (m : ℕ) (P U T : Finset ℕ)
    (Q : Fin (m + 1) → Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hzero : Q 0 = T) (hsucc : ∀ i : Fin m, Q i.succ = U)
    (b τ : ℝ) (hsize : (m : ℝ) * b ≤ τ)
    (htop : ∀ p ∈ T, τ ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 3 * τ)
    (hbulk : ∀ p ∈ U, Real.log (p : ℝ) ≤ b)
    (w : Fin (m + 1) → P)
    (hw : productPrior (fun i => primeSubsetPrior P (Q i)) w ≠ 0) :
    τ ≤ ∑ i, Real.log (w i : ℝ) ∧ (∑ i, Real.log (w i : ℝ)) ≤ 4 * τ := by
  have hs (i : Fin (m + 1)) : (w i : ℕ) ∈ Q i := by
    apply primeSubsetPrior_support P (Q i) (w i)
    exact (Finset.prod_ne_zero_iff.mp hw) i (Finset.mem_univ i)
  apply top_first_word_log_bounds m _ b τ
  · intro i
    constructor
    · exact Real.log_nonneg (by exact_mod_cast (hP (w i.succ) (w i.succ).property).one_le)
    · apply hbulk
      simpa only [hsucc] using hs i.succ
  · exact hsize
  · apply htop
    simpa only [hzero] using hs 0

theorem supported_character_bin_bounds (m : ℕ) (P U T : Finset ℕ)
    (Q : Fin (m + 1) → Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hzero : Q 0 = T) (hsucc : ∀ i : Fin m, Q i.succ = U)
    (b τ : ℝ) (hτ : 2 ≤ τ) (hsize : (m : ℝ) * b ≤ τ)
    (htop : ∀ p ∈ T, τ ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 3 * τ)
    (hbulk : ∀ p ∈ U, Real.log (p : ℝ) ≤ b)
    (F : Fin (m + 1) → P → ℂ) (j : Fin (⌊4 * τ⌋₊ + 1))
    (hj : binnedWordAverage (fun i => primeSubsetPrior P (Q i)) F
      (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) j ≠ 0) :
    τ / 2 ≤ (j.val : ℝ) ∧ (j.val : ℝ) ≤ 4 * τ ∧ 0 < j.val := by
  obtain ⟨w, hwj, hw⟩ := binnedWordAverage_support _ _ _ _ hj
  have hs := supported_character_word_bounds m P U T Q hP hzero hsucc b τ hsize htop hbulk w hw
  have hjval : j.val = ⌊∑ i, Real.log (w i : ℝ)⌋₊ := by
    rw [← hwj]
    exact wordLogBin_val τ _ hs.2
  have hlo := Nat.lt_floor_add_one (∑ i, Real.log (w i : ℝ))
  have hhi := Nat.floor_le (show 0 ≤ ∑ i, Real.log (w i : ℝ) by linarith [hs.1])
  have hjlo : τ / 2 ≤ (j.val : ℝ) := by rw [hjval]; linarith [hs.1]
  refine ⟨hjlo, ?_, ?_⟩
  · rw [hjval]; exact hhi.trans hs.2
  · have : (0 : ℝ) < j.val := by linarith
    exact_mod_cast this


theorem wordCopyPrior_word_support {A : Type*} (k nc : ℕ)
    (μ : Fin k → A → ℝ) (ν : Fin nc → A → ℝ)
    (y : Fin ((k + nc) + (k + nc)) → A)
    (hy : productPrior (Fin.append (Fin.append μ ν) (Fin.append μ ν)) y ≠ 0) :
    productPrior μ ((wordCopyEquiv A k nc).symm y).1.1 ≠ 0 ∧
      productPrior μ ((wordCopyEquiv A k nc).symm y).2.1 ≠ 0 := by
  have h := wordCopyPrior μ ν ((wordCopyEquiv A k nc).symm y)
  rw [Equiv.apply_symm_apply] at h
  rw [h] at hy
  change (productPrior μ _ * productPrior ν _) *
    (productPrior μ _ * productPrior ν _) ≠ 0 at hy
  exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hy).1).1,
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hy).2).1⟩

theorem character_initial_word_support (m nc : ℕ) (P U T : Finset ℕ)
    (Q : Fin (m + 1) → Finset ℕ) (R : Fin nc → Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hzero : Q 0 = T)
    (hsucc : ∀ i : Fin m, Q i.succ = U)
    (b τ : ℝ) (hsize : (m : ℝ) * b ≤ τ)
    (htop : ∀ p ∈ T, τ ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 3 * τ)
    (hbulk : ∀ p ∈ U, Real.log (p : ℝ) ≤ b)
    (y : Fin (((m + 1) + nc) + ((m + 1) + nc)) → P)
    (hy : productPrior (fun i => primeSubsetPrior P
      (Fin.append (Fin.append Q R) (Fin.append Q R) i)) y ≠ 0) :
    (∑ i, Real.log (((wordCopyEquiv P (m + 1) nc).symm y).1.1 i : ℝ)) ≤ 4 * τ ∧
    (∑ i, Real.log (((wordCopyEquiv P (m + 1) nc).symm y).2.1 i : ℝ)) ≤ 4 * τ := by
  have he : (fun i => primeSubsetPrior P
      (Fin.append (Fin.append Q R) (Fin.append Q R) i)) =
      Fin.append (Fin.append (fun i => primeSubsetPrior P (Q i))
        (fun i => primeSubsetPrior P (R i)))
        (Fin.append (fun i => primeSubsetPrior P (Q i)) (fun i => primeSubsetPrior P (R i))) := by
    change (primeSubsetPrior P ∘ Fin.append (Fin.append Q R) (Fin.append Q R)) = _
    rw [← map_fin_append, ← map_fin_append]
    rfl
  rw [he] at hy
  have hw := wordCopyPrior_word_support (m + 1) nc _ _ y hy
  exact ⟨(supported_character_word_bounds m P U T Q hP hzero hsucc b τ hsize htop hbulk _ hw.1).2,
    (supported_character_word_bounds m P U T Q hP hzero hsucc b τ hsize htop hbulk _ hw.2).2⟩

theorem character_select_supported_bin (m : ℕ) (L X A C δ b τ : ℝ)
    (hm : 1 ≤ m) (hLm : L ≤ m) (hX : 0 < X) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hτ : 2 ≤ τ)
    (P U T : Finset ℕ) (Q : Fin (m + 1) → Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hzero : Q 0 = T)
    (hsucc : ∀ i : Fin m, Q i.succ = U) (hsize : (m : ℝ) * b ≤ τ)
    (htop : ∀ p ∈ T, τ ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 3 * τ)
    (hbulk : ∀ p ∈ U, Real.log (p : ℝ) ≤ b)
    (E : Finset ℕ) (hE : Real.sqrt X * Real.exp (-A * m) ≤ E.card)
    (F : ℕ → Fin (m + 1) → P → ℂ)
    (hcount : (Fintype.card (Fin (⌊4 * τ⌋₊ + 1)) : ℝ) ≤ Real.exp (C * L))
    (hmean : ∀ x ∈ E, ∀ i, δ ≤ ‖∑ p : P, (primeSubsetPrior P (Q i) p : ℂ) * F x i p‖) :
    ∃ j : Fin (⌊4 * τ⌋₊ + 1), τ / 2 ≤ (j.val : ℝ) ∧
      (j.val : ℝ) ≤ 4 * τ ∧ 0 < j.val ∧
      ∃ S : Finset ℕ, S ⊆ E ∧ S.Nonempty ∧
        Real.sqrt X * Real.exp (-(A + C) * m) ≤ S.card ∧
        ∀ x ∈ S, Real.exp (-(C - 2 * Real.log δ) * m) ≤
          ‖binnedWordAverage (fun i => primeSubsetPrior P (Q i)) (F x)
            (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) j‖ := by
  obtain ⟨j, S, hSE, hSne, hScard, hword⟩ := character_word_bin_selection m L X A C δ
    hm hLm hX hC hδ hδ1 E hE (fun i => primeSubsetPrior P (Q i)) F
    (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) hcount hmean
  obtain ⟨x, hx⟩ := hSne
  have hn : binnedWordAverage (fun i => primeSubsetPrior P (Q i)) (F x)
      (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) j ≠ 0 :=
    norm_pos_iff.mp ((Real.exp_pos _).trans_le (hword x hx))
  obtain ⟨hjl, hju, hjpos⟩ := supported_character_bin_bounds m P U T Q hP hzero hsucc
    b τ hτ hsize htop hbulk (F x) j hn
  exact ⟨j, hjl, hju, hjpos, S, hSE, ⟨x, hx⟩, hScard, hword⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterSelectionScales.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem eventual_character_tail_count_rate (a β D : ℝ) (ha : 0 < a) (hβ : 0 ≤ β) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : ℕ) (T : ℝ) (E : Finset ℕ),
      L ≤ m → 0 < T → Real.log T ≤ β * L + D →
      a * Real.exp (T / 2) / T ^ 3 ≤ E.card →
      Real.sqrt (Real.exp T) * Real.exp (-(3 * β + 1) * m) ≤ E.card := by
  have he : ∀ᶠ L : ℝ in atTop, Real.exp (-L) ≤ a * Real.exp (-3 * D) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (by positivity)
  filter_upwards [he] with L he m T E hLm hT hlog hE
  apply le_trans _ hE
  have hp : T ^ 3 ≤ Real.exp (3 * (β * L + D)) := by
    calc
      T ^ 3 = Real.exp (3 * Real.log T) := by
        rw [show (3 : ℝ) = (3 : ℕ) from rfl, Real.exp_nat_mul, Real.exp_log hT]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hcoef : 0 ≤ 3 * β + 1 := by linarith
  have hexp : Real.exp (-(3 * β + 1) * m) * T ^ 3 ≤ a := by
    calc
      _ ≤ Real.exp (-(3 * β + 1) * L) * Real.exp (3 * (β * L + D)) :=
        mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) hp (by positivity) (by positivity)
      _ = Real.exp (-L) * Real.exp (3 * D) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      _ ≤ (a * Real.exp (-3 * D)) * Real.exp (3 * D) :=
        mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
      _ = a := by rw [mul_assoc, ← Real.exp_add]; simp
  have hs : Real.sqrt (Real.exp T) = Real.exp (T / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1; ring
  rw [hs]
  apply (le_div_iff₀ (pow_pos hT 3)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg (T / 2))]

theorem eventual_character_bin_count (β D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ τ : ℝ, 1 ≤ τ → Real.log τ ≤ β * L + D →
      (Fintype.card (Fin (⌊4 * τ⌋₊ + 1)) : ℝ) ≤ Real.exp ((β + 1) * L) := by
  filter_upwards [eventually_ge_atTop (D + Real.log 5)] with L hL τ hτ hlog
  have hc := wordLogBin_count τ hτ
  have hpos : (0 : ℝ) < Fintype.card (Fin (⌊4 * τ⌋₊ + 1)) := by simp only [Fintype.card_fin]; positivity
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (by nlinarith only [hc, hlog, hL])


noncomputable def characterEndpointExtension (E : Finset ℕ) (x₀ : ℕ)
    (G : ℕ → ℕ → ℂ) (x p : ℕ) : ℂ := if x ∈ E then G x p else G x₀ p

@[simp] theorem characterEndpointExtension_of_mem (E : Finset ℕ) (x₀ : ℕ)
    (G : ℕ → ℕ → ℂ) {x : ℕ} (hx : x ∈ E) (p : ℕ) :
    characterEndpointExtension E x₀ G x p = G x p := ite_eq_left hx

theorem characterEndpointExtension_property (E : Finset ℕ) (x₀ : ℕ) (hx₀ : x₀ ∈ E)
    (G : ℕ → ℕ → ℂ) (A : (ℕ → ℂ) → Prop)
    (h : ∀ x ∈ E, A (G x)) :
    ∀ x, A (characterEndpointExtension E x₀ G x) := by
  intro x
  by_cases hx : x ∈ E
  · have he : characterEndpointExtension E x₀ G x = G x := by
      funext p
      exact ite_eq_left hx
    rw [he]
    exact h x hx
  · have he : characterEndpointExtension E x₀ G x = G x₀ := by
      funext p
      exact ite_eq_right hx
    rw [he]
    exact h x₀ hx₀

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterPoissonCutoff.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter


theorem eventual_character_poisson_cutoff (C H : ℝ) (hH : 0 ≤ H) :
    ∀ᶠ m : ℝ in atTop, ∀ Δ : ℝ, 0 ≤ Δ →
      H * Real.exp (Δ + C) ≤ naturalTransferCutoff Δ m 0 := by
  filter_upwards [Real.tendsto_sqrt_atTop.eventually
      (eventually_ge_atTop ((C + Real.log (2 * (H + 1))) / 2)),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (Real.log 2 / 2))]
      with m hm hlog Δ hΔ
  have hE : Real.log 2 ≤ Δ + 2 * Real.sqrt m := by linarith
  have he := (natural_exp_cutoff_bounds (Δ + 2 * Real.sqrt m) hE).2.2
  have hg : C + Real.log (2 * (H + 1)) ≤ 2 * Real.sqrt m := by linarith
  have hh := Real.exp_le_exp.mpr hg
  rw [Real.exp_add, Real.exp_log (by positivity : 0 < 2 * (H + 1))] at hh
  have hscale := mul_le_mul_of_nonneg_left hh (Real.exp_nonneg Δ)
  have hnonneg : 0 ≤ Real.exp Δ * Real.exp C := by positivity
  have he' : Real.exp (Δ + 2 * Real.sqrt m) ≤
      2 * (naturalTransferCutoff Δ m 0 : ℝ) := by
    simpa only [naturalTransferCutoff, transferErrorScale, pow_zero, one_mul, mul_one] using he
  rw [Real.exp_add] at he' ⊢
  nlinarith only [hscale, he', hnonneg]

theorem eventual_character_poisson_window (z d C H α : ℝ)
    (hz : 1 ≤ z) (hd : 0 ≤ d) (hH : 0 ≤ H) (hα : 0 < α) :
    ∀ᶠ L : ℝ in atTop,
      let m := ⌊z * L⌋₊
      let Δ := d * (m : ℝ)
      let N := naturalTransferCutoff Δ m 0
      H * Real.exp (Δ + C) ≤ N ∧
        ∀ p : ℕ, Real.exp (Real.exp (α * L)) ≤ p → H * Real.exp (Δ + C) < p := by
  have hz0 : 0 < z := by linarith
  filter_upwards [eventually_bulkCount_bounds z hz0,
    eventually_bulkCount z hz0 _
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventual_character_poisson_cutoff C H hH)),
    eventual_natural_cutoff_below_primes 0 d z α 1 hd hz0.le hα (by norm_num)]
      with L hm hN hp
  dsimp only
  have hbound := hN (d * (⌊z * L⌋₊ : ℝ)) (mul_nonneg hd (Nat.cast_nonneg _))
  refine ⟨hbound, ?_⟩
  intro p hmin
  have hm1 : (1 : ℝ) ≤ ⌊z * L⌋₊ := by exact_mod_cast hm.2.1
  have hmin' : Real.exp (1 * Real.exp (α * L)) ≤ (p : ℝ) := by
    simpa only [one_mul] using hmin
  exact hbound.trans_lt (by exact_mod_cast hp _ hm1 hm.2.2.1 p hmin' 0 (Nat.zero_le _))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseWeightUniformBound.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

 theorem elementaryTruncation_range {n : ℕ} (b : Fin n → ℂ) (K : ℕ) :
    elementaryTruncation b K = ∑ j ∈ Finset.range (K + 1), elementaryCoefficient b j := by
  let T := Finset.univ.powerset.filter (fun I : Finset (Fin n) => I.card ≤ K)
  have hmap : ∀ I ∈ T, I.card ∈ Finset.range (K + 1) := by
    intro I hI
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hI).2)
  have he := Finset.sum_fiberwise_of_maps_to hmap (fun I => ∏ i ∈ I, b i)
  change _ = elementaryTruncation b K at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro j hj
  unfold elementaryCoefficient
  apply Finset.sum_congr
  · ext I
    simp only [T, Finset.mem_filter]
    have hjK := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    constructor
    · rintro ⟨⟨hp, _⟩, he⟩
      exact ⟨hp, he⟩
    · rintro ⟨hp, rfl⟩
      exact ⟨⟨hp, hjK⟩, rfl⟩
  · intro I hI
    rfl

 theorem elementaryCoefficient_norm_le_choose {n : ℕ} (b : Fin n → ℂ)
    (hb : ∀ i, ‖b i‖ ≤ 1) (j : ℕ) :
    ‖elementaryCoefficient b j‖ ≤ n.choose j := by
  unfold elementaryCoefficient
  calc
    _ ≤ ∑ I ∈ Finset.univ.powerset.filter (fun I : Finset (Fin n) => I.card = j),
      ‖∏ i ∈ I, b i‖ := norm_sum_le _ _
    _ ≤ ∑ _I ∈ Finset.univ.powerset.filter (fun I : Finset (Fin n) => I.card = j), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro I hI
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hb i)
    _ = _ := by rw [← Finset.powersetCard_eq_filter]; simp

 theorem elementaryTruncation_norm_le {n : ℕ} (b : Fin n → ℂ)
    (hb : ∀ i, ‖b i‖ ≤ 1) (K : ℕ) :
    ‖elementaryTruncation b K‖ ≤ (K + 1 : ℝ) * (n + 1 : ℝ) ^ K := by
  rw [elementaryTruncation_range]
  calc
    _ ≤ ∑ j ∈ Finset.range (K + 1), ‖elementaryCoefficient b j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (K + 1), (n + 1 : ℝ) ^ K := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ (n.choose j : ℝ) := elementaryCoefficient_norm_le_choose b hb j
        _ ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
        _ ≤ (n + 1 : ℝ) ^ j := by gcongr; linarith
        _ ≤ (n + 1 : ℝ) ^ K :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ = _ := by simp

 theorem localSparseKernel_norm_le_one {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (x : ZMod p) : ‖localSparseKernel E x‖ ≤ 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hc : (E.card : ℝ) ≤ p := by
    have hh := Finset.card_le_card (Finset.subset_univ E)
    simpa only [Finset.card_univ, ZMod.card] using (Nat.cast_le (α := ℝ)).mpr hh
  apply (sparseAdditiveKernel_norm_le E (17 / 20) (by norm_num) x).trans
  have he : (E.card : ℝ) / p ≤ 1 := (div_le_one hp).mpr hc
  calc
    _ = (17 / 20 : ℝ) * (E.card / p) := by ring
    _ ≤ (17 / 20 : ℝ) * 1 := mul_le_mul_of_nonneg_left he (by norm_num)
    _ ≤ 1 := by norm_num

 theorem sparseSubsetWeight_uniform_bound {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (K : ℕ) (x : ∀ i, ZMod (p i)) :
    sparseSubsetWeight p S K x ≤ ((K + 1 : ℝ) * (n + 1 : ℝ) ^ K) ^ 2 := by
  exact pow_le_pow_left₀ (norm_nonneg _)
    (elementaryTruncation_norm_le _ (fun i => localSparseKernel_norm_le_one _ _) K) 2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseWeightGrowth.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem sparse_weight_uniform_exponential (C L : ℝ) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (n : ℕ) (hn : (n : ℝ) ≤ Real.exp (Real.exp ((9 / 10 : ℝ) * L))) :
    (((sparseTruncationDegree C L : ℕ) + 1 : ℝ) *
      (n + 1 : ℝ) ^ sparseTruncationDegree C L) ^ 2 ≤
      Real.exp ((6 * C + 8) * L * Real.exp ((9 / 10 : ℝ) * L)) := by
  let K := sparseTruncationDegree C L
  let E := Real.exp ((9 / 10 : ℝ) * L)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hK : (K : ℝ) ≤ (C + 1) * L := by
    have hh := (Nat.ceil_lt_add_one (mul_nonneg hC (show 0 ≤ L by linarith))).le
    change (K : ℝ) ≤ C * L + 1 at hh
    nlinarith
  have hKexp : (K + 1 : ℝ) ≤ Real.exp ((C + 2) * L) := by
    apply le_trans _ (Real.add_one_le_exp ((C + 2) * L))
    nlinarith
  have hnexp : (n + 1 : ℝ) ≤ Real.exp (2 * E) := by
    have he := Real.add_one_le_exp E
    have hh : (n + 1 : ℝ) ≤ 2 * Real.exp E := by
      have hh' : 1 ≤ Real.exp E := Real.one_le_exp (by linarith)
      dsimp [E] at hh'
      linarith
    apply hh.trans
    calc
      _ ≤ Real.exp E * Real.exp E := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hp : (n + 1 : ℝ) ^ K ≤ Real.exp ((K : ℝ) * (2 * E)) := by
    calc
      _ ≤ (Real.exp (2 * E)) ^ K := pow_le_pow_left₀ (by positivity) hnexp K
      _ = _ := (Real.exp_nat_mul _ _).symm
  have hh : ((K + 1 : ℝ) * (n + 1 : ℝ) ^ K) ^ 2 ≤
      (Real.exp ((C + 2) * L) * Real.exp ((K : ℝ) * (2 * E))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul hKexp hp (by positivity) (Real.exp_nonneg _)) 2
  apply hh.trans
  rw [← Real.exp_add, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_right hK (show 0 ≤ E by linarith)
  have hCmul := mul_le_mul_of_nonneg_left hE (show 0 ≤ (C + 2) * L by positivity)
  dsimp [K, E] at *
  norm_num
  nlinarith

 theorem eventual_sparse_weight_subpower (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ,
      (n : ℝ) ≤ Real.exp (Real.exp ((9 / 10 : ℝ) * L)) →
      (((sparseTruncationDegree C L : ℕ) + 1 : ℝ) *
        (n + 1 : ℝ) ^ sparseTruncationDegree C L) ^ 2 ≤
        Real.exp (δ * Real.exp L) := by
  have hs := ((isLittleO_pow_exp_pos_mul_atTop 1
    (show (0 : ℝ) < 1 / 10 by norm_num)).const_mul_left (6 * C + 8)).bound hδ
  filter_upwards [hs, eventually_ge_atTop (1 : ℝ)] with L hsmall hL n hn
  apply (sparse_weight_uniform_exponential C L hC hL n hn).trans
  apply Real.exp_le_exp.mpr
  have hsmall' : (6 * C + 8) * L ≤ δ * Real.exp ((1 / 10 : ℝ) * L) := by
    simpa only [pow_one, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (6 * C + 8) * L),
      abs_of_pos (Real.exp_pos _)] using hsmall
  have hh := mul_le_mul_of_nonneg_right hsmall' (Real.exp_nonneg ((9 / 10 : ℝ) * L))
  have he : Real.exp ((1 / 10 : ℝ) * L) * Real.exp ((9 / 10 : ℝ) * L) = Real.exp L := by
    rw [← Real.exp_add]
    congr 1
    ring
  rwa [mul_assoc δ, he] at hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparsePrimeFamilyCard.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

 theorem prime_family_injective {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i).Coprime (p j))) : Function.Injective p := by
  intro i j he
  by_contra hij
  have hh := hc hij
  change (p i).Coprime (p j) at hh
  rw [he, Nat.coprime_self] at hh
  exact (Fact.out : (p j).Prime).ne_one hh

 theorem sparse_prime_family_card {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (L : ℝ) (hp : ∀ i, Real.log (p i) ≤ Real.exp ((9 / 10 : ℝ) * L)) :
    (n : ℝ) ≤ Real.exp (Real.exp ((9 / 10 : ℝ) * L)) := by
  let R := Real.exp (Real.exp ((9 / 10 : ℝ) * L))
  have hsub : Finset.univ.image p ⊆ Finset.Icc 1 ⌊R⌋₊ := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    refine Finset.mem_Icc.mpr ⟨(Fact.out : (p i).Prime).one_le, Nat.le_floor ?_⟩
    exact (Real.log_le_iff_le_exp (by exact_mod_cast (Fact.out : (p i).Prime).pos)).mp (hp i)
  have hn : n ≤ ⌊R⌋₊ := by
    have hh := Finset.card_le_card hsub
    simpa only [Finset.card_image_of_injective _ (prime_family_injective p hc),
      Finset.card_univ, Fintype.card_fin, Nat.card_Icc, Nat.sub_zero, Nat.add_sub_cancel] using hh
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (Real.exp_nonneg _))

end Ostmann

end OAI

end
