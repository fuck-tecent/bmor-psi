import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedExternalSupportedEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CenteredRamanujanKernel

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/NonnegativeSparseWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem elementaryTruncation_conj {n : ℕ} (b : Fin n → ℂ)
    (hb : ∀ i, conj (b i) = b i) (K : ℕ) :
    conj (elementaryTruncation b K) = elementaryTruncation b K := by
  simp only [elementaryTruncation, map_sum, map_prod, hb]

theorem localSparseKernel_spectrum_real {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (x : ZMod p) :
    (localSparseKernel (largeTransformSpectrum (normalizedResidueTransform S)) x).im = 0 := by
  exact sparseAdditiveKernel_real _
    (largeTransformSpectrum_neg _ (normalizedResidueTransform_neg S)) (17 / 20) x

noncomputable def sparseSubsetWeight {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (K : ℕ) (x : ∀ i, ZMod (p i)) : ℝ :=
  ‖elementaryTruncation (fun i => localSparseKernel
    (largeTransformSpectrum (normalizedResidueTransform (S i))) (x i)) K‖ ^ 2

theorem sparseSubsetWeight_nonneg {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (K : ℕ) (x : ∀ i, ZMod (p i)) :
    0 ≤ sparseSubsetWeight p S K x := sq_nonneg _

theorem sparseSubsetWeight_complex {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (S : ∀ i, Finset (ZMod (p i))) (K : ℕ) (x : ∀ i, ZMod (p i)) :
    (sparseSubsetWeight p S K x : ℂ) =
      elementaryTruncation (fun i => localSparseKernel
        (largeTransformSpectrum (normalizedResidueTransform (S i))) (x i)) K ^ 2 := by
  let b := fun i => localSparseKernel (largeTransformSpectrum (normalizedResidueTransform (S i))) (x i)
  have hb (i) : conj (b i) = b i := by
    have hi : (b i).im = 0 := localSparseKernel_spectrum_real (S i) (x i)
    apply Complex.ext <;> simp [hi]
  have he := elementaryTruncation_conj b hb K
  have hh := Complex.mul_conj' (elementaryTruncation b K)
  rw [he, ← pow_two] at hh
  simpa only [sparseSubsetWeight, Complex.ofReal_pow, b] using hh.symm

theorem sparseSubsetWeight_point_pairing {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (S : ∀ i, Finset (ZMod (p i))) (K : ℕ)
    (a b : ∀ i, ZMod (p i)) (ha : ∀ i, a i ∈ S i)
    (hb : ∀ i, b i ∈ Finset.univ \ S i) :
    kernelPairingLinearMap (tensorPointCoordinates p S a)
      (tensorPointCoordinates p (fun i => Finset.univ \ S i) b)
      (truncatedSparseTensorKernel p S K) =
        (sparseSubsetWeight p S K (fun i => a i - b i) : ℂ) := by
  rw [sparseSubsetWeight_complex]
  exact truncatedSparseTensorKernel_point_pairing p S a b ha hb K

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/AveragedKernelPairing.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def averagedCoordinates {ι α : Type*}
    (A : Finset ι) (V : ι → α → ℂ) (x : α) : ℂ :=
  (A.card : ℂ)⁻¹ * ∑ a ∈ A, V a x

theorem kernelPairing_sum_left {ι α β : Type*} [Fintype α] [Fintype β]
    (A : Finset ι) (V : ι → α → ℂ) (g : β → ℂ) (M : α → β → ℂ) :
    kernelPairingLinearMap (fun x => ∑ a ∈ A, V a x) g M =
      ∑ a ∈ A, kernelPairingLinearMap (V a) g M := by
  change (∑ x, conj (∑ a ∈ A, V a x) * ∑ y, M x y * g y) = _
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

theorem kernelPairing_sum_right {ι α β : Type*} [Fintype α] [Fintype β]
    (A : Finset ι) (f : α → ℂ) (V : ι → β → ℂ) (M : α → β → ℂ) :
    kernelPairingLinearMap f (fun y => ∑ a ∈ A, V a y) M =
      ∑ a ∈ A, kernelPairingLinearMap f (V a) M := by
  change (∑ x, conj (f x) * ∑ y, M x y * ∑ a ∈ A, V a y) = _
  simp only [Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := A)]
  change _ = ∑ a ∈ A, ∑ x, conj (f x) * ∑ y, M x y * V a y
  simp only [Finset.mul_sum]

theorem kernelPairing_const_mul {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℂ) (g : β → ℂ) (M : α → β → ℂ) (c d : ℂ) :
    kernelPairingLinearMap (fun x => c * f x) (fun y => d * g y) M =
      conj c * d * kernelPairingLinearMap f g M := by
  change (∑ x, conj (c * f x) * ∑ y, M x y * (d * g y)) =
    conj c * d * ∑ x, conj (f x) * ∑ y, M x y * g y
  simp only [map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem kernelPairing_averages {ι κ α β : Type*} [Fintype α] [Fintype β]
    (A : Finset ι) (B : Finset κ) (V : ι → α → ℂ) (W : κ → β → ℂ)
    (M : α → β → ℂ) :
    kernelPairingLinearMap (averagedCoordinates A V) (averagedCoordinates B W) M =
      (A.card : ℂ)⁻¹ * (B.card : ℂ)⁻¹ *
        ∑ a ∈ A, ∑ b ∈ B, kernelPairingLinearMap (V a) (W b) M := by
  change kernelPairingLinearMap (fun x => (A.card : ℂ)⁻¹ * ∑ a ∈ A, V a x)
    (fun y => (B.card : ℂ)⁻¹ * ∑ b ∈ B, W b y) M = _
  rw [kernelPairing_const_mul]
  simp only [map_inv₀, map_natCast, kernelPairing_sum_left, kernelPairing_sum_right]
  rw [Finset.sum_comm]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/FiniteCoordinateEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem kernelPairing_identity {α : Type*} [Fintype α] (f g : α → ℂ) :
    kernelPairingLinearMap f g (fun x y => if y = x then 1 else 0) =
      ∑ x, conj (f x) * g x := by
  change (∑ x, conj (f x) * ∑ y, (if y = x then 1 else 0) * g y) = _
  simp

theorem averagedCoordinates_inner {ι κ α : Type*} [Fintype α]
    (A : Finset ι) (B : Finset κ) (V : ι → α → ℂ) (W : κ → α → ℂ) :
    (∑ x, conj (averagedCoordinates A V x) * averagedCoordinates B W x) =
      (A.card : ℂ)⁻¹ * (B.card : ℂ)⁻¹ *
        ∑ a ∈ A, ∑ b ∈ B, ∑ x, conj (V a x) * W b x := by
  have hh := kernelPairing_averages A B V W (fun x y => if y = x then 1 else 0)
  simpa only [kernelPairing_identity] using hh

theorem countingVectorNorm_sq_complex {α : Type*} [Fintype α] (f : α → ℂ) :
    ((countingVectorNorm f ^ 2 : ℝ) : ℂ) = ∑ x, conj (f x) * f x := by
  rw [countingVectorNorm_sq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  simpa only [Complex.ofReal_pow, mul_comm] using (Complex.mul_conj' (f x)).symm

theorem productVector_inner {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (f g : ∀ i, α i → ℂ) :
    (∑ x : (∀ i, α i), conj (∏ i, f i (x i)) * ∏ i, g i (x i)) =
      ∏ i, ∑ x, conj (f i x) * g i x := by
  simp only [map_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => conj (f i x) * g i x)).symm

noncomputable def centeredSubsetVector {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (T : Finset (Fin n))
    (a : ∀ i, ZMod (p i)) (x : ∀ i : T, ZMod (p i)) : ℂ :=
  ∏ i : T, centeredSupportProjection (S i) (residuePointVector (a i)) (x i)

noncomputable def centeredSubsetEnergy {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (T : Finset (Fin n)) {ι : Type*}
    (A : Finset ι) (a : ι → ∀ i, ZMod (p i)) : ℝ :=
  countingVectorNorm (averagedCoordinates A (fun x => centeredSubsetVector p S T (a x))) ^ 2

theorem centeredSubsetEnergy_formula {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (T : Finset (Fin n)) {ι : Type*}
    (A : Finset ι) (a : ι → ∀ i, ZMod (p i)) :
    (centeredSubsetEnergy p S T A a : ℂ) =
      (A.card : ℂ)⁻¹ * (A.card : ℂ)⁻¹ * ∑ x ∈ A, ∑ y ∈ A,
        ∏ i ∈ T, ∑ z, conj (centeredSupportProjection (S i) (residuePointVector (a x i)) z) *
          centeredSupportProjection (S i) (residuePointVector (a y i)) z := by
  rw [centeredSubsetEnergy, countingVectorNorm_sq_complex, averagedCoordinates_inner]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have hh := productVector_inner (ι := T) (α := fun i : T => ZMod (p i))
    (fun i z => centeredSupportProjection (S i) (residuePointVector (a x i)) z)
    (fun i z => centeredSupportProjection (S i) (residuePointVector (a y i)) z)
  unfold centeredSubsetVector
  have hp := Finset.prod_coe_sort T (fun i : Fin n => ∑ z : ZMod (p i),
    conj (centeredSupportProjection (S i) (residuePointVector (a x i)) z) *
      centeredSupportProjection (S i) (residuePointVector (a y i)) z)
  convert hh.trans hp using 1
  apply Finset.sum_congr
  · ext z
    simp
  · intro z _
    rfl

theorem centeredSubsetEnergy_nonneg {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (T : Finset (Fin n)) {ι : Type*}
    (A : Finset ι) (a : ι → ∀ i, ZMod (p i)) :
    0 ≤ centeredSubsetEnergy p S T A a := sq_nonneg _

theorem centeredSubsetEnergy_empty {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) {ι : Type*}
    (A : Finset ι) (hA : A.Nonempty) (a : ι → ∀ i, ZMod (p i)) :
    centeredSubsetEnergy p S ∅ A a = 1 := by
  have hAc : (A.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hA).ne'
  rw [centeredSubsetEnergy, countingVectorNorm_sq]
  simp [averagedCoordinates, centeredSubsetVector, hAc]

end Ostmann

end OAI

end
