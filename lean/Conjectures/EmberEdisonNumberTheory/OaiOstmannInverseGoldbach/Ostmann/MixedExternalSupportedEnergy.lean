import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TruncatedModePairing
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TruncatedBilinearCube
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.IntervalArithmeticStep
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopConditions
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkBoxReassembly
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetTreeData
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkPairPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentInvariantCharacter
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AveragedArithmeticTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.NormalizedFourierProfile
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularOffDiagonal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterTargetGaps

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/FiniteKernelPairing.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def kernelPairingLinearMap {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℂ) (g : β → ℂ) : (α → β → ℂ) →ₗ[ℂ] ℂ where
  toFun M := ∑ x, conj (f x) * ∑ y, M x y * g y
  map_add' M N := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c M := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring

theorem kernelPairing_polynomial {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℂ) (g : β → ℂ) (c : ℕ → ℕ → α → β → ℂ) (N : ℕ) (u v : ℂ) :
    kernelPairingLinearMap f g (finitePolynomial₂ c N u v) =
      finitePolynomial₂ (fun i j => kernelPairingLinearMap f g (c i j)) N u v := by
  simp only [finitePolynomial₂, finitePolynomial, map_sum, map_smul]

theorem kernelPairing_rectangular {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℂ) (g : β → ℂ) (c : ℕ → ℕ → α → β → ℂ) (N K : ℕ) :
    kernelPairingLinearMap f g (rectangularPolynomialSum c N K) =
      rectangularPolynomialSum (fun i j => kernelPairingLinearMap f g (c i j)) N K := by
  unfold rectangularPolynomialSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp only [map_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseTruncatedWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def tensorPointCoordinates {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (a : ∀ i, ZMod (p i))
    (x : ∀ i, Option (ZMod (p i))) : ℂ :=
  ∏ i, residuePointCoordinates (S i) (a i) (x i)

theorem sparseTensorCoefficient_point_pairing {n : ℕ}
    (p : Fin n → ℕ) [∀ i, NeZero (p i)] (S : ∀ i, Finset (ZMod (p i)))
    (a b : ∀ i, ZMod (p i)) (ha : ∀ i, a i ∈ S i)
    (hb : ∀ i, b i ∈ Finset.univ \ S i)
    (j k : ℕ) (hj : j < n + 1) (hk : k < n + 1) :
    kernelPairingLinearMap (tensorPointCoordinates p S a)
      (tensorPointCoordinates p (fun i => Finset.univ \ S i) b)
      (sparseTensorCoefficient p S j k) =
        elementaryCoefficient (fun i => localSparseKernel
          (largeTransformSpectrum (normalizedResidueTransform (S i))) (a i - b i)) j *
        elementaryCoefficient (fun i => localSparseKernel
          (largeTransformSpectrum (normalizedResidueTransform (S i))) (a i - b i)) k := by
  apply finitePolynomial₂_coefficient_unique (N := n + 1) _ _ _ j k hj hk
  intro u v
  rw [← kernelPairing_polynomial, ← sparseTensorKernel_polynomial,
    elementaryCoefficient_product]
  change (∑ x, conj (∏ i, residuePointCoordinates (S i) (a i) (x i)) *
    ∑ y, sparseTensorKernel p S u v x y *
      ∏ i, residuePointCoordinates (Finset.univ \ S i) (b i) (y i)) = _
  rw [sparseTensorKernel_point_identity p S a b ha hb u v, Finset.prod_mul_distrib]

theorem truncatedSparseTensorKernel_point_pairing {n : ℕ}
    (p : Fin n → ℕ) [∀ i, NeZero (p i)] (S : ∀ i, Finset (ZMod (p i)))
    (a b : ∀ i, ZMod (p i)) (ha : ∀ i, a i ∈ S i)
    (hb : ∀ i, b i ∈ Finset.univ \ S i) (K : ℕ) :
    kernelPairingLinearMap (tensorPointCoordinates p S a)
      (tensorPointCoordinates p (fun i => Finset.univ \ S i) b)
      (truncatedSparseTensorKernel p S K) =
        elementaryTruncation (fun i => localSparseKernel
          (largeTransformSpectrum (normalizedResidueTransform (S i))) (a i - b i)) K ^ 2 := by
  unfold truncatedSparseTensorKernel
  rw [kernelPairing_rectangular]
  rw [← elementaryTruncation_square]
  unfold rectangularPolynomialSum
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : j ≤ K ∧ k ≤ K
  · simp only [h]
    exact sparseTensorCoefficient_point_pairing p S a b ha hb j k
      (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)
  · simp only [h, ite_false]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/MixedExternalAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

abbrev MixedExternalPoint (B A : Type*) (N : ℕ) (u v r w : ℝ) :=
  transferFrequencyRange N × (B → A) ×
    (Finset.Ioc ⌊Real.exp r⌋₊ ⌊Real.exp w⌋₊) × (Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊)

noncomputable def mixedExternalPrior {B A : Type*} [Fintype B]
    (ν : B → A → ℝ) (N : ℕ) (u v r w center : ℝ)
    (x : MixedExternalPoint B A N u v r w) : ℝ :=
  (∏ b, ν b (x.2.1 b)) *
    (if (x.2.2.1.val).Prime then (x.2.2.1.val : ℝ)⁻¹ else 0) *
      integerResidueAtom 1 0 center x.2.2.2.val

noncomputable def mixedExternalAverage {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (N : ℕ) (u v r w center : ℝ)
    (F : ℤ → (B → A) → ℝ → ℝ → ℂ) : ℂ :=
  ∑ s : transferFrequencyRange N, ∑ y : B → A, ((∏ b, ν b (y b) : ℝ) : ℂ) *
    complexPrimeInterval 1 0 r w (fun z =>
      complexIntegerInterval 1 0 u v center (fun x => F s.val y x z))

theorem mixedExternalPrior_nonneg {B A : Type*} [Fintype B]
    (ν : B → A → ℝ) (hν : ∀ b a, 0 ≤ ν b a)
    (N : ℕ) (u v r w center : ℝ) (x : MixedExternalPoint B A N u v r w) :
    0 ≤ mixedExternalPrior ν N u v r w center x := by
  unfold mixedExternalPrior
  apply mul_nonneg
  · exact mul_nonneg (Finset.prod_nonneg fun b _ => hν b _) (by split_ifs <;> positivity)
  · exact integerResidueAtom_nonneg 1 0 center _

theorem mixedExternalAverage_finite {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (N : ℕ) (u v r w center : ℝ)
    (F : ℤ → (B → A) → ℝ → ℝ → ℂ) :
    mixedExternalAverage ν N u v r w center F =
      ∑ x : MixedExternalPoint B A N u v r w,
        (mixedExternalPrior ν N u v r w center x : ℂ) *
          F x.1.val x.2.1 (Real.log x.2.2.2.val) (Real.log x.2.2.1.val) := by
  have hp (F : ℝ → ℂ) : complexPrimeInterval 1 0 r w F =
      ∑ p : Finset.Ioc ⌊Real.exp r⌋₊ ⌊Real.exp w⌋₊,
        if (p.val).Prime then F (Real.log p.val) * ((p.val : ℝ)⁻¹ : ℂ) else 0 := by
    rw [Finset.sum_coe_sort _ (fun p : ℕ =>
      if p.Prime then F (Real.log p) * ((p : ℝ)⁻¹ : ℂ) else 0)]
    simp only [complexPrimeInterval, Nat.modEq_one, and_true]
  have hi (F : ℝ → ℂ) : complexIntegerInterval 1 0 u v center F =
      ∑ q : Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊,
        F (Real.log q.val) * (integerResidueAtom 1 0 center q.val : ℂ) := by
    rw [Finset.sum_coe_sort _ (fun q : ℕ =>
      F (Real.log q) * (integerResidueAtom 1 0 center q : ℂ))]
    rfl
  simp only [mixedExternalAverage, hp, hi, MixedExternalPoint,
    Fintype.sum_prod_type, mixedExternalPrior]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hprime : (p.val).Prime
  · simp only [hprime, ite_true, Complex.ofReal_mul]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    push_cast
    ring
  · simp only [hprime, ite_false, mul_zero, zero_mul, Complex.ofReal_zero,
      Finset.sum_const_zero]

theorem mixedExternalAverage_star {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (N : ℕ) (u v r w center : ℝ)
    (F : ℤ → (B → A) → ℝ → ℝ → ℂ) :
    mixedExternalAverage ν N u v r w center (fun s y x z => star (F s y x z)) =
      star (mixedExternalAverage ν N u v r w center F) := by
  simp [mixedExternalAverage_finite]

theorem mixedExternalAverage_correlation_le {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (hν : ∀ b a, 0 ≤ ν b a)
    (N : ℕ) (u v r w center : ℝ)
    (F H : ℤ → (B → A) → ℝ → ℝ → ℂ) :
    ‖mixedExternalAverage ν N u v r w center
      (fun s y x z => F s y x z * star (H s y x z))‖ ≤
      Real.sqrt (mixedExternalAverage ν N u v r w center
        (fun s y x z => (‖F s y x z‖ ^ 2 : ℂ))).re *
      Real.sqrt (mixedExternalAverage ν N u v r w center
        (fun s y x z => (‖H s y x z‖ ^ 2 : ℂ))).re := by
  simp only [mixedExternalAverage_finite, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.star_def,
    ← Complex.ofReal_pow]
  exact weighted_correlation_le_sqrt_energy Finset.univ
    (mixedExternalPrior ν N u v r w center)
    (fun x => F x.1.val x.2.1 (Real.log x.2.2.2.val) (Real.log x.2.2.1.val))
    (fun x => H x.1.val x.2.1 (Real.log x.2.2.2.val) (Real.log x.2.2.1.val))
    (fun x _ => mixedExternalPrior_nonneg ν hν N u v r w center x)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/MixedExternalPermutation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem mixedExternalAverage_selectedBulkSample {B J A : Type*}
    [Fintype B] [Fintype A]
    (slot : J ↪ B) (e : Equiv.Perm J) (ν : B → A → ℝ)
    (hν : ∀ j k, ν (slot j) = ν (slot k))
    (N : ℕ) (u v r w center : ℝ) (F : ℤ → (B → A) → ℝ → ℝ → ℂ) :
    mixedExternalAverage ν N u v r w center
      (fun s y x z => F s (selectedBulkSample slot e y) x z) =
    mixedExternalAverage ν N u v r w center F := by
  unfold mixedExternalAverage
  apply Finset.sum_congr rfl
  intro s _
  exact selectedBulkSample_sum slot e ν hν
    (fun y => complexPrimeInterval 1 0 r w (fun z =>
      complexIntegerInterval 1 0 u v center (fun x => F s.val y x z)))

theorem mixedExternalAverage_relative_pair {B J A : Type*}
    [Fintype B] [Fintype A]
    (slot : J ↪ B) (e f : Equiv.Perm J) (ν : B → A → ℝ)
    (hν : ∀ j k, ν (slot j) = ν (slot k))
    (N : ℕ) (u v r w center : ℝ)
    (F : ℤ → (B → A) → ℝ → ℝ → ℂ) (W : ℤ → (B → A) → ℝ → ℝ → ℂ)
    (hW : ∀ e s y x z, W s (selectedBulkSample slot e y) x z = W s y x z) :
    mixedExternalAverage ν N u v r w center
      (fun s y x z =>
        (F s (selectedBulkSample slot e y) x z *
          star (F s (selectedBulkSample slot f y) x z)) * W s y x z) =
    mixedExternalAverage ν N u v r w center
      (fun s y x z =>
        (F s y x z * star (F s (selectedBulkSample slot (f * e⁻¹) y) x z)) * W s y x z) := by
  rw [← mixedExternalAverage_selectedBulkSample slot e⁻¹ ν hν]
  congr 1
  funext s y x z
  rw [hW, ← selectedBulkSample_mul, ← selectedBulkSample_mul]
  simp only [mul_inv_cancel, selectedBulkSample_one]

theorem mixedExternalAverage_pair_swap {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (N : ℕ) (u v r w center : ℝ)
    (F H : ℤ → (B → A) → ℝ → ℝ → ℂ) (W : ℤ → (B → A) → ℝ → ℝ → ℝ) :
    ‖mixedExternalAverage ν N u v r w center
      (fun s y x z => (F s y x z * star (H s y x z)) * W s y x z)‖ =
    ‖mixedExternalAverage ν N u v r w center
      (fun s y x z => (H s y x z * star (F s y x z)) * W s y x z)‖ := by
  conv_lhs => rw [← norm_star]
  rw [← mixedExternalAverage_star]
  congr 2
  funext s y x z
  simp [mul_comm]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/MixedExternalGram.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem mixedExternalAverage_weighted_correlation_bound {B A : Type*}
    [Fintype B] [Fintype A] (ν : B → A → ℝ) (hν : ∀ b a, 0 ≤ ν b a)
    (N : ℕ) (u v r w center : ℝ)
    (F H : ℤ → (B → A) → ℝ → ℝ → ℂ) (W : ℤ → (B → A) → ℝ → ℝ → ℝ)
    (hW : ∀ s y x z, 0 ≤ W s y x z) (E : ℝ)
    (hF : (mixedExternalAverage ν N u v r w center
      (fun s y x z => (‖F s y x z‖ ^ 2 : ℂ) * W s y x z)).re ≤ E)
    (hH : (mixedExternalAverage ν N u v r w center
      (fun s y x z => (‖H s y x z‖ ^ 2 : ℂ) * W s y x z)).re ≤ E) :
    ‖mixedExternalAverage ν N u v r w center
      (fun s y x z => (F s y x z * star (H s y x z)) * W s y x z)‖ ≤ E := by
  let ρ := mixedExternalPrior ν N u v r w center
  let f := fun x : MixedExternalPoint B A N u v r w =>
    F x.1.val x.2.1 (Real.log x.2.2.2.val) (Real.log x.2.2.1.val)
  let h := fun x : MixedExternalPoint B A N u v r w =>
    H x.1.val x.2.1 (Real.log x.2.2.2.val) (Real.log x.2.2.1.val)
  let vW := fun x : MixedExternalPoint B A N u v r w =>
    W x.1.val x.2.1 (Real.log x.2.2.2.val) (Real.log x.2.2.1.val)
  have hρ (x) : 0 ≤ ρ x := mixedExternalPrior_nonneg ν hν N u v r w center x
  have hW' (x) : 0 ≤ vW x := hW _ _ _ _
  have hF' : (∑ x, ρ x * (‖f x‖ ^ 2 * vW x)) ≤ E := by
    simpa only [mixedExternalAverage_finite, Complex.re_sum, Complex.mul_re,
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul, sub_zero] using hF
  have hH' : (∑ x, ρ x * (‖h x‖ ^ 2 * vW x)) ≤ E := by
    simpa only [mixedExternalAverage_finite, Complex.re_sum, Complex.mul_re,
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul, sub_zero] using hH
  rw [mixedExternalAverage_finite]
  calc
    _ ≤ ∑ x, ρ x * (‖f x‖ * ‖h x‖ * vW x) := by
      apply (norm_sum_le _ _).trans_eq
      apply Finset.sum_congr rfl
      intro x _
      change ‖(ρ x : ℂ) * ((f x * star (h x)) * (vW x : ℂ))‖ = _
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hρ x),
        Real.norm_of_nonneg (hW' x)]
    _ ≤ (∑ x, (ρ x * (‖f x‖ ^ 2 * vW x) +
        ρ x * (‖h x‖ ^ 2 * vW x))) / 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro x _
      have ha : ‖f x‖ * ‖h x‖ ≤ (‖f x‖ ^ 2 + ‖h x‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖f x‖ - ‖h x‖)]
      have hb := mul_le_mul_of_nonneg_left ha (mul_nonneg (hρ x) (hW' x))
      nlinarith
    _ ≤ E := by rw [Finset.sum_add_distrib]; linarith

theorem mixedExternalAverage_family_bound {B A J : Type*}
    [Fintype B] [Fintype A] [Group J] [Fintype J]
    (ν : B → A → ℝ) (N : ℕ) (u v r w center : ℝ)
    (F : J → ℤ → (B → A) → ℝ → ℝ → ℂ)
    (W : ℤ → (B → A) → ℝ → ℝ → ℝ)
    (bad : J → Prop) (D E : ℝ) (hE : 0 ≤ E)
    (hpair : ∀ i j, ‖mixedExternalAverage ν N u v r w center
      (fun s y x z => (F i s y x z * star (F j s y x z)) * W s y x z)‖ ≤
        if bad (i⁻¹ * j) then D else E) :
    (mixedExternalAverage ν N u v r w center
      (fun s y x z => (‖finiteFamilyAverage (fun j _ => F j s y x z) ()‖ ^ 2 : ℂ) *
        W s y x z)).re ≤
      (Fintype.card {j : J // bad j} : ℝ) / Fintype.card J * D + E := by
  let ρ := fun x : MixedExternalPoint B A N u v r w =>
    mixedExternalPrior ν N u v r w center x *
      W x.1.val x.2.1 (Real.log x.2.2.2.val) (Real.log x.2.2.1.val)
  let f := fun j (x : MixedExternalPoint B A N u v r w) =>
    F j x.1.val x.2.1 (Real.log x.2.2.2.val) (Real.log x.2.2.1.val)
  have hp (i j : J) : ‖∑ x, (ρ x : ℂ) * (f i x * star (f j x))‖ ≤
      if bad (i⁻¹ * j) then D else E := by
    convert hpair i j using 1
    rw [mixedExternalAverage_finite]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    dsimp [ρ, f]
    push_cast
    ring
  have h := finiteFamilyAverage_good_bad_bound ρ f bad D E hE hp
  convert h using 1
  simp only [mixedExternalAverage_finite, Complex.re_sum, Complex.mul_re,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_mul, sub_zero]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [ρ, f, finiteFamilyAverage]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/MixedBulkSymmetrization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def mixedBulkSymmetrize {B A : Type*} (n m : ℕ)
    (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (F : ℤ → (B → A) → ℝ → ℝ → ℂ) (s : ℤ) (y : B → A) (x z : ℝ) : ℂ :=
  finiteFamilyAverage (fun e : Equiv.Perm (TreeLeafIndex n × Fin m) =>
    fun _ : Unit => F s (selectedBulkSample slot e⁻¹ y) x z) ()

theorem mixedExternalAverage_weighted_square_permute {B J A : Type*}
    [Fintype B] [Fintype A]
    (slot : J ↪ B) (e : Equiv.Perm J) (ν : B → A → ℝ)
    (hν : ∀ j k, ν (slot j) = ν (slot k))
    (N : ℕ) (u v r w center : ℝ)
    (F : ℤ → (B → A) → ℝ → ℝ → ℂ) (W : ℤ → (B → A) → ℝ → ℝ → ℝ)
    (hW : ∀ e s y x z, W s (selectedBulkSample slot e y) x z = W s y x z) :
    mixedExternalAverage ν N u v r w center
      (fun s y x z => (‖F s (selectedBulkSample slot e y) x z‖ ^ 2 : ℂ) * W s y x z) =
    mixedExternalAverage ν N u v r w center
      (fun s y x z => (‖F s y x z‖ ^ 2 : ℂ) * W s y x z) := by
  have h := mixedExternalAverage_selectedBulkSample slot e ν hν N u v r w center
    (fun s y x z => (‖F s y x z‖ ^ 2 : ℂ) * W s y x z)
  simpa only [hW] using h


theorem mixedBulkSymmetrize_energy_bound {B A : Type*} [Fintype B] [Fintype A]
    (n m : ℕ) (hm : 1 ≤ m) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (ν : B → A → ℝ) (hν : ∀ b a, 0 ≤ ν b a)
    (hidentical : ∀ j k, ν (slot j) = ν (slot k))
    (N : ℕ) (u v r w center : ℝ)
    (F : ℤ → (B → A) → ℝ → ℝ → ℂ) (W : ℤ → (B → A) → ℝ → ℝ → ℝ)
    (hW : ∀ s y x z, 0 ≤ W s y x z)
    (hinv : ∀ e s y x z, W s (selectedBulkSample slot e y) x z = W s y x z)
    (D E : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hdiag : (mixedExternalAverage ν N u v r w center
      (fun s y x z => (‖F s y x z‖ ^ 2 : ℂ) * W s y x z)).re ≤ D)
    (hgood : ∀ e : Equiv.Perm (TreeLeafIndex n × Fin m),
      4 * Fintype.card (arrangementGraph m e).ConnectedComponent ≤
        3 * Fintype.card (TreeLeafIndex n) →
      ‖mixedExternalAverage ν N u v r w center
        (fun s y x z => (F s y x z * star (F s (selectedBulkSample slot e y) x z)) *
          W s y x z)‖ ≤ E) :
    (mixedExternalAverage ν N u v r w center
      (fun s y x z => (‖mixedBulkSymmetrize n m slot F s y x z‖ ^ 2 : ℂ) * W s y x z)).re ≤
      (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) *
        Real.exp ((2 ^ n : ℝ) * m * (-(3 / 4 : ℝ) * Real.log (2 ^ n : ℕ) + 5 / 4)) * D + E := by
  have hall (e : Equiv.Perm (TreeLeafIndex n × Fin m)) :
      ‖mixedExternalAverage ν N u v r w center
        (fun s y x z => (F s y x z * star (F s (selectedBulkSample slot e y) x z)) *
          W s y x z)‖ ≤ D := by
    apply mixedExternalAverage_weighted_correlation_bound ν hν N u v r w center
      F (fun s y x z => F s (selectedBulkSample slot e y) x z) W hW D hdiag
    rw [mixedExternalAverage_weighted_square_permute slot e ν hidentical N u v r w center F W hinv]
    exact hdiag
  have hpair (e f : Equiv.Perm (TreeLeafIndex n × Fin m)) :
      ‖mixedExternalAverage ν N u v r w center
        (fun s y x z =>
          (F s (selectedBulkSample slot e⁻¹ y) x z *
            star (F s (selectedBulkSample slot f⁻¹ y) x z)) * W s y x z)‖ ≤
        if BadTreeArrangement (e⁻¹ * f) then D else E := by
    rw [mixedExternalAverage_pair_swap]
    rw [mixedExternalAverage_relative_pair slot f⁻¹ e⁻¹ ν hidentical N u v r w center F
      (fun s y x z => (W s y x z : ℂ)) (fun e s y x z => congrArg Complex.ofReal (hinv e s y x z))]
    simp only [inv_inv]
    split_ifs with hbad
    · exact hall _
    · exact hgood _ (by simpa only [BadTreeArrangement, not_lt] using hbad)
  have hb := mixedExternalAverage_family_bound ν N u v r w center
    (fun e s y x z => F s (selectedBulkSample slot e⁻¹ y) x z) W
    BadTreeArrangement D E hE hpair
  apply hb.trans
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_right (badTreeArrangement_fraction_bound n m hm) hD

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/MixedExternalStatistic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem mixedExternalAverage_sum {B A J : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (N : ℕ) (u v r w center : ℝ)
    (T : Finset J) (F : J → ℤ → (B → A) → ℝ → ℝ → ℂ) :
    mixedExternalAverage ν N u v r w center (fun s y x z => ∑ j ∈ T, F j s y x z) =
      ∑ j ∈ T, mixedExternalAverage ν N u v r w center (F j) := by
  simp only [mixedExternalAverage_finite, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem mixedExternalAverage_const_mul {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (N : ℕ) (u v r w center : ℝ)
    (c : ℂ) (F : ℤ → (B → A) → ℝ → ℝ → ℂ) :
    mixedExternalAverage ν N u v r w center (fun s y x z => c * F s y x z) =
      c * mixedExternalAverage ν N u v r w center F := by
  simp only [mixedExternalAverage_finite, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem mixedBulkSymmetrize_statistic {B A : Type*} [Fintype B] [Fintype A]
    (n m : ℕ) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (ν : B → A → ℝ) (hν : ∀ j k, ν (slot j) = ν (slot k))
    (N : ℕ) (u v r w center : ℝ)
    (F H : ℤ → (B → A) → ℝ → ℝ → ℂ)
    (hH : ∀ e s y x z, H s (selectedBulkSample slot e y) x z = H s y x z) :
    mixedExternalAverage ν N u v r w center
      (fun s y x z => H s y x z * mixedBulkSymmetrize n m slot F s y x z) =
    mixedExternalAverage ν N u v r w center (fun s y x z => H s y x z * F s y x z) := by
  let J := Equiv.Perm (TreeLeafIndex n × Fin m)
  have hc : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := J)
  have he (e : J) : mixedExternalAverage ν N u v r w center
      (fun s y x z => H s y x z * F s (selectedBulkSample slot e⁻¹ y) x z) =
      mixedExternalAverage ν N u v r w center (fun s y x z => H s y x z * F s y x z) := by
    have h := mixedExternalAverage_selectedBulkSample slot e⁻¹ ν hν N u v r w center
      (fun s y x z => H s y x z * F s y x z)
    simpa only [hH] using h
  have hpoint : (fun s y x z => H s y x z * mixedBulkSymmetrize n m slot F s y x z) =
      (fun s y x z => (Fintype.card J : ℂ)⁻¹ * ∑ e : J,
        H s y x z * F s (selectedBulkSample slot e⁻¹ y) x z) := by
    funext s y x z
    simp only [mixedBulkSymmetrize, finiteFamilyAverage, ← Finset.mul_sum]
    ring
  rw [hpoint, mixedExternalAverage_const_mul, mixedExternalAverage_sum]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem mixedExternalAverage_weighted_cauchy {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (hν : ∀ b a, 0 ≤ ν b a)
    (N : ℕ) (u v r w center : ℝ)
    (F : ℤ → (B → A) → ℝ → ℝ → ℂ) (W : ℤ → (B → A) → ℝ → ℝ → ℝ)
    (hW : ∀ s y x z, 0 ≤ W s y x z) :
    ‖mixedExternalAverage ν N u v r w center (fun s y x z => F s y x z * W s y x z)‖ ^ 2 ≤
      (mixedExternalAverage ν N u v r w center (fun s y x z => (W s y x z : ℂ))).re *
      (mixedExternalAverage ν N u v r w center
        (fun s y x z => (‖F s y x z‖ ^ 2 : ℂ) * W s y x z)).re := by
  let ρ := fun x : MixedExternalPoint B A N u v r w =>
    mixedExternalPrior ν N u v r w center x *
      W x.1.val x.2.1 (Real.log x.2.2.2.val) (Real.log x.2.2.1.val)
  let f := fun x : MixedExternalPoint B A N u v r w =>
    F x.1.val x.2.1 (Real.log x.2.2.2.val) (Real.log x.2.2.1.val)
  have hρ (x) : 0 ≤ ρ x := mul_nonneg
    (mixedExternalPrior_nonneg ν hν N u v r w center x) (hW _ _ _ _)
  have he (x) : Real.sqrt (ρ x) ^ 2 = ρ x := Real.sq_sqrt (hρ x)
  have hprod (x) : (Real.sqrt (ρ x) : ℂ) * ((Real.sqrt (ρ x) : ℂ) * f x) =
      (ρ x : ℂ) * f x := by
    rw [← mul_assoc, ← pow_two, ← Complex.ofReal_pow, he]
  have hc := complex_pairing_sq_le (fun x => (Real.sqrt (ρ x) : ℂ))
    (fun x => (Real.sqrt (ρ x) : ℂ) * f x)
  simp only [hprod, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, he] at hc
  simp only [mixedExternalAverage_finite, Complex.re_sum, Complex.mul_re,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
    sub_zero]
  convert hc using 1
  · congr 2
    apply Finset.sum_congr rfl
    intro x _
    dsimp [ρ, f]
    push_cast
    ring
  · apply congrArg₂ (· * ·)
    · rfl
    · apply Finset.sum_congr rfl
      intro x _
      dsimp [ρ, f]
      ring

theorem mixedBulkSymmetrize_statistic_cauchy {B A : Type*} [Fintype B] [Fintype A]
    (n m : ℕ) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (ν : B → A → ℝ) (hν : ∀ b a, 0 ≤ ν b a)
    (hidentical : ∀ j k, ν (slot j) = ν (slot k))
    (N : ℕ) (u v r w center : ℝ)
    (F H : ℤ → (B → A) → ℝ → ℝ → ℂ)
    (hH : ∀ e s y x z, H s (selectedBulkSample slot e y) x z = H s y x z)
    (W : ℝ → ℝ → ℝ) (hW : ∀ x z, 0 ≤ W x z) :
    ‖mixedExternalAverage ν N u v r w center
      (fun s y x z => (H s y x z * F s y x z) * W x z)‖ ^ 2 ≤
    (mixedExternalAverage ν N u v r w center (fun _ _ x z => (W x z : ℂ))).re *
    (mixedExternalAverage ν N u v r w center (fun s y x z =>
      (‖mixedBulkSymmetrize n m slot F s y x z‖ ^ 2 : ℂ) *
        ((W x z : ℂ) * (‖H s y x z‖ ^ 2 : ℝ)))).re := by
  have hs := mixedBulkSymmetrize_statistic n m slot ν hidentical N u v r w center
    F (fun s y x z => H s y x z * W x z) (fun e s y x z => by rw [hH])
  have hm : mixedExternalAverage ν N u v r w center
      (fun s y x z => (H s y x z * F s y x z) * W x z) =
    mixedExternalAverage ν N u v r w center (fun s y x z =>
      (H s y x z * mixedBulkSymmetrize n m slot F s y x z) * W x z) := by
    calc
      _ = mixedExternalAverage ν N u v r w center
          (fun s y x z => (H s y x z * W x z) * F s y x z) := by
        congr 1; funext s y x z; ring
      _ = _ := by
        rw [← hs]
        congr 1; funext s y x z; ring
  rw [hm]
  have hc := mixedExternalAverage_weighted_cauchy ν hν N u v r w center
    (fun s y x z => H s y x z * mixedBulkSymmetrize n m slot F s y x z)
    (fun _ _ x z => W x z) (fun _ _ x z => hW x z)
  have heq : (fun s y x z =>
      (‖mixedBulkSymmetrize n m slot F s y x z‖ ^ 2 : ℂ) *
        ((W x z : ℂ) * (‖H s y x z‖ ^ 2 : ℝ))) =
      (fun s y x z => (‖H s y x z * mixedBulkSymmetrize n m slot F s y x z‖ ^ 2 : ℂ) * W x z) := by
    funext s y x z
    simp only [norm_mul, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [heq]
  exact hc

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/MixedExternalMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem complexIntegerInterval_const (u v center : ℝ) (c : ℂ) :
    complexIntegerInterval 1 0 u v center (fun _ => c) =
      (integerLogCellMass 1 0 u v center : ℂ) * c := by
  simp only [complexIntegerInterval, integerLogCellMass, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem complexPrimeInterval_const (r w : ℝ) (c : ℂ) :
    complexPrimeInterval 1 0 r w (fun _ => c) =
      (reciprocalPrimeInterval 1 0 (Real.exp r) (Real.exp w) : ℂ) * c := by
  simp only [complexPrimeInterval, reciprocalPrimeInterval, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp_all [mul_comm]

theorem mixedExternalAverage_const {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (hmass : ∀ b, ∑ a, ν b a = 1)
    (N : ℕ) (u v r w center : ℝ) (c : ℂ) :
    mixedExternalAverage ν N u v r w center (fun _ _ _ _ => c) =
      (((2 * N + 1 : ℕ) : ℝ) * reciprocalPrimeInterval 1 0 (Real.exp r) (Real.exp w) *
        integerLogCellMass 1 0 u v center : ℝ) * c := by
  simp only [mixedExternalAverage, complexIntegerInterval_const, complexPrimeInterval_const]
  have hν : ∑ y : B → A, (∏ b, ν b (y b) : ℝ) = 1 := by
    rw [← Fintype.prod_sum]
    simp only [hmass, Finset.prod_const_one]
  simp only [← Finset.sum_mul, ← Complex.ofReal_sum, hν, Complex.ofReal_one, one_mul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_transferFrequencyRange,
    nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

theorem integerLogCellMass_le_exp (u v center : ℝ) :
    integerLogCellMass 1 0 u v center ≤ Real.exp (v - center) := by
  simp only [integerLogCellMass, integerResidueAtom, Nat.modEq_one, ite_true,
    Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  calc
    _ ≤ Real.exp v * Real.exp (-center) :=
      mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (Real.exp_pos _).le))
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, sub_eq_add_neg]

theorem mixedExternalAverage_mass_bound {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (hν : ∀ b a, 0 ≤ ν b a) (hmass : ∀ b, ∑ a, ν b a = 1)
    (N : ℕ) (u v r w center C : ℝ) (hC : 0 ≤ C)
    (F : ℤ → (B → A) → ℝ → ℝ → ℂ) (hF : ∀ s y x z, (F s y x z).re ≤ C) :
    (mixedExternalAverage ν N u v r w center F).re ≤
      C * (2 * N + 1 : ℕ) * Real.exp ((w - r) + (v - center)) := by
  have hunit : (mixedExternalAverage ν N u v r w center (fun _ _ _ _ => (1 : ℂ))).re =
      ((2 * N + 1 : ℕ) : ℝ) * reciprocalPrimeInterval 1 0 (Real.exp r) (Real.exp w) *
        integerLogCellMass 1 0 u v center := by
    rw [mixedExternalAverage_const ν hmass]
    simp
  have hbound : (mixedExternalAverage ν N u v r w center F).re ≤
      C * (mixedExternalAverage ν N u v r w center (fun _ _ _ _ => (1 : ℂ))).re := by
    simp only [mixedExternalAverage_finite, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_one, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    exact (mul_le_mul_of_nonneg_left (hF _ _ _ _)
      (mixedExternalPrior_nonneg ν hν N u v r w center x)).trans_eq (by ring)
  rw [hunit] at hbound
  apply hbound.trans
  rw [Real.exp_add]
  have hp := reciprocalPrimeInterval_le_exp 1 0 r w
  have hi := integerLogCellMass_le_exp u v center
  have hp0 := reciprocalPrimeInterval_nonneg 1 0 (Real.exp r) (Real.exp w)
  have hi0 := integerLogCellMass_nonneg 1 0 u v center
  nlinarith [mul_le_mul hp hi hi0 (Real.exp_pos _).le,
    mul_nonneg hC (Nat.cast_nonneg (2 * N + 1))]

theorem mixedExternalAverage_re_nonneg {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (hν : ∀ b a, 0 ≤ ν b a)
    (N : ℕ) (u v r w center : ℝ)
    (F : ℤ → (B → A) → ℝ → ℝ → ℂ) (hF : ∀ s y x z, 0 ≤ (F s y x z).re) :
    0 ≤ (mixedExternalAverage ν N u v r w center F).re := by
  simp only [mixedExternalAverage_finite, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg
    (mixedExternalPrior_nonneg ν hν N u v r w center x) (hF _ _ _ _))

theorem mixedExternalAverage_re_mono {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (hν : ∀ b a, 0 ≤ ν b a)
    (N : ℕ) (u v r w center : ℝ)
    (F H : ℤ → (B → A) → ℝ → ℝ → ℂ)
    (hFH : ∀ s y x z, (F s y x z).re ≤ (H s y x z).re) :
    (mixedExternalAverage ν N u v r w center F).re ≤
      (mixedExternalAverage ν N u v r w center H).re := by
  simp only [mixedExternalAverage_finite, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
    (hFH _ _ _ _) (mixedExternalPrior_nonneg ν hν N u v r w center x))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/MixedBoundedPhaseStatistic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem mixedBulkSymmetrize_bounded_statistic_cauchy {B A : Type*} [Fintype B] [Fintype A]
    (n m : ℕ) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (ν : B → A → ℝ) (hν : ∀ b a, 0 ≤ ν b a)
    (hidentical : ∀ j k, ν (slot j) = ν (slot k))
    (N : ℕ) (u v r w center : ℝ)
    (F H P : ℤ → (B → A) → ℝ → ℝ → ℂ)
    (hH : ∀ e s y x z, H s (selectedBulkSample slot e y) x z = H s y x z)
    (hP : ∀ e s y x z, P s (selectedBulkSample slot e y) x z = P s y x z)
    (hPnorm : ∀ s y x z, ‖P s y x z‖ ≤ 1)
    (W : ℝ → ℝ → ℝ) (hW : ∀ x z, 0 ≤ W x z) :
    ‖mixedExternalAverage ν N u v r w center
      (fun s y x z => ((P s y x z * H s y x z) * F s y x z) * W x z)‖ ^ 2 ≤
    (mixedExternalAverage ν N u v r w center (fun _ _ x z => (W x z : ℂ))).re *
    (mixedExternalAverage ν N u v r w center (fun s y x z =>
      (‖mixedBulkSymmetrize n m slot F s y x z‖ ^ 2 : ℂ) *
        ((W x z : ℂ) * (‖H s y x z‖ ^ 2 : ℝ)))).re := by
  have hc := mixedBulkSymmetrize_statistic_cauchy n m slot ν hν hidentical N
    u v r w center F (fun s y x z => P s y x z * H s y x z)
    (fun e s y x z => by rw [hP, hH]) W hW
  apply hc.trans
  apply mul_le_mul_of_nonneg_left
  · apply mixedExternalAverage_re_mono ν hν N u v r w center
    intro s y x z
    simp only [norm_mul, mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    have hp : ‖P s y x z‖ ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hPnorm s y x z) 2
    have hscale : 0 ≤ ‖mixedBulkSymmetrize n m slot F s y x z‖ ^ 2 * W x z := by
      exact mul_nonneg (sq_nonneg _) (hW x z)
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hp (sq_nonneg ‖H s y x z‖)) hscale
    nlinarith
  · exact mixedExternalAverage_re_nonneg ν hν N u v r w center _
      (fun _ _ x z => by simpa only [Complex.ofReal_re] using hW x z)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/RegularTuplePoisson.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators FourierTransform SchwartzMap


theorem tuple_regular_fourier {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, NeZero (p i)] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (F : ∀ i, ZMod (p i) → ℂ) (v : ℤ) :
    additiveFourier (tupleCRTFunction p hc F) (v : ZMod (∏ i, p i)) =
      (Real.sqrt (∏ i, p i : ℕ) : ℂ)⁻¹ *
        movingRegularTransform p (fun i => densityFourier (F i)) 1 v := by
  rw [tupleCRTFunction_fourier]
  simp only [map_intCast, Pi.intCast_apply]
  have hlocal (i : I) : additiveFourier (F i)
      ((tupleCofactor p i : ZMod (p i))⁻¹ * (v : ZMod (p i))) =
      (Real.sqrt (p i : ℝ) : ℂ)⁻¹ * densityFourier (F i)
        ((v : ZMod (p i)) * (tupleCofactor p i : ZMod (p i))⁻¹) := by
    have hs : (Real.sqrt (p i : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr
        (show (0 : ℝ) < p i by exact_mod_cast NeZero.pos (p i))).ne'
    unfold densityFourier
    rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul, mul_comm]
  simp_rw [hlocal]
  rw [Finset.prod_mul_distrib]
  have hs : (Real.sqrt (∏ i, p i : ℕ) : ℂ) = ∏ i, (Real.sqrt (p i : ℝ) : ℂ) := by
    rw [Nat.cast_prod, Real.sqrt_prod _ (fun i _ => Nat.cast_nonneg (p i)), Complex.ofReal_prod]
  rw [hs, Finset.prod_inv_distrib]
  unfold movingRegularTransform
  simp only [Nat.one_mul]


theorem tuple_regular_poisson_normalized {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, NeZero (p i)] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (F : ∀ i, ZMod (p i) → ℂ) (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X) :
    (∑' a : ℤ, (∏ i, F i (a : ZMod (p i))) * ψ ((a : ℝ) / X)) /
        (Real.sqrt X : ℂ) =
      ∑' v : ℤ, (Real.sqrt (X / (∏ i, p i : ℕ)) : ℂ) *
        𝓕 ψ ((v : ℝ) * X / (∏ i, p i : ℕ)) *
          movingRegularTransform p (fun i => densityFourier (F i)) 1 (-v) := by
  have hp := scaled_periodic_poisson (tupleCRTFunction p hc F) ψ X hX
  simp_rw [tupleCRTFunction_intCast, show ∀ v : ℤ,
    -(v : ZMod (∏ i, p i)) = ((-v : ℤ) : ZMod (∏ i, p i)) from fun v => (Int.cast_neg v).symm,
    tuple_regular_fourier p hc F] at hp
  rw [hp, div_eq_mul_inv, ← tsum_mul_left, ← tsum_mul_right]
  have hM : (0 : ℝ) < (∏ i, p i : ℕ) := by exact_mod_cast NeZero.pos (∏ i, p i)
  have hx : (Real.sqrt X : ℂ) ^ 2 = X := by exact_mod_cast Real.sq_sqrt hX.le
  have hx0 : (Real.sqrt X : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hX).ne'
  have hm0 : (Real.sqrt (∏ i, p i : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hM).ne'
  rw [Real.sqrt_div hX.le]
  push_cast
  apply tsum_congr
  intro v
  field_simp [hx0, hm0]
  rw [hx]
  ring


theorem tuple_regular_poisson_finite {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, NeZero (p i)] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (F : ∀ i, ZMod (p i) → ℂ) (ψ : 𝓢(ℝ, ℂ)) (X H : ℝ) (hX : 0 < X) (N : ℕ)
    (hcut : H * (∏ i, p i : ℕ) ≤ N * X)
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0) :
    (∑' a : ℤ, (∏ i, F i (a : ZMod (p i))) * ψ ((a : ℝ) / X)) /
        (Real.sqrt X : ℂ) =
      ∑ v ∈ Finset.Icc (-(N : ℤ)) N, (Real.sqrt (X / (∏ i, p i : ℕ)) : ℂ) *
        𝓕 ψ ((v : ℝ) * X / (∏ i, p i : ℕ)) *
          movingRegularTransform p (fun i => densityFourier (F i)) 1 (-v) := by
  rw [tuple_regular_poisson_normalized p hc F ψ X hX]
  apply tsum_eq_sum
  intro v hv
  have hn : (N : ℝ) < |(v : ℝ)| := by
    have hi : (N : ℤ) < |v| := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hv
      rcases hv with hv | hv
      · exact (show (N : ℤ) < -v by omega).trans_le (neg_le_abs v)
      · exact hv.trans_le (le_abs_self v)
    exact_mod_cast hi
  have hM : (0 : ℝ) < (∏ i, p i : ℕ) := by exact_mod_cast NeZero.pos (∏ i, p i)
  have hf : 𝓕 ψ ((v : ℝ) * X / (∏ i, p i : ℕ)) = 0 := by
    apply hsupp
    rw [abs_div, abs_mul, abs_of_pos hX, abs_of_pos hM, lt_div_iff₀ hM]
    exact hcut.trans_lt (mul_lt_mul_of_pos_right hn hX)
  rw [hf, mul_zero, zero_mul]


theorem tuple_regular_poisson_profile {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, NeZero (p i)] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (F : ∀ i, ZMod (p i) → ℂ) (ψ : 𝓢(ℝ, ℂ)) (X H : ℝ) (hX : 0 < X) (N : ℕ)
    (hcut : H * (∏ i, p i : ℕ) ≤ N * X)
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0) :
    (∑' a : ℤ, (∏ i, F i (a : ZMod (p i))) * ψ ((a : ℝ) / X)) /
        (Real.sqrt X : ℂ) =
      ∑ v ∈ Finset.Icc (-(N : ℤ)) N,
        normalizedFourierProfile (fun t => 𝓕 ψ t) v ((∏ i, p i : ℕ) / X) *
          movingRegularTransform p (fun i => densityFourier (F i)) 1 v := by
  rw [tuple_regular_poisson_finite p hc F ψ X H hX N hcut hsupp]
  symm
  have hM : ((∏ i, p i : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne (∏ i, p i))
  simp_rw [normalizedFourierProfile_original _ X ((∏ i, p i : ℕ) : ℝ) _ hX.ne' hM]
  unfold archimedeanLeafFactor
  simp only [mul_one]
  refine Finset.sum_bij (fun v _ => -v) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_Icc] at hv ⊢
    omega
  · intro v hv w hw he
    exact neg_injective he
  · intro v hv
    refine ⟨-v, ?_, neg_neg v⟩
    simp only [Finset.mem_Icc] at hv ⊢
    omega
  · intro v hv
    simp only [Int.cast_neg, neg_neg]


theorem movingRegularTransform_eq_zero_of_nonunit {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime]
    (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0) (D : ℕ) (v : ℤ)
    (hv : ¬ ∀ i, IsUnit (v : ZMod (p i))) :
    movingRegularTransform p g D v = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp hv
  have hz : (v : ZMod (p i)) = 0 := by
    simpa only [isUnit_iff_ne_zero, not_not] using hi
  unfold movingRegularTransform
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_mul, hg])

theorem movingRegularTransform_unit_guard {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime]
    (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0) (D : ℕ) (v : ℤ) :
    (if ∀ i, IsUnit (v : ZMod (p i)) then movingRegularTransform p g D v else 0) =
      movingRegularTransform p g D v := by
  split_ifs with hv
  · rfl
  · exact (movingRegularTransform_eq_zero_of_nonunit p g hg D v hv).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/AnchorNonbulkBudget.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem eventual_anchor_nonbulk_cost (n B : ℕ) (c ε z : ℝ)
    (_hc : 0 ≤ c) (hε : 0 < ε) (hz : 0 < z)
    (hbudget : 4 * c * B ≤ ε * z) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : ℕ), z * L / 2 ≤ (m : ℝ) →
      nonbulkCombinatorialCost n B * Real.exp (c * L * (2 ^ n * B : ℕ)) ≤
        Real.exp (ε * (2 ^ n : ℕ) * (m : ℝ)) := by
  let F := nonbulkCombinatorialCost n B
  let r : ℝ := (2 ^ n : ℕ)
  have hF : 0 < F := nonbulkCombinatorialCost_pos n B
  have hr : 0 < r := by dsimp [r]; positivity
  have hden : 0 < ε * r * z := mul_pos (mul_pos hε hr) hz
  filter_upwards [eventually_ge_atTop (4 * Real.log F / (ε * r * z)),
    eventually_ge_atTop (0 : ℝ)] with L hL hL0
  intro m hm
  have hLL : 4 * Real.log F ≤ ε * r * z * L := by nlinarith [(div_le_iff₀ hden).mp hL]
  have hM := mul_le_mul_of_nonneg_left hm (mul_pos hε hr).le
  have hlog : Real.log F ≤ ε / 2 * r * m := by nlinarith
  have hb := mul_le_mul_of_nonneg_right hbudget hL0
  have hb' := mul_le_mul_of_nonneg_left hb hr.le
  have hcost : c * L * (2 ^ n * B : ℕ) ≤ ε / 2 * r * m := by
    rw [Nat.cast_mul]
    change c * L * (r * B) ≤ _
    nlinarith
  change F * _ ≤ _
  rw [← Real.exp_log hF, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem eventual_scheduled_anchor_nonbulk_cost (n B : ℕ) (c ε z : ℝ)
    (hc : 0 ≤ c) (hε : 0 < ε) (hz : 0 < z)
    (hbudget : 4 * c * B ≤ ε * z) :
    ∀ᶠ L : ℝ in atTop, ∀ {I : Type*} [Fintype I]
      (role : I → CopyScheduleRole) (m : ℕ)
      (_word : Fin m ≃ {i : I // role i = .word}),
      z * L / 2 ≤ (m : ℝ) → Fintype.card {i : I // role i ≠ .word} ≤ B →
      ∀ mass : CopyScheduleH role n → ℝ,
      (∀ h : ScheduledNonbulkH role n, Real.exp (-c * L) ≤ mass h.val) →
      (Fintype.card (ScheduledNonbulkH role n)).factorial *
        (∏ h : ScheduledNonbulkH role n, (mass h.val)⁻¹) ≤
          Real.exp (ε * (2 ^ n : ℕ) * (m : ℝ)) := by
  let A : ℝ := (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ)
  have hA : 1 ≤ A := by
    have hp : 0 < (2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) := by positivity
    dsimp only [A]
    exact_mod_cast (Nat.succ_le_iff.mpr hp)
  filter_upwards [eventual_anchor_nonbulk_cost n B c ε z hc hε hz hbudget,
    eventually_ge_atTop (0 : ℝ)] with L hL hL0
  intro I instI role m word hm hB mass hmass
  have hnonneg : 0 ≤ (Fintype.card (ScheduledNonbulkH role n)).factorial *
      (∏ h : ScheduledNonbulkH role n, (mass h.val)⁻¹) := by
    apply mul_nonneg (by positivity)
    apply Finset.prod_nonneg
    intro h _
    exact inv_nonneg.mpr ((Real.exp_pos _).le.trans (hmass h))
  calc
    _ ≤ A * ((Fintype.card (ScheduledNonbulkH role n)).factorial *
        (∏ h : ScheduledNonbulkH role n, (mass h.val)⁻¹)) := by nlinarith
    _ ≤ nonbulkCombinatorialCost n B * Real.exp (c * L * (2 ^ n * B : ℕ)) := by
      have h := scheduled_nonbulk_harmonic_bound role n m B word hB mass c L
        (mul_nonneg hc hL0) hmass
      simpa only [A, mul_assoc] using h
    _ ≤ _ := hL m hm


theorem eventual_active_anchor_nonbulk_cost (n B : ℕ) (c ε z : ℝ)
    (hc : 0 ≤ c) (hε : 0 < ε) (hz : 0 < z)
    (hbudget : 4 * c * B ≤ ε * z) :
    ∀ᶠ L : ℝ in atTop, ∀ {I : Type*} [Fintype I]
      (role : I → CopyScheduleRole) (m : ℕ),
      z * L / 2 ≤ (m : ℝ) →
      Fintype.card {i : I // role i ≠ .word ∧ role i ≠ .outside} ≤ B →
      ∀ mass : CopyScheduleH role n → ℝ,
      (∀ h : ScheduledNonbulkH role n, Real.exp (-c * L) ≤ mass h.val) →
      (Fintype.card (ScheduledNonbulkH role n)).factorial *
        (∏ h : ScheduledNonbulkH role n, (mass h.val)⁻¹) ≤
          Real.exp (ε * (2 ^ n : ℕ) * (m : ℝ)) := by
  filter_upwards [eventual_anchor_nonbulk_cost n B c ε z hc hε hz hbudget,
    eventually_ge_atTop (0 : ℝ)] with L hL hL0
  intro I instI role m hm hB mass hmass
  have hN : Fintype.card (ScheduledNonbulkH role n) ≤ 2 ^ n * B :=
    (scheduledNonbulkH_card_active role n).trans (Nat.mul_le_mul_left _ hB)
  have hf : ((Fintype.card (ScheduledNonbulkH role n)).factorial : ℝ) ≤
      nonbulkCombinatorialCost n B := by
    have hfac : ((Fintype.card (ScheduledNonbulkH role n)).factorial : ℝ) ≤
        (2 ^ n * B).factorial := by exact_mod_cast Nat.factorial_le hN
    have hA : (1 : ℝ) ≤ (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ (2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) from
        Nat.one_le_iff_ne_zero.mpr (by positivity))
    unfold nonbulkCombinatorialCost
    exact hfac.trans (le_mul_of_one_le_left (by positivity) hA)
  have hp : (∏ h : ScheduledNonbulkH role n, (mass h.val)⁻¹) ≤
      Real.exp (c * L * (2 ^ n * B : ℕ)) := by
    calc
      _ ≤ ∏ _h : ScheduledNonbulkH role n, Real.exp (c * L) := by
        apply Finset.prod_le_prod₀
        · intro h _
          exact inv_nonneg.mpr ((Real.exp_pos _).le.trans (hmass h))
        · intro h _
          have he := one_div_le_one_div_of_le (Real.exp_pos (-c * L)) (hmass h)
          simpa only [one_div, show -c * L = -(c * L) by ring, Real.exp_neg,
            inv_inv] using he
      _ = Real.exp (c * L * Fintype.card (ScheduledNonbulkH role n)) := by
        simp only [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hN)
        (mul_nonneg hc hL0))
  exact (mul_le_mul hf hp
    (Finset.prod_nonneg (fun h _ => inv_nonneg.mpr ((Real.exp_pos _).le.trans (hmass h))))
    (nonbulkCombinatorialCost_pos n B).le).trans (hL m hm)


theorem eventual_anchor_role_budget (R c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ B : ℕ, (B : ℝ) ≤ cellRoleCountBound R k →
      4 * c * B ≤ ε * cellRoleScale k := by
  filter_upwards [eventually_cellRoleCountBound_le R (ε / (4 * c)) (by positivity)] with k hk B hB
  have hh := mul_le_mul_of_nonneg_left (hB.trans hk) (by positivity : 0 ≤ 4 * c)
  calc
    _ ≤ 4 * c * ((ε / (4 * c)) * cellRoleScale k) := hh
    _ = _ := by field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterDiagonalBudget.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann


theorem character_anchor_diagonal_small
    (B B₁ C z m gap energy prefactor : ℝ) (n : ℕ)
    (hz : 1 ≤ z) (hm : 0 ≤ m)
    (hB : 2 * B₁ + C + Real.log 2 + 6 ≤ B)
    (hgap : (B + 20 * Real.log z - 1) * (2 ^ n : ℕ) * m ≤ gap)
    (henergy : energy ≤ C * (2 ^ n : ℕ) * m)
    (hprefactor : prefactor ≤ Real.exp ((2 ^ n : ℕ) * m)) :
    Real.exp (-gap) * prefactor *
      Real.exp ((Real.log 2 + Real.log z) * (2 ^ n : ℕ) * m + energy) ≤
        Real.exp (-(2 * B₁ + 4) * (2 ^ n : ℕ) * m) := by
  have hrm : 0 ≤ (2 ^ n : ℕ) * m := mul_nonneg (Nat.cast_nonneg _) hm
  have hlog : 0 ≤ Real.log z := Real.log_nonneg hz
  have hb := mul_le_mul_of_nonneg_right hB hrm
  have hz' := mul_nonneg hlog hrm
  calc
    _ ≤ Real.exp (-gap) * Real.exp ((2 ^ n : ℕ) * m) *
        Real.exp ((Real.log 2 + Real.log z) * (2 ^ n : ℕ) * m + energy) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprefactor (Real.exp_nonneg _))
        (Real.exp_nonneg _)
    _ = Real.exp (-gap + (2 ^ n : ℕ) * m +
        ((Real.log 2 + Real.log z) * (2 ^ n : ℕ) * m + energy)) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)


theorem character_diagonal_sum_small (a b B m : ℝ) (n : ℕ) (hm : 1 ≤ m)
    (ha : a ≤ Real.exp (-(2 * B + 4) * (2 ^ n : ℕ) * m))
    (hb : b ≤ Real.exp (-(2 * B + 4) * (2 ^ n : ℕ) * m)) :
    a + b ≤ Real.exp (-(2 * B + 3) * (2 ^ n : ℕ) * m) := by
  have hr : (1 : ℝ) ≤ (2 ^ n : ℕ) := by exact_mod_cast Nat.one_le_two_pow
  have hrm : 1 ≤ (2 ^ n : ℕ) * m := by nlinarith
  have htwo : 2 ≤ Real.exp ((2 ^ n : ℕ) * m) :=
    (by linarith : (2 : ℝ) ≤ (2 ^ n : ℕ) * m + 1).trans (Real.add_one_le_exp _)
  calc
    _ ≤ 2 * Real.exp (-(2 * B + 4) * (2 ^ n : ℕ) * m) := by linarith
    _ ≤ Real.exp ((2 ^ n : ℕ) * m) * Real.exp (-(2 * B + 4) * (2 ^ n : ℕ) * m) :=
      mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/MixedExternalSupportedEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem mixedExternalAverage_square_mono_support {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (hν : ∀ j a, 0 ≤ ν j a) (N : ℕ) (u v a b center : ℝ)
    (F H : ℤ → (B → A) → ℝ → ℝ → ℂ) (W : ℤ → (B → A) → ℝ → ℝ → ℝ)
    (hW : ∀ s y x z, 0 ≤ W s y x z)
    (hFH : ∀ y, (∏ j, ν j (y j)) ≠ 0 → ∀ s x z, ‖F s y x z‖ ≤ ‖H s y x z‖) :
    (mixedExternalAverage ν N u v a b center
      (fun s y x z => (‖F s y x z‖ ^ 2 : ℂ) * W s y x z)).re ≤
    (mixedExternalAverage ν N u v a b center
      (fun s y x z => (‖H s y x z‖ ^ 2 : ℂ) * W s y x z)).re := by
  simp only [mixedExternalAverage_finite, ← Complex.ofReal_pow, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : (∏ j, ν j (x.2.1 j)) = 0
  · simp only [mixedExternalPrior, hx, zero_mul, le_refl]
  · apply mul_le_mul_of_nonneg_left _ (mixedExternalPrior_nonneg ν hν N u v a b center x)
    apply mul_le_mul_of_nonneg_right _ (hW _ _ _ _)
    exact pow_le_pow_left₀ (norm_nonneg _) (hFH x.2.1 hx _ _ _) 2

end Ostmann

end OAI

end
