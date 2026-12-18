import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSymmetrizedMaskedIntegral
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPrimeHaarError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedExternalSupportedEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternPrimeNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTemplate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogPrimeBulk
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternMixedPrimeSelectedNormRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternMixedIntegralCRT
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedPriorCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSelectedPrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternGiantSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedPageDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingLeafAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOccurrenceRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedPairIntegral

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingNormalizedSymmetrizedEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingTemplateMaskedSymmetrizedEnergy
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (ν : MovingRegularSlot n r m → P → ℝ) (active : MovingRegularSlot n r m → Bool)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (Jleft Jright : ℝ) (diagonal : Bool)
    (u v a b center : ℝ) : ℂ :=
  mixedExternalAverage ν (V n) u v a b center (fun s y x z =>
    (‖movingBulkAveragedTemplateCoefficient Subtype.val outside μ childBound pivotBound V F φ G
      n r m s y ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊‖ ^ 2 : ℂ) *
      movingTemplateExternalMultiplier P hP n r m active outside greg s φ Jleft Jright diagonal y x z)

set_option maxHeartbeats 4000000 in
theorem movingSymmetrizedMaskedTemplateKernel_original_integral
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (n r m : ℕ) (ν : MovingRegularSlot n (4 + r) m → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (greg : ∀ q : ℕ, ZMod q → ℂ)
    (H : ℝ) (u v a b center : ℝ) :
    mixedExternalAverage ν (V n) u v a b center
      (fun s x z y => (φ (z - H) : ℂ) * (φ (y - H) : ℂ) *
        (movingSymmetrizedMaskedTemplateKernel P hP outside μ childBound pivotBound V F φ G
          n r m greg x ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ s : ℝ)) =
    movingTemplateMaskedSymmetrizedEnergy P hP outside μ childBound pivotBound V F φ G
      n (4 + r) m ν (movingRestoredActive n r m) greg H H false u v a b center := by
  unfold movingTemplateMaskedSymmetrizedEnergy mixedExternalAverage
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  unfold complexPrimeInterval
  apply Finset.sum_congr rfl
  intro Xg hXg
  split_ifs
  · congr 1
    unfold complexIntegerInterval
    apply Finset.sum_congr rfl
    intro piv hpiv
    congr 1
    have hp : (0 : ℝ) < piv := by
      exact_mod_cast (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hpiv).1
    have hq : (0 : ℝ) < Xg := by
      exact_mod_cast (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hXg).1
    simp only [Real.exp_log hp, Real.exp_log hq, Nat.floor_natCast,
      movingSymmetrizedMaskedTemplateKernel, movingTemplateExternalMultiplier,
      giantOuterWeight, positiveLogCutoff, ite_eq_left hp, ite_eq_left hq,
      Bool.false_eq_true, ite_false, mul_one, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  · rfl

theorem movingSymmetrizedMaskedTemplateEnergy_original_interval
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (hout : ∀ x, 1 ≤ |x| → φ x = 0) (G : ℕ → ℝ)
    (n r m : ℕ) (Q : MovingRegularSlot n r m → Finset ℕ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (center : ℝ) :
    let H := G (n + 1)
    let Pg := smoothGiantPrimeRange H
    let I := Finset.Ioc ⌊Real.exp (H - 1)⌋₊ ⌊Real.exp (H + 1)⌋₊
    let ν := movingTemplateRestoredPrior n r m (μ n) (fun i => primeSubsetPrior P (Q i))
    (movingSymmetrizedMaskedTemplateEnergy P Pg I hP outside μ childBound pivotBound V F φ G
      n r m Q greg (fun _ => 1) : ℂ) =
    (Real.exp (smoothGiantLogNormalizer Pg φ H + center) : ℂ) *
      movingTemplateMaskedSymmetrizedEnergy P hP outside μ childBound pivotBound V F φ G
        n (4 + r) m ν (movingRestoredActive n r m) greg H H false
        (H - 1) (H + 1) (H - 1) (H + 1) center := by
  dsimp only
  rw [movingSymmetrizedMaskedTemplateEnergy_interval P hP outside μ childBound pivotBound V
    F φ hout G n r m Q greg center]
  rw [movingSymmetrizedMaskedTemplateKernel_original_integral]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateMaskedSymmetrization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingTemplateExternalMultiplier_nonneg
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n r m : ℕ)
    (active : MovingRegularSlot n r m → Bool) (outside : List ℕ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (s : ℤ) (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (Jleft Jright : ℝ) (diagonal : Bool) (y : MovingRegularSlot n r m → P) (x z : ℝ) :
    0 ≤ (movingTemplateExternalMultiplier P hP n r m active outside greg s φ
      Jleft Jright diagonal y x z).re ∧
    ((movingTemplateExternalMultiplier P hP n r m active outside greg s φ
      Jleft Jright diagonal y x z).re : ℂ) =
      movingTemplateExternalMultiplier P hP n r m active outside greg s φ
        Jleft Jright diagonal y x z := by
  have hc (J t : ℝ) : 0 ≤ positiveLogCutoff φ J t := by
    unfold positiveLogCutoff
    split_ifs
    · exact hφ _
    · exact le_rfl
  let q := fun i => (y i : ℕ)
  let _ : ∀ i, Fact (q i).Prime := fun i => ⟨hP _ (y i).property⟩
  let M := naturalRegularMultiplier q active s
    (fun i => ((outside.prod * tupleCofactor q i : ℕ) : ZMod (q i)))
    (fun i => greg (q i)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
  have hM : 0 ≤ M := by
    dsimp only [M, naturalRegularMultiplier]
    apply Finset.prod_nonneg
    intro i _
    split_ifs <;> positivity
  let a := positiveLogCutoff φ Jleft (⌊Real.exp x⌋₊ : ℝ)
  let b := positiveLogCutoff φ Jright (⌊Real.exp z⌋₊ : ℝ)
  let d : ℝ := if diagonal then Real.exp Jright / (⌊Real.exp z⌋₊ : ℝ) else 1
  have hd : 0 ≤ d := by dsimp [d]; split_ifs <;> positivity
  have heq : movingTemplateExternalMultiplier P hP n r m active outside greg s φ
      Jleft Jright diagonal y x z = ((a * b * d * M : ℝ) : ℂ) := by
    unfold movingTemplateExternalMultiplier giantOuterWeight
    dsimp only [a, b, d, M, q]
    cases diagonal <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> push_cast <;> rfl
  rw [heq]
  simpa only [Complex.ofReal_re] using
    And.intro (mul_nonneg (mul_nonneg (mul_nonneg (hc _ _) (hc _ _)) hd) hM)
      (Eq.refl ((a * b * d * M : ℝ) : ℂ))

theorem movingTemplateMaskedSymmetrizedEnergy_bound
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x) (G : ℕ → ℝ) (n r m : ℕ) (hm : 1 ≤ m)
    (ν : MovingRegularSlot n r m → P → ℝ) (hν : ∀ j a, 0 ≤ ν j a)
    (hidentical : ∀ j k, ν (movingTemplateBulk n r m j) = ν (movingTemplateBulk n r m k))
    (active : MovingRegularSlot n r m → Bool)
    (hactive : ∀ j, active (movingTemplateBulk n r m j) = true)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (Jleft Jright : ℝ) (diagonal : Bool)
    (u v a b center D E : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hdiag : (mixedExternalAverage ν (V n) u v a b center (fun s y x z =>
      (‖movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V F φ G n r m s y
        ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊‖ ^ 2 : ℂ) *
      movingTemplateExternalMultiplier P hP n r m active outside greg s φ Jleft Jright diagonal y x z)).re ≤ D)
    (hgood : ∀ e : Equiv.Perm (TreeLeafIndex n × Fin m),
      4 * Fintype.card (arrangementGraph m e).ConnectedComponent ≤ 3 * Fintype.card (TreeLeafIndex n) →
      ‖mixedExternalAverage ν (V n) u v a b center (fun s y x z =>
        (movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V F φ G n r m s y
          ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ *
        star (movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V F φ G n r m s
          (selectedBulkSample (movingTemplateBulk n r m) e y) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)) *
        movingTemplateExternalMultiplier P hP n r m active outside greg s φ Jleft Jright diagonal y x z)‖ ≤ E) :
    (movingTemplateMaskedSymmetrizedEnergy P hP outside μ childBound pivotBound V F φ G n r m
      ν active greg Jleft Jright diagonal u v a b center).re ≤
      (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) *
        Real.exp ((2 ^ n : ℝ) * m * (-(3 / 4 : ℝ) * Real.log (2 ^ n : ℕ) + 5 / 4)) * D + E := by
  let C := fun s y x z => movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V F φ G
    n r m s y ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
  let W := fun s y x z => movingTemplateExternalMultiplier P hP n r m active outside greg s φ
    Jleft Jright diagonal y x z
  have hwcast (s : ℤ) (y : MovingRegularSlot n r m → P) (x z : ℝ) :
      ((W s y x z).re : ℂ) = W s y x z :=
    (movingTemplateExternalMultiplier_nonneg P hP n r m active outside greg s φ
      hφ Jleft Jright diagonal y x z).2
  have hd : (mixedExternalAverage ν (V n) u v a b center
      (fun s y x z => (‖C s y x z‖ ^ 2 : ℂ) * (W s y x z).re)).re ≤ D := by
    simp_rw [hwcast]
    exact hdiag
  have hg (e : Equiv.Perm (TreeLeafIndex n × Fin m))
      (he : 4 * Fintype.card (arrangementGraph m e).ConnectedComponent ≤ 3 * Fintype.card (TreeLeafIndex n)) :
      ‖mixedExternalAverage ν (V n) u v a b center (fun s y x z =>
        (C s y x z * star (C s (selectedBulkSample (movingTemplateBulk n r m) e y) x z)) *
          (W s y x z).re)‖ ≤ E := by
    simp_rw [hwcast]
    exact hgood e he
  have h := mixedBulkSymmetrize_energy_bound n m hm (movingTemplateBulk n r m) ν hν hidentical
    (V n) u v a b center C (fun s y x z => (W s y x z).re)
    (fun s y x z => (movingTemplateExternalMultiplier_nonneg P hP n r m active outside greg s φ
      hφ Jleft Jright diagonal y x z).1)
    (fun e s y x z => congrArg Complex.re (movingTemplateExternalMultiplier_bulk_action P hP
      n r m active hactive outside greg s φ Jleft Jright diagonal e y x z)) D E hD hE hd hg
  change (mixedExternalAverage ν (V n) u v a b center (fun s y x z =>
    (‖mixedBulkSymmetrize n m (movingTemplateBulk n r m) C s y x z‖ ^ 2 : ℂ) * W s y x z)).re ≤ _
  simpa only [hwcast] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateSymmetrizedNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem mixedExternalAverage_norm_eq_re {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (hν : ∀ j a, 0 ≤ ν j a) (N : ℕ) (u v a b center : ℝ)
    (F : ℤ → (B → A) → ℝ → ℝ → ℂ)
    (hreal : ∀ s y x z, (F s y x z).im = 0)
    (hpos : ∀ s y x z, 0 ≤ (F s y x z).re) :
    ‖mixedExternalAverage ν N u v a b center F‖ =
      (mixedExternalAverage ν N u v a b center F).re := by
  have hi : (mixedExternalAverage ν N u v a b center F).im = 0 := by
    simp only [mixedExternalAverage_finite, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hreal, mul_zero,
      Finset.sum_const_zero]
  have hr : (((mixedExternalAverage ν N u v a b center F).re : ℝ) : ℂ) =
      mixedExternalAverage ν N u v a b center F := by
    apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im, hi]
  rw [← hr, Complex.norm_real, Real.norm_of_nonneg
    (mixedExternalAverage_re_nonneg ν hν N u v a b center F hpos)]
  rfl

theorem movingTemplateMaskedSymmetrizedEnergy_norm_eq_re
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x) (G : ℕ → ℝ) (n r m : ℕ)
    (ν : MovingRegularSlot n r m → P → ℝ) (hν : ∀ j a, 0 ≤ ν j a)
    (active : MovingRegularSlot n r m → Bool) (greg : ∀ q : ℕ, ZMod q → ℂ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v a b center : ℝ) :
    ‖movingTemplateMaskedSymmetrizedEnergy P hP outside μ childBound pivotBound V F φ G n r m
      ν active greg Jleft Jright diagonal u v a b center‖ =
    (movingTemplateMaskedSymmetrizedEnergy P hP outside μ childBound pivotBound V F φ G n r m
      ν active greg Jleft Jright diagonal u v a b center).re := by
  unfold movingTemplateMaskedSymmetrizedEnergy
  apply mixedExternalAverage_norm_eq_re ν hν
  · intro s y x z
    have h := (movingTemplateExternalMultiplier_nonneg P hP n r m active outside greg s φ
      hφ Jleft Jright diagonal y x z).2
    rw [← h]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
  · intro s y x z
    have h := movingTemplateExternalMultiplier_nonneg P hP n r m active outside greg s φ
      hφ Jleft Jright diagonal y x z
    rw [← h.2]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (sq_nonneg _) h.1

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternObservableCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap

section
variable {B C I : Type*} [Fintype I] {N n m : ℕ}
  (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
  (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
  (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
  (pattern : Bool × MovingSampleIndex n → C)
  (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
  (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
  (childBound pivotBound : ℕ → ℕ)
  (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
  (F : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℂ)
  (E : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℤ → ℤ → ℝ)
  (outside : List ℕ) (R : ℤ) (r : ℕ) [NeZero r]
  (p : I → ℕ) [∀ i, Fact (p i).Prime]
  (g : ∀ i, ZMod (p i) → ℂ)
  (twist : ∀ i, Bool → (ZMod (p i))ˣ)
  (P : PublishedProgressionInput) (Q : ℕ) (y : ℝ)
  (j₀ : TreeLeafIndex n × Fin m) (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ)
  (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
  (hV : ∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ V)
  (φ : ℝ → ℝ) (G : ℕ → ℝ) (Bφ Dφ : ℝ) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
  (hφ : ∀ x, |φ x| ≤ Bφ) (hlip : ∀ x y, |φ x - φ y| ≤ Dφ * |x - y|)
  (hφout : ∀ x, 1 ≤ |x| → φ x = 0) (L U : ℝ)

include hB htier hV hBφ hDφ hφ hlip hφout j₀ in
theorem movingPatternPrimeObservable_norm
    (hy : 0 ≤ y) (Kspec : I → ℝ) (hKspec : ∀ i, 0 ≤ Kspec i)
    (hgnorm : ∀ i z, ‖g i z‖ ≤ Kspec i)
    (x : Fin (N + 1) → primes) :
    let data := movingPatternFinBulkData e n m t small slot perm pattern
    let amp := 2 * (‖movingDataWeight (F false) (E false) (data false)‖ *
      ‖movingDataWeight (F true) (E true) (data true)‖)
    let W := (movingFourierVariationBudget ψ V lo hi n *
      (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
    ‖movingPatternPrimeObservable e t small slot perm pattern primes hprimes
      childBound pivotBound hfreq F E outside R r p g twist P Q y
      ψ X lo hi hlo hhi φ G L U x‖ ≤ (amp * ∏ i, Kspec i ^ (2 ^ (n + 1))) * W := by
  dsimp only
  let z := fun j => x (movingPatternBulkEmbedding e slot j)
  have heq : joinBulkNonbulk (movingPatternBulkEmbedding e slot) z (fun i => x i) = x := by
    funext i
    by_cases hi : i ∈ Set.range (movingPatternBulkEmbedding e slot)
    · obtain ⟨j, rfl⟩ := hi
      rw [joinBulkNonbulk_bulk]
    · exact joinBulkNonbulk_nonbulk (movingPatternBulkEmbedding e slot) z
        (fun i => x i) ⟨i, hi⟩
  have ho := movingPatternPrimeObservable_join e t small slot perm pattern primes hprimes
    childBound pivotBound hfreq F E outside R r p g twist P Q y
    ψ X lo hi hlo hhi φ G L U x z
  rw [heq] at ho
  rw [ho]
  exact movingPatternPrimeBulkHaar_norm e tierB tierC t small slot perm pattern hB htier
    (fun i => (x i : ℕ)) primes hprimes (fun i _ => hprimes _ (x i).property)
    childBound pivotBound hfreq F E outside R r p g twist P Q y j₀ ψ X lo hi V hlo hhi hV
    φ G Bφ Dφ hBφ hDφ hφ hlip hφout L U hy Kspec hKspec hgnorm z

end


theorem movingPattern_pointwise_cost (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A lo hi B D F : ℝ) (hA : 0 ≤ A) (hhi : lo ≤ hi) (hF : 0 ≤ F) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → let m := spectatorBulkCount k L
      ∀ (p : Fin m → ℕ) (amp : ℝ),
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      0 ≤ amp → amp ≤ Real.exp (F * m) →
      (amp * ∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) *
        (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
          (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2 ≤
        Real.exp (C * L ^ 2 + C * L * Real.exp ((1 / 1000 : ℝ) * L)) := by
  obtain ⟨Cw, hCw, hkernel⟩ := movingPatternKernelBudget_spectatorScale ψ n r₀ k
    A lo hi B D hA hhi
  let K := (F + 1) * ((k : ℝ) ^ 4 + 1)
  let C := max Cw ((((2 ^ (n + 1) : ℕ) : ℝ) + 1) * K)
  have hCwC : Cw ≤ C := le_max_left _ _
  have hCs : (((2 ^ (n + 1) : ℕ) : ℝ) + 1) * K ≤ C := le_max_right _ _
  refine ⟨C, hCw.trans hCwC, ?_⟩
  intro L hL
  dsimp only
  intro p amp hp hamp0 hamp
  let m := spectatorBulkCount k L
  let W := (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
    (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
  have hL0 : 0 ≤ L := by linarith
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hFk : F * (k : ℝ) ^ 4 ≤ K := by
    dsimp only [K]
    nlinarith [pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 4]
  have hkK : (k : ℝ) ^ 4 ≤ K := by
    dsimp only [K]
    nlinarith [mul_nonneg hF (pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 4)]
  have hm := spectatorBulkCount_upper k L hL0
  have hmK : (m : ℝ) ≤ K * L := hm.trans (mul_le_mul_of_nonneg_right hkK hL0)
  have hampK : amp ≤ Real.exp (K * L) := hamp.trans (Real.exp_le_exp.mpr (by
    exact (mul_le_mul_of_nonneg_left hm hF).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hFk hL0])))
  have hspec := moving_spectator_linear_cost n m p K L amp hK hL0 hamp0 hmK hampK hp
  have hspec' : amp * (∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) ≤
      Real.exp (C * L * Real.exp ((1 / 1000 : ℝ) * L)) := by
    apply hspec.trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCs hL0) (Real.exp_nonneg _)
  have hW : W ≤ Real.exp (C * L ^ 2) := by
    apply (bulkKernelPair_smooth_le_budget ψ (Real.exp (A * m)) lo hi n
      (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 B D).trans
    exact (hkernel L hL).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hCwC (sq_nonneg L)))
  exact (mul_le_mul hspec' hW (sq_nonneg _) (Real.exp_nonneg _)).trans_eq (by
    rw [← Real.exp_add, add_comm])

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternMixedOriginalNormArithmetic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.movingPattern_original_mixed_prime_norm_arithmetic_rate
    (P : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A Wwin Bφ Dφ F Cmass : ℝ)
    (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (hF : 0 ≤ F) (hCmass : 1 ≤ Cmass)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi),
      hi - lo ≤ Real.exp (Wwin * m) →
      ∀ (Bidx Cidx : Type) [Fintype Bidx] [Fintype Cidx] (Cell : Type) [Fintype Cell] (N : ℕ)
        (e : Fin (N + 1) ≃ Bidx ⊕ Cidx) (tierB : Bidx → ℕ) (tierC : Cidx → ℕ)
        (t : Bool → FrequencyTree ℤ n)
        (small : Bool → TreeLeafTuple (List Bidx) n)
        (slot : (TreeLeafIndex n × Fin m) ↪ Bidx)
        (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
        (pattern : Bool × MovingSampleIndex n → Cidx)
        (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
        (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime) [Nonempty primes]
        (childBound pivotBound : ℕ → ℕ)
        (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
        (Fw : Bool → {d : ℕ} → MovingSlotData (Fin (N + 1)) d → ℤ → ℂ)
        (Ew : Bool → {d : ℕ} → MovingSlotData (Fin (N + 1)) d → ℤ → ℤ → ℤ → ℝ)
        (outside : List ℕ) (R : ℤ) (r : ℕ) [NeZero r]
        (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
        (_hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
        [NeZero (∏ i, bulkResidueModuli r p i)]
        (twist : ∀ i, Bool → (ZMod (p i))ˣ) (sets : ∀ i, Finset (ZMod (p i)))
        (Qfreq : ℕ) (y X A₀ : ℝ) (_j₀ : TreeLeafIndex n × Fin m)
        (φ : ℝ → ℝ) (G : ℕ → ℝ) (XL U : ℝ)
        (u v : (TreeLeafIndex n × Fin m) → Cell → ℝ)
        (deleted : (Fin (N + 1) → primes) →
          (TreeLeafIndex n × Fin m) → Finset ℕ)
        (initial : (TreeLeafIndex n × Fin m) → Finset ℕ)
        (μ : ℕ → primes → ℝ) (ν : Bidx → primes → ℝ)
        (W : (Fin (N + 1) → primes) → ℂ) (Eprior αall βint Vint Uall : ℝ),
      let data := movingPatternFinBulkData e n m t small slot perm pattern
      let M := ∏ i, bulkResidueModuli r p i
      let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
        (fun c => u j c.1) (fun c => v j c.1)
      let amp := 2 * (‖movingDataWeight (Fw false) (Ew false) (data false)‖ *
        ‖movingDataWeight (Fw true) (Ew true) (data true)‖)
      let law := fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)
      let raw := movingPatternPrimeObservable e t small slot perm pattern primes hprimes
        childBound pivotBound hfreq Fw Ew outside R r p
        (fun i => normalizedResidueTransform (sets i)) twist P Qfreq
        y ψ X lo hi hlo hhi φ G XL U
      let obs := fun x => W x * raw x
      let cost := (amp * ∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) *
        (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
          (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
      (∀ b, ∀ i ∈ flattenMovingSlots n (small b), i ∉ Set.range slot) →
      (∀ i, n ≤ tierB i) → (∀ i, tierC (pattern i) = movingSampleTier i.2) →
      (∀ b, MovingLeafLengthLE n (small b) r₀) →
      (∀ b, (data b).frequencyProduct ∣ R) → R ^ (n + 1) ∣ (r : ℤ) →
      (∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ Real.exp (A * m)) →
      (∀ i, (sets i).Nonempty) → (∀ i, (sets i).card < p i) →
      amp ≤ Real.exp (F * m) → 0 ≤ y →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      M ≤ bulkProgressionCutoff L →
      (∀ x, |φ x| ≤ Bφ) → (∀ x y, |φ x - φ y| ≤ Dφ * |x - y|) →
      (∀ x, 1 ≤ |x| → φ x = 0) →
      (Fintype.card Cell : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) →
      (∀ j c, 1 ≤ u j c) → (∀ j c, Real.exp ((39 / 10000 : ℝ) * L) ≤ u j c) →
      (∀ j c, u j c ≤ v j c) → (∀ j c, v j c ≤ u j c + 1) →
      (∀ j c d, c ≠ d → v j c ≤ u j d ∨ v j d ≤ u j c) →
      (∀ j c, (M : ℝ) ≤ Real.exp (u j c)) →
      (∀ j, S j ⊆ primes) →
      (∀ x, productPrior law x ≠ 0 →
        ∀ j, ((deleted x j).card : ℝ) ≤ Real.exp (Cmass * L)) →
      (∀ j, Real.exp (-Cmass * L) ≤ ∑ q ∈ S j, (q : ℝ)⁻¹) →
      (∀ x : Fin (N + 1) → primes, productPrior law x ≠ 0 →
        ∀ j i, i ∉ Set.range (movingPatternBulkEmbedding e slot) → (x i : ℕ) ∈ deleted x j) →
      (∀ q ∈ outside, q.Prime) →
      (∀ x, productPrior law x ≠ 0 → ∀ j q, q ∈ outside → q ∈ deleted x j) →
      0 ≤ A₀ →
      (∀ x : Fin (N + 1) → primes, productPrior law x ≠ 0 →
        let freq := frozenBulkFrequencyFactor (fun i => (x i : ℕ)) (movingPatternBulkEmbedding e slot)
          outside Fw Ew data childBound R r P Qfreq y
        let spec := fun i => frozenBulkSpectatorHaar (fun i => (x i : ℕ)) n m t
          (fun b => movingPatternFiniteSmall e n (small b)) (movingPatternFiniteSamples e n pattern)
          (twist i) perm (normalizedResidueTransform (sets i))
        let a := fun z => freq (bulkResidueEquiv r p _hc z).1 *
          ∏ i, spec i ((bulkResidueEquiv r p _hc z).2 i)
        ∀ z : (TreeLeafIndex n × Fin m) → ℝ, (∀ j, 0 ≤ z j) →
          (Fintype.card ((TreeLeafIndex n × Fin m) → (ZMod M)ˣ) : ℝ)⁻¹ *
            ∑ w, ‖a w * ∏ j, pageGiantWeight P (bulkProgressionCutoff L) M
              (w j).val.val (z j)‖ ≤ A₀) →
      ∀ _c₀ : Cell × (ZMod M)ˣ,
      (∀ j, initial j ⊆ S j) →
      (∀ x, productPrior law x ≠ 0 → ∀ j, S j \ deleted x j ⊆ initial j) →
      (∀ j, ν (slot j) = primeSubsetPrior primes (initial j)) →
      (∀ j q, 0 ≤ μ j q) → (∀ j q, 0 ≤ ν j q) →
      (∀ j, ∑ q, μ j q = 1) → (∀ j, ∑ q, ν j q = 1) →
      0 ≤ Eprior → 0 ≤ αall → 0 ≤ βint → 0 < Vint → 1 ≤ Uall →
      (∀ j (q : primes), (q : ℝ) * μ j q ≤ Eprior) →
      (∀ j q, μ j q ≤ αall) → (∀ j q, ν j q ≤ αall) →
      (∀ c q, μ (movingSampleTier (rep c).val.2) q ≤ βint) →
      (∀ c q, μ (movingSampleTier (rep c).val.2) q ≠ 0 → Real.exp Vint ≤ (q : ℝ)) →
      (∀ q : primes, (q : ℝ) ≤ Uall) →
      (∀ x, ‖W x‖ ≤ 1) →
      (∀ x z, W (joinBulkNonbulk (movingPatternBulkEmbedding e slot) z (fun i => x i)) = W x) →
      (∀ x, productPrior law x ≠ 0 → obs x ≠ 0 → ∀ i j,
        (Sum.elim tierB tierC) (e i) ≠ (Sum.elim tierB tierC) (e j) →
          (x i : ℕ) ≠ (x j : ℕ)) →
      (∀ x, productPrior law x ≠ 0 → obs x ≠ 0 → ∀ b c,
        (x (e.symm (.inl b)) : ℕ) ≠ (x (e.symm (.inr c)) : ℕ)) →
      (∀ x, productPrior law x ≠ 0 → obs x ≠ 0 → ∀ c b, (data b).Frequencies
        (fun s => (s : ZMod (x (e.symm (.inr c)) : ℕ)) ≠ 0)) →
      ‖∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern obs x *
        movingPatternHaarProduct e (fun q : primes => (q : ℕ)) (fun q => hprimes _ q.property)
          n t small (movingPatternBulkLeaves n m slot perm) pattern x‖ ≤
      ((2 : ℝ) ^ Fintype.card Cidx * Eprior ^ (4 * n * 2 ^ n - Fintype.card Cidx)) *
        (cost * movingInternalArithmeticError n (Fintype.card Cidx)
          (2 ^ n * (r₀ + m + 4 * n + 4)) (Real.exp (A * m)) Uall αall βint Vint +
        ((((((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) *
          Bφ ^ (2 ^ n - 1)) ^ 2) * A₀) * 2 ^ Fintype.card (TreeLeafIndex n × Fin m)) + Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
          2 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)))) := by
  filter_upwards [P.movingPattern_selected_mixed_prime_norm_rate ψ n r₀ k
    A Wwin Bφ Dφ F Cmass hA hWwin hF hCmass hBφ hDφ] with L hrate
  dsimp only
  intro lo hi hlo hhi hwindow Bidx Cidx _ _ Cell _ N e tierB tierC t small slot perm pattern rep primes hprimes _
    childBound pivotBound hfreq Fw Ew outside R r _ p _ hc _ twist sets Qfreq y X A₀ j₀ φ G XL U u v deleted initial
    μ ν W Eprior αall βint Vint Uall hsmall hB htier hsmallLen hR hr hV hsets hsetsp hamp hy hpupper
    hMQ hφ hlip hφout hcard hu hulow huv hshort hsep hMcell hS hdel hmass hdelbase hout hdelout
    hA₀ hlocal c₀ hsub hretain hν hμ0 hν0 hμmass hνmass hEprior hαall hβint hVint hUall
    hμbound hμall hνall hμmax hμmin hvalues hW hWbulk hdisjoint hcross hfmod
  let m := spectatorBulkCount k L
  let data := movingPatternFinBulkData e n m t small slot perm pattern
  let raw := movingPatternPrimeObservable e t small slot perm pattern primes hprimes
    childBound pivotBound hfreq Fw Ew outside R r p
    (fun i => normalizedResidueTransform (sets i)) twist P Qfreq
    y ψ X lo hi hlo hhi φ G XL U
  let obs := fun x => W x * raw x
  let cost := (2 * (‖movingDataWeight (Fw false) (Ew false) (data false)‖ *
    ‖movingDataWeight (Fw true) (Ew true) (data true)‖) *
    ∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) *
    (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
      (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
  have hpoint (x) : ‖obs x‖ ≤ cost := by
    have hh := movingPatternPrimeObservable_norm e tierB tierC t small slot perm pattern hB htier
      primes hprimes childBound pivotBound hfreq Fw Ew outside R r p
      (fun i => normalizedResidueTransform (sets i)) twist P Qfreq y j₀
      ψ X lo hi (Real.exp (A * m)) hlo hhi hV φ G Bφ Dφ hBφ hDφ hφ hlip hφout XL U
      hy (fun i => (p i : ℝ)) (fun i => Nat.cast_nonneg _)
      (fun i z => normalizedResidueTransform_norm_le_prime (sets i) (hsets i) (hsetsp i) z) x
    change ‖W x * raw x‖ ≤ cost
    rw [norm_mul]
    exact (mul_le_mul (hW x) hh (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hminor (x : Fin (N + 1) → primes)
      (hx : productPrior (fun i => Sum.elim ν
        (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x ≠ 0) :
      ‖movingPatternBulkMean e ν slot obs x‖ ≤
      (((((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) *
          Bφ ^ (2 ^ n - 1)) ^ 2) * A₀) * 2 ^ Fintype.card (TreeLeafIndex n × Fin m)) + Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
        2 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)) := by
    have hh := hrate lo hi hlo hhi hwindow Bidx Cidx Cell N e tierB tierC t small slot perm pattern primes hprimes x
      childBound pivotBound hfreq Fw Ew outside R r p hc twist sets Qfreq y X A₀ j₀ φ G XL U u v (deleted x)
      hsmall hB htier hsmallLen hR hr hV hsets hsetsp hamp hy hpupper hMQ hφ hlip hφout
      hcard hu hulow huv hshort hsep hMcell hS (hdel x hx) hmass (hdelbase x hx) hout (hdelout x hx)
      hA₀ (hlocal x hx) c₀ initial hsub (hretain x hx) ν hν
    change ‖movingPatternBulkMean e ν slot (fun x => W x * raw x) x‖ ≤ _
    rw [movingPatternBulkMean_weight e ν slot W raw hWbulk x, norm_mul]
    exact (mul_le_mul (hW x) hh (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hfinal := movingPattern_signed_arithmetic_on_support e (fun q : primes => (q : ℕ))
    Subtype.val_injective (fun q => hprimes _ q.property) tierB tierC t small
    (movingPatternBulkLeaves n m slot perm) pattern rep
    (fun b j _ => hB j) (fun b j _ => hB j) htier
    (2 ^ n * (r₀ + m + 4 * n + 4)) (Real.exp (A * m)) Uall
    (Real.one_le_exp_iff.mpr (mul_nonneg hA (Nat.cast_nonneg _))) hUall
    (movingPatternFinBulkData_size e t small slot perm pattern hsmallLen)
    (movingPatternFinBulkData_frequencies e t small slot perm pattern _ hV)
    (fun q => by
      simpa only [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ (q : ℕ) from Nat.cast_nonneg _)]
        using hvalues q)
    μ ν hμ0 hν0 hμmass hνmass Eprior αall βint Vint hEprior hαall hβint hVint
    hμbound hμall hνall hμmax hμmin obs cost (by dsimp only [cost]; positivity)
    hpoint hdisjoint hcross hfmod m slot perm rfl
    ((((((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) *
          Bφ ^ (2 ^ n - 1)) ^ 2) * A₀) * 2 ^ Fintype.card (TreeLeafIndex n × Fin m)) + Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
      2 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))) hminor
    (fun _ => Classical.arbitrary primes)
  simpa only [movingInternalArithmeticError, obs, raw, cost, data, m] using hfinal

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingCompensationProductBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem movingCompensation_product_lower {σ : Type*} (value : σ → ℕ)
    (μ : σ → ℝ) (c : ℝ)
    (hlower : ∀ x, μ x ≠ 0 → Real.exp (c - 1) ≤ (value x : ℝ))
    (n : ℕ) (a : TreeLeafTuple (Fin 4 → σ) n)
    (ha : movingCompensationPrior μ n a ≠ 0) :
    Real.exp (((2 ^ n * 4 : ℕ) : ℝ) * (c - 1)) ≤
      (MovingSlotReversal.naturalProduct value
        (flattenMovingSlots n (movingCompensationSlots n a)) : ℝ) := by
  induction n with
  | zero =>
    change Real.exp (4 * (c - 1)) ≤
      (MovingSlotReversal.naturalProduct value (List.ofFn a) : ℝ)
    have hprod : (∏ i : Fin 4, Real.exp (c - 1)) ≤ ∏ i : Fin 4, (value (a i) : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
        (fun i hi => hlower _ (Finset.prod_ne_zero_iff.mp ha i hi))
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_nat_mul, MovingSlotReversal.naturalProduct,
      List.map_ofFn, List.prod_ofFn, Function.comp_def, Nat.cast_prod, Nat.cast_ofNat] using hprod
  | succ n ih =>
    have hL := ih a.1 (left_ne_zero_of_mul ha)
    have hR := ih a.2 (right_ne_zero_of_mul ha)
    change Real.exp (((2 ^ (n + 1) * 4 : ℕ) : ℝ) * (c - 1)) ≤
      (MovingSlotReversal.naturalProduct value
        (flattenMovingSlots n (movingCompensationSlots n a.1) ++
          flattenMovingSlots n (movingCompensationSlots n a.2)) : ℝ)
    rw [movingNaturalProduct_append]
    simp only [Nat.cast_mul] at hL hR ⊢
    calc
      _ = Real.exp (((2 ^ n * 4 : ℕ) : ℝ) * (c - 1)) *
          Real.exp (((2 ^ n * 4 : ℕ) : ℝ) * (c - 1)) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        rw [pow_succ]
        ring
      _ ≤ _ := by
        simpa only [Nat.cast_mul] using
          mul_le_mul hL hR (Real.exp_nonneg _) (Nat.cast_nonneg _)

theorem movingInsertedPivot_product_lower {σ : Type*} (value : σ → ℕ)
    (μ : σ → ℝ) (c G : ℝ) (φ : ℝ → ℝ)
    (hlower : ∀ x, μ x ≠ 0 → Real.exp (c - 1) ≤ (value x : ℝ))
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (n : ℕ) (a : TreeLeafTuple (Fin 4 → σ) n)
    (ha : movingCompensationPrior μ n a ≠ 0)
    (p : ℕ) (hp : 0 < p) (hφ : φ (Real.log p - G) ≠ 0) :
    Real.exp (G - 1 + ((2 ^ n * 4 : ℕ) : ℝ) * (c - 1)) ≤
      (p * MovingSlotReversal.naturalProduct value
        (flattenMovingSlots n (movingCompensationSlots n a)) : ℕ) := by
  have habs : |Real.log p - G| < 1 := by
    by_contra hn
    exact hφ (hout _ (not_lt.mp hn))
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hpbound : Real.exp (G - 1) ≤ (p : ℝ) := by
    have hlog : G - 1 ≤ Real.log (p : ℝ) := by linarith [(abs_lt.mp habs).1]
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hpR)
  rw [Real.exp_add]
  simpa only [Nat.cast_mul] using
    mul_le_mul hpbound (movingCompensation_product_lower value μ c hlower n a ha)
      (Real.exp_nonneg _) (Nat.cast_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingHarmonicSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem harmonic_product_mem {N : ℕ} (P : Finset ℕ)
    (Q : Fin (N + 1) → Finset ℕ) (x : Fin (N + 1) → P)
    (hx : productPrior (fun i => primeSubsetPrior P (Q i)) x ≠ 0) :
    ∀ i, (x i : ℕ) ∈ Q i := by
  intro i
  exact primeSubsetPrior_support P (Q i) (x i)
    ((Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ i))

theorem harmonic_product_distinct_levels {N : ℕ} (P : Finset ℕ)
    (Q : Fin (N + 1) → Finset ℕ) (tier : Fin (N + 1) → ℕ)
    (hQ : ∀ i j, tier i ≠ tier j → Disjoint (Q i) (Q j))
    (x : Fin (N + 1) → P)
    (hx : productPrior (fun i => primeSubsetPrior P (Q i)) x ≠ 0) :
    ∀ i j, tier i ≠ tier j → (x i : ℕ) ≠ (x j : ℕ) := by
  intro i j hij heq
  have hm := harmonic_product_mem P Q x hx
  exact Finset.disjoint_left.mp (hQ i j hij) (hm i) (heq ▸ hm j)


theorem harmonic_product_external_internal {B C : Type*} {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (hB : ∀ b, n ≤ tierB b)
    (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (P : Finset ℕ) (Q : Fin (N + 1) → Finset ℕ)
    (hQ : ∀ i j, (Sum.elim tierB tierC) (e i) ≠ (Sum.elim tierB tierC) (e j) →
      Disjoint (Q i) (Q j)) (x : Fin (N + 1) → P)
    (hx : productPrior (fun i => primeSubsetPrior P (Q i)) x ≠ 0) :
    ∀ b c, (x (e.symm (.inl b)) : ℕ) ≠ (x (e.symm (.inr c)) : ℕ) := by
  intro b c
  apply harmonic_product_distinct_levels P Q (fun i => (Sum.elim tierB tierC) (e i)) hQ x hx
  simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
  have hc : tierC c < n := by
    have ht := htier (rep c).val
    rw [(rep c).property] at ht
    exact ht.trans_lt (movingSampleTier_lt (rep c).val.2)
  have hb := hB b
  omega


theorem intCast_ne_zero_of_natAbs_lt (q : ℕ) (s : ℤ) (hs : s ≠ 0)
    (hqs : s.natAbs < q) : (s : ZMod q) ≠ 0 := by
  intro hz
  have hd : q ∣ s.natAbs := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd s q).mp hz
    exact_mod_cast Int.natAbs_dvd_natAbs.mpr hh
  exact (not_le_of_gt hqs) (Nat.le_of_dvd (Int.natAbs_pos.mpr hs) hd)

theorem harmonic_product_frequency_units {N : ℕ} (P : Finset ℕ)
    (Q : Fin (N + 1) → Finset ℕ) (x : Fin (N + 1) → P)
    (hx : productPrior (fun i => primeSubsetPrior P (Q i)) x ≠ 0)
    (i : Fin (N + 1)) (s : ℤ) (hs : s ≠ 0)
    (hQ : ∀ q ∈ Q i, s.natAbs < q) : (s : ZMod (x i : ℕ)) ≠ 0 :=
  intCast_ne_zero_of_natAbs_lt _ s hs (hQ _ (harmonic_product_mem P Q x hx i))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternDiagonalHaarComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.moving_pattern_diagonal_haar_rate
    (input : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (Afreq Wwin Bφ Dφ : ℝ) (hAfreq : 0 ≤ Afreq) (hWwin : 0 ≤ Wwin)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (B C J : Type) [Fintype C] [Fintype J] (N : ℕ)
        (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
        (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n)
        (slot : (TreeLeafIndex n × Fin m) ↪ B) (pattern : Bool × MovingSampleIndex n → C)
        (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime) (x : Fin (N + 1) → primes)
        (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
        (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
        (reg : J → ℕ) [∀ j, Fact (reg j).Prime]
        (active : J → Bool) (sreg : ℤ) (other : ∀ j, ZMod (reg j))
        (greg : ∀ j, ZMod (reg j) → ℂ)
        (f : ℤ → ℂ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
        (R : ℤ) (r : ℕ) [NeZero r] (P : Finset ℕ) [∀ q : P, Fact q.val.Prime]
        [∀ b, NeZero (movingArithmeticModuli r p P Finset.univ b)]
        [NeZero (∏ b, movingArithmeticModuli r p P Finset.univ b)]
        (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
        (V : ℕ) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
        (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright : ℝ) (diagonal : Bool),
      let value := fun i => (x i : ℕ)
      let T := movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern
      let M := ∏ b, movingArithmeticModuli r p P Finset.univ b
      let Reg := MovingSlotReversal.naturalProduct value
        (flattenMovingSlots n (movingPatternFiniteSmall e n small) ++
          flattenMovingSlots n (bulkSlotLeaves n m (movingPatternBulkEmbedding e slot)))
      (∀ b, n ≤ tierB b) → (∀ i, tierC (pattern i) = movingSampleTier i.2) →
      (∀ i j, (Sum.elim tierB tierC) (e i) ≠ (Sum.elim tierB tierC) (e j) → value i ≠ value j) →
      (∀ b, ∀ s ∈ allFrequencyList n (t b), s.natAbs ≤ V) → (∀ i, V < value i) →
      (∀ s, ‖f s‖ ≤ 1) → (∀ i, g i 0 = 0) → (∀ i z, ‖g i z‖ ≤ (p i : ℝ)) →
      (∀ q ∈ outside, ∃ i, p i = q) →
      (∀ b, (T b).frequencyProduct ∣ R) → R ^ (n + 1) ∣ (r : ℤ) →
      (∀ i, IsCoprime (value i : ℤ) R) →
      (∀ i j, (value j : ZMod (p i)) ≠ 0) → (∀ i, V < p i) →
      P = Finset.univ.image (fun c : C => value (e.symm (.inr c))) →
      Function.Injective (fun c : C => value (e.symm (.inr c))) →
      Pairwise (fun a b => (movingArithmeticModuli r p P Finset.univ a).Coprime
        (movingArithmeticModuli r p P Finset.univ b)) →
      Reg = ∏ j, reg j → Reg.Coprime M → Reg * M ≤ giantProgressionCutoff L →
      pageAtModulus (Reg * M) (selectedPageZero input (giantProgressionCutoff L)) =
        pageAtModulus M (selectedPageZero input (giantProgressionCutoff L)) →
      pageAtModulus M (selectedPageZero input (giantProgressionCutoff L)) =
        pageAtModulus r (selectedPageZero input (giantProgressionCutoff L)) →
      (∀ b, movingRegularOutsidePairwise value outside (T b)) →
      Pairwise (fun i j => (reg i).Coprime (reg j)) →
      (∀ i, (∏ j, reg j).Coprime (p i)) →
      (∀ i, (sreg : ZMod (reg i)) ≠ 0) → (∀ i, other i ≠ 0) →
      (∀ i, greg i 0 = 0) → (∀ i, (∑ z : ZMod (reg i), ‖greg i z‖ ^ 2) = reg i) →
      (V : ℝ) ≤ Real.exp (Afreq * m) → hi - lo ≤ Real.exp (Wwin * m) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      (∀ z, |φ z| ≤ Bφ) → (∀ z w, |φ z - φ w| ≤ Dφ * |z - w|) →
      (∀ z, 1 ≤ |z| → φ z = 0) →
      ∀ u v a b center : ℝ,
      Real.exp ((49 / 1000 : ℝ) * L) ≤ center → u ≤ v → v ≤ u + 1 → v ≤ center + 1 →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ a → a ≤ b → b ≤ a + 1 →
      ‖complexPrimeInterval 1 0 a b (fun y => complexIntegerInterval 1 0 u v center (fun z =>
          movingOriginalSupportedOuterPair p value outside childBound pivotBound
            (fun _ {_} _ => f) (fun _ {_} _ _ _ _ => 1) g (fun _ => Dq) Finset.univ
            ψ X lo hi φ G Jleft Jright diagonal T t ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ *
          (naturalRegularMultiplier reg active sreg other greg ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ : ℂ))) -
        (∫ z in Set.Ioc u v, ∫ y in Set.Ioc a b,
          ((giantOuterWeight φ Jleft Jright diagonal (Real.exp z) (Real.exp y) *
            (((∏ j, if active j then (1 : ℝ) else 1 - (reg j : ℝ)⁻¹) : ℝ) : ℂ)) *
            movingPatternPrimeObservable e t (fun _ => small) slot (Equiv.refl _) pattern
              primes hprimes childBound pivotBound hfreq (fun _ {_} _ => f)
              (fun _ {_} _ _ _ _ => 1) outside R r p g (fun i _ => Dq i) input
              (giantProgressionCutoff L) y ψ X lo hi hlo hhi φ G (Real.exp z) (Real.exp y) x) *
            (Real.exp (z - center) : ℂ) / (y : ℂ)) *
          movingPatternHaarProduct e (fun q : primes => (q : ℕ)) (fun q => hprimes _ q.property)
            n t (fun _ => small) (movingPatternBulkLeaves n m slot (Equiv.refl _)) pattern x‖ ≤
        Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) +
          Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L)) := by
  filter_upwards [input.moving_original_supported_separated_diagonal_prime_rate ψ n r₀ k
    Afreq Wwin Bφ Dφ hAfreq hWwin hBφ hDφ] with L hL
  dsimp only
  intro B C J _ _ N e tierB tierC t small slot pattern primes hprimes x p _ g Dq
    reg _ active sreg other greg f outside childBound pivotBound R r _ P _ _ _ hfreq V
    X lo hi hlo hhi φ G Jleft Jright diagonal
  let m := spectatorBulkCount k L
  let value := fun i => (x i : ℕ)
  let T := movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern
  let hf := movingPatternFinBulkData_frequencies e t (fun _ => small) slot (Equiv.refl _)
    pattern (· ≠ 0) hfreq
  let nodes := fun b => (T b).formulaNodes value (fun i => (hprimes _ (x i).property).ne_zero)
    childBound pivotBound (hf b) (.prime false) (.prime true)
  let M := ∏ b, movingArithmeticModuli r p P Finset.univ b
  intro hB htier hdisjoint hV hlarge hfnorm hg hgnorm hout hR hprecision hsmallR hres hspecLarge hP hinj hc
    hRegEq hcop hfull hpageReg hpage houtside hreg hqs hsreg hother hgreg henergy
    hVA hwindow hpupper hφ hlip hφout u v a b center hcenter huv hv hvcenter ha hab hb
  have hprime (i) : (value i).Prime := hprimes _ (x i).property
  have hVN (side) : (T side).Frequencies (fun s => s.natAbs ≤ V) :=
    movingPatternFinBulkData_frequencies e t (fun _ => small) slot (Equiv.refl _) pattern _ hV side
  have hVR (side) : (T side).Frequencies (fun s => |(s : ℝ)| ≤ (V : ℝ)) :=
    (hVN side).mono (fun s hs => by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using (show (s.natAbs : ℝ) ≤ V by exact_mod_cast hs))
  have hsmall (side) := (T side).small_frequency_units value hprime V hlarge (hf side) (hVN side)
  have hfmod (side) := (T side).small_frequency_residues value hprime V hlarge (hf side) (hVN side)
  have hden (side i) : (T side).ModularDenominators value (p i) := by
    apply (T side).modularDenominators_of_units value (p i) (hres i)
    exact movingPatternFinBulkData_frequencies e t (fun _ => small) slot (Equiv.refl _)
      pattern (fun s => (s : ZMod (p i)) ≠ 0)
      (fun b s hs => intCast_ne_zero_of_natAbs_lt (p i) s (hfreq b s hs)
        ((hV b s hs).trans_lt (hspecLarge i))) side
  have hcover := movingPatternFinBulkData_internal_cover e tierB tierC t (fun _ => small)
    slot (Equiv.refl _) pattern hB htier (fun q : primes => (q : ℕ)) x
  have hcoverP (side o) (ho : o ∈ (T side).occurrences) (j) (hj : j ∈ o.current.compensationSlots) :
      value j ∈ P := by
    rw [hP]
    exact hcover side o ho j hj
  have hperiod := movingArithmeticModuli_periods r p P Finset.univ R (n + 1) hprecision

  have hweight (side) : ‖movingDataWeight (fun {_} _ => f) (fun {_} _ _ _ _ => 1) (T side)‖ ≤ 1 :=
    movingDataWeight_unit_norm_le_one (fun {_} _ => f) (fun s _ => hfnorm s) (T side)
  have hregular (side) : MovingSlotReversal.naturalProduct value (T side).regularSlots = ∏ j, reg j :=
    (movingPatternFinBulkData_regular_product e t small slot pattern value side).trans hRegEq
  have hqpos : 1 ≤ (∏ j, reg j) * M := by
    apply Nat.one_le_iff_ne_zero.mpr
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => (Fact.out : (reg j).Prime).ne_zero))
      (NeZero.ne M)
  have hh := hL (Fin (N + 1)) J p ((Sum.elim tierB tierC) ∘ e) value hprime hdisjoint outside
    childBound pivotBound T hf t
    (movingPatternFinBulkData_follows e t (fun _ => small) slot (Equiv.refl _) pattern)
    (movingPatternFinBulkData_levels e tierB tierC n m t (fun _ => small) slot (Equiv.refl _) pattern hB htier)
    (movingPatternFinBulkData_regular_coherent e t (fun _ => small) slot (Equiv.refl _) pattern)
    hsmall hfmod (fun _ {_} _ => f) (fun _ {_} _ _ _ _ => 1) g hg (fun _ => Dq)
    R hR hsmallR (fun side i => hden side i) hout reg hregular active sreg other greg
    X lo hi hlo hhi φ G Jleft Jright hφ hlip hφout diagonal V hVR (Nat.cast_nonneg _) hVA hwindow hpupper
    M inferInstance hperiod.1 (fun side o ho j hj => hperiod.2.1 _ (hcoverP side o ho j hj))
    (fun i => hperiod.2.2 i (Finset.mem_univ i))
    (by simpa only [hRegEq] using hcop)
    ((∏ j, reg j) * M) hqpos (by simpa only [hRegEq] using hfull) rfl
    houtside hreg hqs (by simpa only [hRegEq] using hpageReg)
    hsreg hother hgreg henergy u v a b center hcenter huv hv hvcenter ha hab hb hweight hgnorm
  rw [movingPatternPrimeObservable_outer_integral_crt e t (fun _ => small) slot (Equiv.refl _)
    pattern primes hprimes childBound pivotBound hfreq (fun _ {_} _ => f)
    (fun _ {_} _ _ _ _ => 1) outside R r p g (fun i _ => Dq i) input (giantProgressionCutoff L)
    ψ X lo hi hlo hhi φ G x P hP hinj hR hprecision hcoverP hc hpage]
  exact hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternCoefficientMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingOriginalPatternWeight_eq_coefficient_mul {A B C : Type*} [Fintype B] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (prime : A → ℕ) (n : ℕ) (pattern : Bool × MovingSampleIndex n → C)
    (G : (Fin (N + 1) → A) → ℂ) (x : Fin (N + 1) → A) :
    movingOriginalPatternWeight e μ ν prime n pattern G x =
      movingOriginalPatternWeight e μ ν prime n pattern (fun _ => 1) x * G x := by
  unfold movingOriginalPatternWeight movingPatternInjectionGuard
  split_ifs <;> ring


theorem movingPattern_coefficient_norm_le {A B C : Type*} [Fintype B] [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (prime : A → ℕ) (n : ℕ) (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (E U : ℝ) (hE : 0 ≤ E) (_hU : 0 ≤ U)
    (hprime : ∀ a, (prime a).Prime) (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (hsize : ∀ a, (prime a : ℝ) ≤ U) (x : Fin (N + 1) → A) :
    ‖movingOriginalPatternWeight e μ ν prime n pattern (fun _ => 1) x‖ ≤
      (((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)) * U ^ Fintype.card C) *
        productPrior (fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x := by
  let w := movingOriginalPatternWeight e μ ν prime n pattern (fun _ => 1) x
  let law := fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)
  let R := ∏ c : C, (prime (x (e.symm (.inr c))) : ℝ)
  let κ := (2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have hprior : 0 ≤ productPrior law x := productPrior_nonneg law (by
    intro i a
    dsimp only [law]
    cases e i <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · exact hν _ a
    · exact hμ _ a) x
  have hR : 0 < R := Finset.prod_pos (fun c _ => by exact_mod_cast (hprime _).pos)
  have hRupper : R ≤ U ^ Fintype.card C := by
    calc
      R ≤ ∏ _c : C, U := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun _ _ => hsize _)
      _ = _ := by simp
  have hb := movingPattern_fin_prior_bound e μ ν prime n pattern rep E hprime hμ hν hbound
    (movingPatternInjectionGuard e (fun _ => 1)) 1 zero_le_one
    (movingPatternInjectionGuard_norm e (fun _ => 1) 1 zero_le_one (fun _ => by simp)) x
  have hscalar : (∏ c : C, internalLineScalar true (prime (x (e.symm (.inr c))))) = R⁻¹ := by
    simp only [internalLineScalar, ite_true, R, Finset.prod_inv_distrib]
  change ‖w‖ * _ ≤ 1 * κ * productPrior law x at hb
  rw [hscalar, one_mul] at hb
  have hm := mul_le_mul_of_nonneg_right hb hR.le
  rw [mul_assoc, inv_mul_cancel₀ hR.ne', mul_one] at hm
  calc
    ‖w‖ ≤ (κ * productPrior law x) * R := hm
    _ ≤ (κ * productPrior law x) * U ^ Fintype.card C :=
      mul_le_mul_of_nonneg_left hRupper (mul_nonneg hκ hprior)
    _ = _ := by ring

theorem movingPattern_coefficient_mass_le {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (prime : A → ℕ) (n : ℕ) (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (E U : ℝ) (hE : 0 ≤ E) (hU : 0 ≤ U)
    (hprime : ∀ a, (prime a).Prime) (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hμmass : ∀ j, ∑ a, μ j a = 1) (hνmass : ∀ j, ∑ a, ν j a = 1)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E) (hsize : ∀ a, (prime a : ℝ) ≤ U) :
    (∑ x, ‖movingOriginalPatternWeight e μ ν prime n pattern (fun _ => 1) x‖) ≤
      (((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)) * U ^ Fintype.card C) := by
  let law := fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)
  have hlaw (i) : ∑ a, law i a = 1 := by
    dsimp only [law]
    cases e i with
    | inl b => exact hνmass b
    | inr c => exact hμmass _
  calc
    _ ≤ ∑ x, ((((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)) * U ^ Fintype.card C) *
      productPrior law x) := Finset.sum_le_sum (fun x _ =>
        movingPattern_coefficient_norm_le e μ ν prime n pattern rep E U hE hU hprime hμ hν hbound hsize x)
    _ = _ := by rw [← Finset.mul_sum, productPrior_mass law hlaw, mul_one]


theorem movingPattern_comparison_norm {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (prime : A → ℕ) (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (E U ε : ℝ) (hE : 0 ≤ E) (hU : 0 ≤ U) (hε : 0 ≤ ε)
    (hprime : ∀ a, (prime a).Prime) (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hμmass : ∀ j, ∑ a, μ j a = 1) (hνmass : ∀ j, ∑ a, ν j a = 1)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E) (hsize : ∀ a, (prime a : ℝ) ≤ U)
    (actual ideal : (Fin (N + 1) → A) → ℂ)
    (hcompare : ∀ x, movingOriginalPatternWeight e μ ν prime n pattern (fun _ => 1) x ≠ 0 →
      ‖actual x - ideal x‖ ≤ ε) :
    ‖∑ x, movingOriginalPatternWeight e μ ν prime n pattern actual x‖ ≤
      (((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)) * U ^ Fintype.card C) * ε +
      ‖∑ x, movingOriginalPatternWeight e μ ν prime n pattern ideal x‖ := by
  let w := movingOriginalPatternWeight e μ ν prime n pattern (fun _ => 1)
  have herror : ‖∑ x, w x * (actual x - ideal x)‖ ≤
      (((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)) * U ^ Fintype.card C) * ε := by
    calc
      _ ≤ ∑ x, ‖w x‖ * ε := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => by
        rw [norm_mul]
        by_cases hw : w x = 0
        · simp only [hw, norm_zero, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (hcompare x hw) (norm_nonneg _)))
      _ = (∑ x, ‖w x‖) * ε := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (movingPattern_coefficient_mass_le e μ ν prime n pattern rep E U hE hU
          hprime hμ hν hμmass hνmass hbound hsize) hε
  have heq : (∑ x, w x * actual x) =
      (∑ x, w x * (actual x - ideal x)) + ∑ x, w x * ideal x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have ha : (∑ x, movingOriginalPatternWeight e μ ν prime n pattern actual x) =
      ∑ x, w x * actual x := Finset.sum_congr rfl (fun x _ =>
        movingOriginalPatternWeight_eq_coefficient_mul e μ ν prime n pattern actual x)
  have hi : (∑ x, movingOriginalPatternWeight e μ ν prime n pattern ideal x) =
      ∑ x, w x * ideal x := Finset.sum_congr rfl (fun x _ =>
        movingOriginalPatternWeight_eq_coefficient_mul e μ ν prime n pattern ideal x)
  rw [ha, hi, heq]
  exact (norm_add_le _ _).trans (add_le_add herror (le_refl _))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternMixedHarmonicIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem movingPattern_mixed_harmonic_integral_bound {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C)
    (G : (Fin (N + 1) → A) → ℝ → ℝ → ℂ)
    (hG : ∀ x, Measurable (Function.uncurry (G x)))
    (u v r s center D : ℝ) (hu : 1 ≤ u) (hr : 1 ≤ r)
    (huv : u ≤ v) (hrs : r ≤ s) (hv : v ≤ u + 1) (hs : s ≤ r + 1) (hcenter : v ≤ center + 1) (hD : 0 ≤ D)
    (K : (Fin (N + 1) → A) → ℝ) (hK : ∀ x, 0 ≤ K x)
    (hbound : ∀ x a, a ∈ Set.Ioc u v → ∀ b, b ∈ Set.Ioc r s → ‖G x a b‖ ≤ K x)
    (hmean : ∀ a ∈ Set.Ioc u v, ∀ b ∈ Set.Ioc r s,
      ‖∑ x, movingOriginalPatternWeight e μ ν prime n pattern (fun x => G x a b) x *
        movingPatternHaarProduct e prime hprime n t small bulk pattern x‖ ≤ D) :
    ‖∑ x, movingOriginalPatternWeight e μ ν prime n pattern
        (fun x => ∫ a in Set.Ioc u v, ∫ b in Set.Ioc r s,
          G x a b * (Real.exp (a - center) : ℂ) / (b : ℂ)) x *
      movingPatternHaarProduct e prime hprime n t small bulk pattern x‖ ≤ (2 * Real.exp 1 * D) / r := by
  let w := movingOriginalPatternWeight e μ ν prime n pattern (fun _ => 1)
  let H := movingPatternHaarProduct e prime hprime n t small bulk pattern
  have hpoint (a : ℝ) (ha : a ∈ Set.Ioc u v) (b : ℝ) (hb : b ∈ Set.Ioc r s) :
      ‖∑ x, w x * (G x a b * H x)‖ ≤ D := by
    have he (x) : movingOriginalPatternWeight e μ ν prime n pattern (fun x => G x a b) x * H x =
        w x * (G x a b * H x) := by
      rw [movingOriginalPatternWeight_eq_coefficient_mul]
      exact mul_assoc _ _ _
    have hm := hmean a ha b hb
    change ‖∑ x, movingOriginalPatternWeight e μ ν prime n pattern (fun x => G x a b) x * H x‖ ≤ D at hm
    simpa only [he] using hm
  have h := finite_mixed_pair_sum_norm u v r s center D hu hr huv hrs hv hs hcenter hD w
    (fun x a b => G x a b * H x) (fun x => (hG x).mul_const (H x))
    (fun x => K x * ‖H x‖) (fun x => mul_nonneg (hK x) (norm_nonneg _))
    (by
      intro x a ha b hb
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound x a ha b hb) (norm_nonneg _)) hpoint
  have he (x) : movingOriginalPatternWeight e μ ν prime n pattern
        (fun x => ∫ a in Set.Ioc u v, ∫ b in Set.Ioc r s,
          G x a b * (Real.exp (a - center) : ℂ) / (b : ℂ)) x * H x =
      w x * ∫ a in Set.Ioc u v, ∫ b in Set.Ioc r s,
        (G x a b * H x) * (Real.exp (a - center) : ℂ) / (b : ℂ) := by
    rw [movingOriginalPatternWeight_eq_coefficient_mul]
    simp_rw [show ∀ a b : ℝ, (G x a b * H x) * (Real.exp (a - center) : ℂ) / (b : ℂ) =
      (G x a b * (Real.exp (a - center) : ℂ) / (b : ℂ)) * H x by intros; ring, integral_mul_const]
    exact mul_assoc _ _ _
  change ‖∑ x, movingOriginalPatternWeight e μ ν prime n pattern
    (fun x => ∫ a in Set.Ioc u v, ∫ b in Set.Ioc r s,
      G x a b * (Real.exp (a - center) : ℂ) / (b : ℂ)) x * H x‖ ≤ _
  simpa only [he] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternLogPrimeObservableCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap

section
variable {B C I : Type*} [Fintype I] {N n m : ℕ}
  (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
  (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
  (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
  (pattern : Bool × MovingSampleIndex n → C)
  (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
  (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
  (childBound pivotBound : ℕ → ℕ)
  (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
  (F : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℂ)
  (E : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℤ → ℤ → ℝ)
  (outside : List ℕ) (R : ℤ) (r : ℕ) [NeZero r]
  (p : I → ℕ) [∀ i, Fact (p i).Prime]
  (g : ∀ i, ZMod (p i) → ℂ)
  (twist : ∀ i, Bool → (ZMod (p i))ˣ)
  (P : PublishedProgressionInput) (Q : ℕ) (y : ℝ)
  (j₀ : TreeLeafIndex n × Fin m) (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ)
  (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
  (hV : ∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ V)
  (φ : ℝ → ℝ) (G : ℕ → ℝ) (Bφ Dφ : ℝ) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
  (hφ : ∀ x, |φ x| ≤ Bφ) (hlip : ∀ x y, |φ x - φ y| ≤ Dφ * |x - y|)
  (hφout : ∀ x, 1 ≤ |x| → φ x = 0) (L U : ℝ)
  {tlog : ℕ} (logSlots : Fin tlog → List (Fin (N + 1))) (cb : ℝ)

include hB htier hV hBφ hDφ hφ hlip hφout j₀ in
theorem movingPatternLogPrimeObservable_norm
    (hy : 0 ≤ y) (Kspec : I → ℝ) (hKspec : ∀ i, 0 ≤ Kspec i)
    (hgnorm : ∀ i z, ‖g i z‖ ≤ Kspec i)
    (x : Fin (N + 1) → primes) :
    let data := movingPatternFinBulkData e n m t small slot perm pattern
    let amp := 2 * (‖movingDataWeight (F false) (E false) (data false)‖ *
      ‖movingDataWeight (F true) (E true) (data true)‖)
    let W := (movingFourierVariationBudget ψ V lo hi n *
      (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
    ‖movingPatternLogPrimeObservable e t small slot perm pattern primes hprimes
      childBound pivotBound hfreq F E outside R r p g twist P Q y
      ψ X lo hi hlo hhi φ G L U logSlots cb x‖ ≤ (amp * ∏ i, Kspec i ^ (2 ^ (n + 1))) * W := by
  dsimp only
  let z := fun j => x (movingPatternBulkEmbedding e slot j)
  have heq : joinBulkNonbulk (movingPatternBulkEmbedding e slot) z (fun i => x i) = x := by
    funext i
    by_cases hi : i ∈ Set.range (movingPatternBulkEmbedding e slot)
    · obtain ⟨j, rfl⟩ := hi
      rw [joinBulkNonbulk_bulk]
    · exact joinBulkNonbulk_nonbulk (movingPatternBulkEmbedding e slot) z
        (fun i => x i) ⟨i, hi⟩
  have ho := movingPatternLogPrimeObservable_join e t small slot perm pattern primes hprimes
    childBound pivotBound hfreq F E outside R r p g twist P Q y
    ψ X lo hi hlo hhi φ G L U logSlots cb x z
  rw [heq] at ho
  rw [ho]
  exact movingPatternLogPrimeBulkHaar_norm e tierB tierC t small slot perm pattern hB htier
    (fun i => (x i : ℕ)) primes hprimes (fun i _ => hprimes _ (x i).property)
    childBound pivotBound hfreq F E outside R r p g twist P Q y j₀ ψ X lo hi V hlo hhi hV
    φ G Bφ Dφ hBφ hDφ hφ hlip hφout L U logSlots cb hy Kspec hKspec hgnorm z

end

end Ostmann

end OAI

end
