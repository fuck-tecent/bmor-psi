import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPairSquareLoss
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ArithmeticSplitData
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPrimeHaarError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PageRegularAverage
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularCoprime
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBadEventRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RegularMultiplierNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternPrimeNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedPageDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTemplate

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeBaseAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingInternalBaseFactor_prime_average {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) [Fact p.Prime] :
    (Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) : ℂ)⁻¹ *
      (∑ z : (ZMod p)ˣ × (ZMod p)ˣ, movingInternalBaseFactor value T p z.1 z.2) =
    (internalLineProbability false
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value T p j).a)
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value T p j).b) : ℂ) := by
  classical
  let P := fun z : (ZMod p)ˣ × (ZMod p)ˣ => ∀ j : MovingPrimeOccurrences value T p,
    let φ := MovingSlotReversal.naturalReduction p value
    let L := movingPrimeOccurrenceLine value T p j
    φ L.a * z.1 + φ L.b * z.2 = 0
  have hs : (∑ z : (ZMod p)ˣ × (ZMod p)ˣ, movingInternalBaseFactor value T p z.1 z.2) =
      (Fintype.card {z : (ZMod p)ˣ × (ZMod p)ˣ // P z} : ℂ) := by
    rw [Fintype.card_subtype]
    simp only [movingInternalBaseFactor, P, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  dsimp only [P] at hs
  rw [hs]
  simp only [internalLineProbability, Bool.false_eq_true, ite_false, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [mul_comm, ← div_eq_mul_inv]
  simp only [← Nat.card_eq_fintype_card]


theorem movingInternalPrimeProbability_eq_flags {σ : Type*} {n : ℕ}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (T : Bool → MovingSlotData σ n) (hlevels : ∀ side, (T side).Levels tier)
    (p : ℕ) [Fact p.Prime]
    (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod p) ≠ 0))
    (base : MovingPrimeOccurrences value T p) :
    internalLineProbability false
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value T p j).a)
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value T p j).b) =
      internalLineFlagWeight false p (fun s => arithmeticTestFlag
        (MovingSlotReversal.naturalReduction p value
          (lineTestPolynomials (movingPrimeOccurrenceLine value T p) base s) = 0)) := by
  classical
  let φ := MovingSlotReversal.naturalReduction p value
  let L := movingPrimeOccurrenceLine value T p
  have hd := movingPrimeOccurrenceLine_denominator_ne_zero tier value hprime hdisjoint T hlevels p hf
  have hr := movingPrimeOccurrenceLine_nonzero tier value hprime hdisjoint T hlevels p hf base
  have he (x y : ZMod p) : (∀ j, φ (L j).a * x + φ (L j).b * y = 0) ↔
      (∀ j, ((L j).normalized φ).1 * x + ((L j).normalized φ).2 * y = 0) := by
    apply forall_congr'
    intro j
    simp only [PolynomialGiantLine.normalized]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff, or_iff_left (hd j)]
  have hc := Nat.card_congr (Equiv.subtypeEquivRight
    (fun z : (ZMod p)ˣ × (ZMod p)ˣ => he z.1 z.2))
  have hr' : ((L base).normalized φ).1 ≠ 0 ∨ ((L base).normalized φ).2 ≠ 0 := by
    have hz := (L base).normalized_zero_iff φ (hd base)
    exact hr.imp (fun h h0 => h (hz.1.mp h0)) (fun h h0 => h (hz.2.mp h0))
  have hext := unit_lineSystem_integral_eq_flags L base φ hd hr'
  unfold internalLineProbability
  simp only [Bool.false_eq_true, ite_false, ← Nat.card_eq_fintype_card]
  simp only [← Nat.card_eq_fintype_card] at hext
  change (Nat.card {z : (ZMod p)ˣ × (ZMod p)ˣ //
    ∀ j, φ (L j).a * z.1 + φ (L j).b * z.2 = 0} : ℝ) /
      Nat.card ((ZMod p)ˣ × (ZMod p)ˣ) = _
  rw [hc]
  exact hext

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeProbabilityError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingInternalBaseFactor_prime_norm_average {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) [Fact p.Prime] :
    (Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) : ℝ)⁻¹ *
      (∑ z : (ZMod p)ˣ × (ZMod p)ˣ, ‖movingInternalBaseFactor value T p z.1 z.2‖) =
    internalLineProbability false
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value T p j).a)
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value T p j).b) := by
  have he (z : (ZMod p)ˣ × (ZMod p)ˣ) :
      (movingInternalBaseFactor value T p z.1 z.2).re =
        ‖movingInternalBaseFactor value T p z.1 z.2‖ := by
    unfold movingInternalBaseFactor
    split_ifs <;> simp
  have h := congrArg Complex.re (movingInternalBaseFactor_prime_average value T p)
  simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, he] using h

theorem movingInternalPrimeAverage_probability_error {σ : Type*} {n : ℕ}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (T : Bool → MovingSlotData σ n) (hlevels : ∀ side, (T side).Levels tier)
    (p : ℕ) [Fact p.Prime]
    (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod p) ≠ 0)) :
    let prob := internalLineProbability false
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value T p j).a)
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value T p j).b)
    ‖(Fintype.card ((ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ) : ℂ)⁻¹ *
        (∑ z : (ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ, movingInternalPairFactor value T p z.1 z.2) -
        (prob : ℂ)‖ ≤ (2 * (2 ^ n - 1 : ℕ) / (p : ℝ)) * prob := by
  have h := movingInternalPrimeAverage_base_error tier value hprime hdisjoint T hlevels p hf
  rw [movingInternalBaseFactor_prime_average, movingInternalBaseFactor_prime_norm_average] at h
  exact h

theorem movingInternalPrimeAverage_probability_norm_le {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) [Fact p.Prime] :
    ‖(Fintype.card ((ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ) : ℂ)⁻¹ *
        (∑ z : (ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ, movingInternalPairFactor value T p z.1 z.2)‖ ≤
      internalLineProbability false
        (fun j => MovingSlotReversal.naturalReduction p value
          (movingPrimeOccurrenceLine value T p j).a)
        (fun j => MovingSlotReversal.naturalReduction p value
          (movingPrimeOccurrenceLine value T p j).b) := by
  have h := movingInternalPrimeAverage_base_norm_le value T p
  rwa [movingInternalBaseFactor_prime_norm_average] at h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingReducedPageAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingReducedPair_regular_page_average {σ I J : Type*} [Fintype J] [DecidableEq J]
    (P : PublishedProgressionInput) (N : ℕ) (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (hlevels : ∀ b, (T b).Levels tier)
    (hsmall : ∀ b i, (T b).Frequencies (fun s => IsCoprime s (value i : ℤ)))
    (hout : ∀ b, movingRegularOutsidePairwise value outside (T b))
    (reg : J → ℕ) [∀ i, Fact (reg i).Prime] [∀ i, NeZero (reg i)] [NeZero (∏ i, reg i)]
    (hreg : Pairwise (fun i j => (reg i).Coprime (reg j)))
    (hregular : ∀ b, MovingSlotReversal.naturalProduct value (T b).regularSlots = ∏ i, reg i)
    (hq : ∀ i ∈ S, (∏ j, reg j).Coprime (q i))
    (r : ℕ) [NeZero r] [NeZero ((∏ i, reg i) * r)]
    (hr : r = movingReducedPairModulus value (fun i => (hprime i).ne_zero) outside
      childBound pivotBound T hf q S)
    (hpage : pageAtModulus ((∏ i, reg i) * r) (selectedPageZero P N) =
      pageAtModulus r (selectedPageZero P N))
    (active : J → Bool) (s : ℤ) (other : ∀ i, ZMod (reg i))
    (hs : ∀ i, (s : ZMod (reg i)) ≠ 0) (ho : ∀ i, other i ≠ 0)
    (greg : ∀ i, ZMod (reg i) → ℂ) (hg : ∀ i, greg i 0 = 0)
    (henergy : ∀ i, (∑ x : ZMod (reg i), ‖greg i x‖ ^ 2) = reg i) (y : ℝ) :
    let nodes := fun b => (T b).formulaNodes value (fun i => (hprime i).ne_zero)
      childBound pivotBound (hf b) (.prime false) (.prime true)
    let C := movingReducedPairResidueCoefficient q value outside F E g Dq S T nodes
    correctedMixedPairAverage P N ((∏ i, reg i) * r)
      (fun a b => C a b * (guardedRegularMultiplier reg active s other greg a b : ℂ)) y =
      ((∏ i, if active i then (1 : ℝ) else 1 - (reg i : ℝ)⁻¹ : ℝ) : ℂ) *
        correctedMixedPairAverage P N r C y := by
  dsimp only
  have hcop : (∏ i, reg i).Coprime r := by
    rw [hr]
    exact movingOriginalRegular_coprime_reduced tier value hprime hdisjoint outside childBound
      pivotBound T hf hlevels hsmall hout (∏ i, reg i) hregular q S hq
  apply periodic_coefficient_regular_page_average P N reg hreg r hcop hpage
    active s other hs ho greg hg henergy
  intro a b c d hab hcd
  apply movingReducedPairResidueCoefficient_modEq q value (fun i => (hprime i).ne_zero)
    outside childBound pivotBound F E g Dq S T hf a b c d
  · rw [← hr]
    exact Int.natCast_modEq_iff.mpr hab
  · rw [← hr]
    exact Int.natCast_modEq_iff.mpr hcd

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSeparatedDiagonalComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
universe u v w
open Filter MeasureTheory
open scoped BigOperators Classical SchwartzMap

theorem PublishedProgressionInput.moving_original_separated_diagonal_haar_rate (P : PublishedProgressionInput)
    (n : ℕ) (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (σ : Type u) (I : Type v) (J : Type w) [Fintype J]
      (p : I → ℕ) [∀ i, Fact (p i).Prime] (tier : σ → ℕ) (value : σ → ℕ)
      (hprime : ∀ i, (value i).Prime) (_hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
      (outside : List ℕ)
      (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
      (t : Bool → FrequencyTree ℤ n) (_hT : ∀ b, (T b).Follows (t b))
      (_hlevels : ∀ b, (T b).Levels tier) (_hcoh : ∀ b, (T b).RegularCoherent)
      (_hc : ∀ b, (T b).CompensationPrimeData value)
      (_hsmall : ∀ b i, (T b).Frequencies (fun s => IsCoprime s (value i : ℤ)))
      (_hfmod : ∀ b i, (T b).Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
      (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
      (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
      (g : ∀ i, ZMod (p i) → ℂ) (_hg : ∀ i, g i 0 = 0)
      (Dq : Bool → ∀ i, (ZMod (p i))ˣ) (S : Finset I)
      (R : ℤ) (_hR : ∀ b, (T b).frequencyProduct ∣ R)
      (_hsmallR : ∀ i, IsCoprime (value i : ℤ) R)
      (_hden : ∀ b i, i ∈ S → (T b).ModularDenominators value (p i))
      (_hcover : ∀ q ∈ outside, ∃ i ∈ S, p i = q)
      (reg : J → ℕ) [∀ i, Fact (reg i).Prime]
      (_hregular : ∀ b, MovingSlotReversal.naturalProduct value (T b).regularSlots = ∏ i, reg i)
      (active : J → Bool) (sreg : ℤ) (other : ∀ i, ZMod (reg i)) (greg : ∀ i, ZMod (reg i) → ℂ)
      (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright B D : ℝ) (_hB : 0 ≤ B) (_hD : 0 ≤ D)
      (_hφ : ∀ x, |φ x| ≤ B) (_hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
      (_hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool) (V : ℝ), (∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V)) →
      ∀ M : ℕ, ∀ _hM : NeZero M,
      R ^ (n + 1) ∣ (M : ℤ) →
      (∀ b, ∀ o ∈ (T b).occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ (M : ℤ)) →
      (∀ i ∈ S, (p i : ℤ) ∣ (M : ℤ)) →
      (∏ i, reg i).Coprime M →
      ∀ Q q : ℕ, 2 ≤ Q → ∀ hq : 1 ≤ q, q ≤ Q →
      ∀ hqeq : q = (∏ i, reg i) * M,
      (∀ b, movingRegularOutsidePairwise value outside (T b)) →
      Pairwise (fun i j => (reg i).Coprime (reg j)) →
      (∀ i ∈ S, (∏ j, reg j).Coprime (p i)) →
      pageAtModulus q (selectedPageZero P Q) =
        pageAtModulus (M) (selectedPageZero P Q) →
      (∀ i, (sreg : ZMod (reg i)) ≠ 0) → (∀ i, other i ≠ 0) →
      (∀ i, greg i 0 = 0) → (∀ i, (∑ x : ZMod (reg i), ‖greg i x‖ ^ 2) = reg i) →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ u v r s J : ℝ,
      Real.exp ((49 / 1000 : ℝ) * L) ≤ J → u ≤ v → v ≤ u + 1 → v ≤ J + 1 →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ r → r ≤ s → s ≤ r + 1 →
      Real.log (q : ℝ) ≤ Real.exp ((12 / 1000 : ℝ) * L) →
      let nodes := fun b => (T b).formulaNodes value (fun i => (hprime i).ne_zero) childBound pivotBound (hf b) (.prime false) (.prime true)
      let c0 := movingSeparatedPairResidueCoefficient p value outside F E g Dq S T nodes R
      let c := fun a b => movingSeparatedPairResidueCoefficient p value outside F E g Dq S T nodes R a b *
        (guardedRegularMultiplier reg active sreg other greg a b : ℂ)
      ∀ A : ℝ, 0 ≤ A → (∀ a < q, ∀ b < q, ‖c a b‖ ≤ A) →
      2 * (A * giantOuterScalar diagonal) * movingOuterVariationBudget ψ V lo hi n B D diagonal ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      let : NeZero q := ⟨by omega⟩
      let : NeZero (M) := ⟨by
        intro hz
        rw [hz, mul_zero] at hqeq
        omega⟩
      ‖complexPrimeInterval 1 0 r s (fun y => complexIntegerInterval 1 0 u v J (fun x =>
          movingOriginalSupportedOuterPair p value outside childBound pivotBound F E g Dq S ψ X lo hi φ G
            Jleft Jright diagonal T t ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊ *
              (naturalRegularMultiplier reg active sreg other greg ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊ : ℂ))) -
        (∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
          movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y) *
            (Real.exp (x - J) : ℂ) * (((∏ i, if active i then (1 : ℝ) else 1 - (reg i : ℝ)⁻¹ : ℝ) : ℂ) *
              correctedMixedPairAverage P Q (M) c0 y) / (y : ℂ))‖ ≤
        Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) + Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L)) := by
  filter_upwards [P.moving_outer_coprime_mixed_haar_rate n C d] with L hL
  intro σ I J _ p _ tier value hprime hdisjoint outside childBound pivotBound T hf t hT
    hlevels hcoh hc hsmall hfmod F E g hg Dq S R hR hsmallR hden hcover
    reg instReg hregular active sreg other greg ψ X lo hi hlo hhi φ G
    Jleft Jright B D hB hD hφ hlip hout diagonal V hV M hM hfrequency hsquare hspectator hcop
    Q q hQ hq hqQ hqeq houtside hreg hqs hpage hsreg hother hgreg henergy hlog
    u v r s J0 hJ huv hshort hvJ hr hrs hrshort hqlog
  dsimp only
  intro A hA0 hA hbudget
  let : NeZero M := hM
  let : NeZero q := ⟨by omega⟩
  let : ∀ i, NeZero (reg i) := fun i => ⟨(Fact.out : (reg i).Prime).ne_zero⟩
  let : NeZero (∏ i, reg i) := ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => (Fact.out : (reg i).Prime).ne_zero)⟩
  let : NeZero ((∏ i, reg i) * M) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let nodes := fun b => (T b).formulaNodes value (fun i => (hprime i).ne_zero) childBound pivotBound (hf b) (.prime false) (.prime true)
  let c0 := movingSeparatedPairResidueCoefficient p value outside F E g Dq S T nodes R
  let c := fun a b => c0 a b * (guardedRegularMultiplier reg active sreg other greg a b : ℂ)
  have hbase := hL σ value (fun i => (hprime i).ne_zero) childBound pivotBound T hf ψ X lo hi hlo hhi
    φ G Jleft Jright B D hB hD hφ hlip hout diagonal V hV Q q hQ hq hqQ hlog
    u v r s J0 hJ huv hshort hvJ hr hrs hrshort hqlog c A hA0 hA hbudget
  dsimp only at hbase
  have hfactor (x y : ℕ) :
      movingOriginalSupportedOuterPair p value outside childBound pivotBound F E g Dq S ψ X lo hi φ G
        Jleft Jright diagonal T t x y *
          (naturalRegularMultiplier reg active sreg other greg x y : ℂ) =
      if x.Coprime y then c (x % q) (y % q) *
        movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal x y else 0 := by
    have hMq : M ∣ q := by rw [hqeq]; exact dvd_mul_left _ _
    exact movingOriginalSupportedSeparatedRegular_modulus_factor p tier value hprime hdisjoint outside
      childBound pivotBound F E g hg Dq S hcover ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout
      Jleft Jright diagonal T t hT hf hlevels hcoh hc hsmall hfmod R hR hsmallR hden
      reg hregular active sreg other greg q
      (hfrequency.trans (by exact_mod_cast hMq))
      (fun b o ho i hi => (hsquare b o ho i hi).trans (by exact_mod_cast hMq))
      (fun i hi => (hspectator i hi).trans (by exact_mod_cast hMq))
      (fun i => by rw [hqeq]; exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem reg (Finset.mem_univ i)) M) x y
  have hperiod (a b c d : ℕ) (hab : Nat.ModEq M a c) (hbd : Nat.ModEq M b d) : c0 a b = c0 c d := by
    exact movingSeparatedPairResidueCoefficient_modEq p value outside F E g Dq S T nodes R hf hR
      a b c d M hfrequency hsquare hspectator
      (Int.natCast_modEq_iff.mpr hab) (Int.natCast_modEq_iff.mpr hbd)
  have hcrt (y : ℝ) : correctedMixedPairAverage P Q q c y =
      ((∏ i, if active i then (1 : ℝ) else 1 - (reg i : ℝ)⁻¹ : ℝ) : ℂ) *
        correctedMixedPairAverage P Q M c0 y := by
    have hpM : pageAtModulus ((∏ i, reg i) * M) (selectedPageZero P Q) =
        pageAtModulus M (selectedPageZero P Q) := by simpa only [hqeq] using hpage
    have hh := periodic_coefficient_regular_page_average P Q reg hreg M hcop hpM
      active sreg other hsreg hother greg hgreg henergy c0 hperiod y
    simpa only [← hqeq] using hh
  simp_rw [hfactor]
  simpa only [hcrt] using hbase

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSeparatedNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingSeparatedResidueCoefficient_norm {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (B : I → ℝ) (hB : ∀ i ∈ S, 0 ≤ B i) (hg : ∀ i ∈ S, ∀ z, ‖g i z‖ ≤ B i)
    {n : ℕ} (T : MovingSlotData σ n) (nodes : List MovingFormulaNode)
    (R x y : ℤ) :
    ‖movingSeparatedResidueCoefficient q value outside F E g D S T nodes R x y‖ ≤
      ‖movingDataWeight F E T‖ * ∏ i ∈ S, B i ^ (2 ^ n) := by
  unfold movingSeparatedResidueCoefficient
  split_ifs
  · rw [norm_mul, norm_prod, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i hi => movingModularSpectator_norm value (q i) (g i) (D i)
        (B i) (hB i hi) (hg i hi) T x y)
  · simp only [norm_zero]
    exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i hi => pow_nonneg (hB i hi) _)

theorem movingSeparatedPairResidueCoefficient_norm {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (B : I → ℝ) (hB : ∀ i ∈ S, 0 ≤ B i) (hg : ∀ i ∈ S, ∀ z, ‖g i z‖ ≤ B i)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (R : ℤ) (x y : ℕ) :
    ‖movingSeparatedPairResidueCoefficient q value outside F E g D S T nodes R x y‖ ≤
      (‖movingDataWeight (F false) (E false) (T false)‖ * ∏ i ∈ S, B i ^ (2 ^ n)) *
      (‖movingDataWeight (F true) (E true) (T true)‖ * ∏ i ∈ S, B i ^ (2 ^ n)) := by
  unfold movingSeparatedPairResidueCoefficient
  rw [norm_mul, Complex.norm_conj]
  apply mul_le_mul
  · exact movingSeparatedResidueCoefficient_norm q value outside _ _ g _ S B hB hg _ _ R x y
  · exact movingSeparatedResidueCoefficient_norm q value outside _ _ g _ S B hB hg _ _ R x y
  · exact norm_nonneg _
  · exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i hi => pow_nonneg (hB i hi) _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSeparatedRegularNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingSeparatedPair_with_regular_norm {σ I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (reg : J → ℕ) [∀ j, Fact (reg j).Prime]
    (value : σ → ℕ) (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i z, ‖g i z‖ ≤ p i)
    (Dq : Bool → ∀ i, (ZMod (p i))ˣ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (hweight : ∀ b, ‖movingDataWeight (F b) (E b) (T b)‖ ≤ 1)
    (active : J → Bool) (s : ℤ) (other : ∀ j, ZMod (reg j))
    (greg : ∀ j, ZMod (reg j) → ℂ)
    (henergy : ∀ j, (∑ x : ZMod (reg j), ‖greg j x‖ ^ 2) = reg j) (R : ℤ) (a b : ℕ) :
    ‖movingSeparatedPairResidueCoefficient p value outside F E g Dq Finset.univ T nodes R a b *
      (guardedRegularMultiplier reg active s other greg a b : ℂ)‖ ≤
        (∏ i, (p i : ℝ) ^ (2 ^ n)) ^ 2 * ∏ j, (reg j : ℝ) := by
  have hc := movingSeparatedPairResidueCoefficient_norm p value outside F E g Dq Finset.univ
    (fun i => (p i : ℝ)) (fun i _ => Nat.cast_nonneg _) (fun i _ => hg i) T nodes R a b
  have hr := guardedRegularMultiplier_le_prime_product reg active s other greg henergy a b
  have hprod : 0 ≤ ∏ i, (p i : ℝ) ^ (2 ^ n) := by positivity
  have hcs : ‖movingSeparatedPairResidueCoefficient p value outside F E g Dq Finset.univ T nodes R a b‖ ≤
      (∏ i, (p i : ℝ) ^ (2 ^ n)) ^ 2 := by
    apply hc.trans
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right (hweight false) hprod)
      (mul_le_mul_of_nonneg_right (hweight true) hprod) (by positivity) (by positivity)
    simpa only [one_mul, pow_two] using hh
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
  exact mul_le_mul hcs hr.2 hr.1 (sq_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSeparatedDiagonalRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped BigOperators Classical SchwartzMap

theorem PublishedProgressionInput.moving_original_separated_diagonal_prime_rate (P : PublishedProgressionInput)
    (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ) (Afreq Wwin B D : ℝ)
    (hAfreq : 0 ≤ Afreq) (hWwin : 0 ≤ Wwin) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (σ J : Type) [Fintype J] (p : Fin m → ℕ) [∀ i, Fact (p i).Prime] (tier : σ → ℕ) (value : σ → ℕ)
      (hprime : ∀ i, (value i).Prime) (_hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
      (outside : List ℕ)
      (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
      (t : Bool → FrequencyTree ℤ n) (_hT : ∀ b, (T b).Follows (t b))
      (_hlevels : ∀ b, (T b).Levels tier) (_hcoh : ∀ b, (T b).RegularCoherent)
      (_hc : ∀ b, (T b).CompensationPrimeData value)
      (_hsmall : ∀ b i, (T b).Frequencies (fun s => IsCoprime s (value i : ℤ)))
      (_hfmod : ∀ b i, (T b).Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
      (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
      (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
      (g : ∀ i, ZMod (p i) → ℂ) (_hg : ∀ i, g i 0 = 0)
      (Dq : Bool → ∀ i, (ZMod (p i))ˣ)
      (R : ℤ) (_hR : ∀ b, (T b).frequencyProduct ∣ R)
      (_hsmallR : ∀ i, IsCoprime (value i : ℤ) R)
      (_hden : ∀ b i, (T b).ModularDenominators value (p i))
      (_hcover : ∀ q ∈ outside, ∃ i, p i = q)
      (reg : J → ℕ) [∀ i, Fact (reg i).Prime]
      (_hregular : ∀ b, MovingSlotReversal.naturalProduct value (T b).regularSlots = ∏ i, reg i)
      (active : J → Bool) (sreg : ℤ) (other : ∀ i, ZMod (reg i)) (greg : ∀ i, ZMod (reg i) → ℂ)
      (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright : ℝ)
      (_hφ : ∀ x, |φ x| ≤ B) (_hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
      (_hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool) (V : ℝ), (∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V)) →
      0 ≤ V → V ≤ Real.exp (Afreq * m) → hi - lo ≤ Real.exp (Wwin * m) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      ∀ M : ℕ, ∀ _hM : NeZero M,
      R ^ (n + 1) ∣ (M : ℤ) →
      (∀ b, ∀ o ∈ (T b).occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ (M : ℤ)) →
      (∀ i, (p i : ℤ) ∣ (M : ℤ)) → (∏ i, reg i).Coprime M →
      ∀ q : ℕ, ∀ hq : 1 ≤ q, q ≤ giantProgressionCutoff L →
      ∀ hqeq : q = (∏ i, reg i) * M,
      (∀ b, movingRegularOutsidePairwise value outside (T b)) →
      Pairwise (fun i j => (reg i).Coprime (reg j)) →
      (∀ i, (∏ j, reg j).Coprime (p i)) →
      pageAtModulus q (selectedPageZero P (giantProgressionCutoff L)) =
        pageAtModulus (M) (selectedPageZero P (giantProgressionCutoff L)) →
      (∀ i, (sreg : ZMod (reg i)) ≠ 0) → (∀ i, other i ≠ 0) →
      (∀ i, greg i 0 = 0) → (∀ i, (∑ x : ZMod (reg i), ‖greg i x‖ ^ 2) = reg i) →
      ∀ u v r s J : ℝ,
      Real.exp ((49 / 1000 : ℝ) * L) ≤ J → u ≤ v → v ≤ u + 1 → v ≤ J + 1 →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ r → r ≤ s → s ≤ r + 1 →
      (∀ b, ‖movingDataWeight (F b) (E b) (T b)‖ ≤ 1) →
      (∀ i z, ‖g i z‖ ≤ p i) →
      let nodes := fun b => (T b).formulaNodes value (fun i => (hprime i).ne_zero) childBound pivotBound (hf b) (.prime false) (.prime true)
      let c0 := movingSeparatedPairResidueCoefficient p value outside F E g Dq Finset.univ T nodes R
      let : NeZero q := ⟨by omega⟩
      let : NeZero (M) := ⟨by
        intro hz
        rw [hz, mul_zero] at hqeq
        omega⟩
      ‖complexPrimeInterval 1 0 r s (fun y => complexIntegerInterval 1 0 u v J (fun x =>
          movingOriginalSupportedOuterPair p value outside childBound pivotBound F E g Dq Finset.univ ψ X lo hi φ G
            Jleft Jright diagonal T t ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊ *
              (naturalRegularMultiplier reg active sreg other greg ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊ : ℂ))) -
        (∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
          movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y) *
            (Real.exp (x - J) : ℂ) * (((∏ i, if active i then (1 : ℝ) else 1 - (reg i : ℝ)⁻¹ : ℝ) : ℂ) *
              correctedMixedPairAverage P (giantProgressionCutoff L) (M) c0 y) / (y : ℂ))‖ ≤
        Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) + Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L)) := by
  obtain ⟨C, hC, hbudget⟩ := moving_outer_variation_scale ψ n r₀ k Afreq Wwin B D 1
    hAfreq hWwin (by norm_num)
  filter_upwards [P.moving_original_separated_diagonal_haar_rate n C 2,
    eventually_ge_atTop (200 : ℝ)] with L hrate hL
  dsimp only
  intro σ J _ p _ tier value hprime hdisjoint outside childBound pivotBound T hf t hT
    hlevels hcoh hc hsmall hfmod F E g hg Dq R hR hsmallR hden hcover reg _ hregular active sreg other greg
    X lo hi hlo hhi φ G Jleft Jright hφ hlip hout diagonal V hV hV0 hVA hwindow hpupper
    M hM hfrequency hsquare hspectator hcop q hq hqQ hqeq houtside hreg hqs hpage hsreg hother hgreg henergy
    u v r s H hH huv hshort hvH hr hrs hrshort hweight hgnorm
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM.out
  have hregq : (∏ i, reg i) ≤ q := by
    change q = (∏ i, reg i) * M at hqeq
    rw [hqeq]
    exact Nat.le_mul_of_pos_right _ hMpos
  have hqlog := giantProgressionCutoff_log_le (by omega : 0 < q) hqQ
  have hregbound : (∏ i, (reg i : ℝ)) ≤ Real.exp (Real.exp ((12 / 1000 : ℝ) * L)) := by
    rw [← Nat.cast_prod]
    apply (Nat.cast_le.mpr hregq).trans
    exact (Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < q by omega))).mp hqlog
  let amp := (∏ i, (p i : ℝ) ^ (2 ^ n)) ^ 2 * ∏ j, (reg j : ℝ)
  have hamp0 : 0 ≤ amp := by dsimp only [amp]; positivity
  have hamp : amp ≤ 4 * (∏ i, (p i : ℝ) ^ (2 ^ n)) ^ 2 *
      Real.exp (1 * L + 1 * L * Real.exp ((12 / 1000 : ℝ) * L)) := by
    have hL1 : 1 ≤ L := by linarith only [hL]
    have hcoef : Real.exp ((12 / 1000 : ℝ) * L) ≤
        1 * L + 1 * L * Real.exp ((12 / 1000 : ℝ) * L) := by
      have hh := le_mul_of_one_le_left (Real.exp_nonneg ((12 / 1000 : ℝ) * L)) hL1
      linarith only [hh, hL1]
    have hh := hregbound.trans (Real.exp_le_exp.mpr hcoef)
    apply (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
    nlinarith only [mul_nonneg (sq_nonneg (∏ i, (p i : ℝ) ^ (2 ^ n)))
      (Real.exp_nonneg (1 * L + 1 * L * Real.exp ((12 / 1000 : ℝ) * L)))]
  have hb := hbudget L (by linarith only [hL]) p V lo hi amp diagonal
    hV0 hVA hhi hwindow hpupper hamp0 hamp
  have hQ := giantProgressionCutoff_bounds L hL
  apply hrate σ (Fin (spectatorBulkCount k L)) J p tier value hprime hdisjoint outside
    childBound pivotBound T hf t hT hlevels hcoh hc hsmall hfmod F E g hg Dq Finset.univ R hR hsmallR
    (fun b i _ => hden b i) (fun q hq => by obtain ⟨i, hi⟩ := hcover q hq; exact ⟨i, Finset.mem_univ i, hi⟩)
    reg hregular active sreg other greg ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD
    hφ hlip hout diagonal V hV M hM hfrequency hsquare
    (fun i _ => hspectator i) hcop (giantProgressionCutoff L) q hQ.1 hq hqQ hqeq houtside
    hreg (fun i _ => hqs i) hpage hsreg hother hgreg henergy hQ.2
    u v r s H hH huv hshort hvH hr hrs hrshort hqlog amp hamp0 _ hb
  intro a ha b hb
  exact movingSeparatedPair_with_regular_norm p reg value outside F E g hgnorm Dq T _
    hweight active sreg other greg henergy R a b

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSupportedSeparatedDiagonalRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped BigOperators Classical SchwartzMap

theorem PublishedProgressionInput.moving_original_supported_separated_diagonal_prime_rate (P : PublishedProgressionInput)
    (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ) (Afreq Wwin B D : ℝ)
    (hAfreq : 0 ≤ Afreq) (hWwin : 0 ≤ Wwin) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (σ J : Type) [Fintype J] (p : Fin m → ℕ) [∀ i, Fact (p i).Prime] (tier : σ → ℕ) (value : σ → ℕ)
      (hprime : ∀ i, (value i).Prime) (_hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
      (outside : List ℕ)
      (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
      (t : Bool → FrequencyTree ℤ n) (_hT : ∀ b, (T b).Follows (t b))
      (_hlevels : ∀ b, (T b).Levels tier) (_hcoh : ∀ b, (T b).RegularCoherent)
      (_hsmall : ∀ b i, (T b).Frequencies (fun s => IsCoprime s (value i : ℤ)))
      (_hfmod : ∀ b i, (T b).Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
      (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
      (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
      (g : ∀ i, ZMod (p i) → ℂ) (_hg : ∀ i, g i 0 = 0)
      (Dq : Bool → ∀ i, (ZMod (p i))ˣ)
      (R : ℤ) (_hR : ∀ b, (T b).frequencyProduct ∣ R)
      (_hsmallR : ∀ i, IsCoprime (value i : ℤ) R)
      (_hden : ∀ b i, (T b).ModularDenominators value (p i))
      (_hcover : ∀ q ∈ outside, ∃ i, p i = q)
      (reg : J → ℕ) [∀ i, Fact (reg i).Prime]
      (_hregular : ∀ b, MovingSlotReversal.naturalProduct value (T b).regularSlots = ∏ i, reg i)
      (active : J → Bool) (sreg : ℤ) (other : ∀ i, ZMod (reg i)) (greg : ∀ i, ZMod (reg i) → ℂ)
      (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright : ℝ)
      (_hφ : ∀ x, |φ x| ≤ B) (_hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
      (_hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool) (V : ℝ), (∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V)) →
      0 ≤ V → V ≤ Real.exp (Afreq * m) → hi - lo ≤ Real.exp (Wwin * m) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      ∀ M : ℕ, ∀ _hM : NeZero M,
      R ^ (n + 1) ∣ (M : ℤ) →
      (∀ b, ∀ o ∈ (T b).occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ (M : ℤ)) →
      (∀ i, (p i : ℤ) ∣ (M : ℤ)) → (∏ i, reg i).Coprime M →
      ∀ q : ℕ, ∀ hq : 1 ≤ q, q ≤ giantProgressionCutoff L →
      ∀ hqeq : q = (∏ i, reg i) * M,
      (∀ b, movingRegularOutsidePairwise value outside (T b)) →
      Pairwise (fun i j => (reg i).Coprime (reg j)) →
      (∀ i, (∏ j, reg j).Coprime (p i)) →
      pageAtModulus q (selectedPageZero P (giantProgressionCutoff L)) =
        pageAtModulus (M) (selectedPageZero P (giantProgressionCutoff L)) →
      (∀ i, (sreg : ZMod (reg i)) ≠ 0) → (∀ i, other i ≠ 0) →
      (∀ i, greg i 0 = 0) → (∀ i, (∑ x : ZMod (reg i), ‖greg i x‖ ^ 2) = reg i) →
      ∀ u v r s J : ℝ,
      Real.exp ((49 / 1000 : ℝ) * L) ≤ J → u ≤ v → v ≤ u + 1 → v ≤ J + 1 →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ r → r ≤ s → s ≤ r + 1 →
      (∀ b, ‖movingDataWeight (F b) (E b) (T b)‖ ≤ 1) →
      (∀ i z, ‖g i z‖ ≤ p i) →
      let nodes := fun b => (T b).formulaNodes value (fun i => (hprime i).ne_zero) childBound pivotBound (hf b) (.prime false) (.prime true)
      let c0 := movingSeparatedPairResidueCoefficient p value outside F E g Dq Finset.univ T nodes R
      let : NeZero q := ⟨by omega⟩
      let : NeZero (M) := ⟨by
        intro hz
        rw [hz, mul_zero] at hqeq
        omega⟩
      ‖complexPrimeInterval 1 0 r s (fun y => complexIntegerInterval 1 0 u v J (fun x =>
          movingOriginalSupportedOuterPair p value outside childBound pivotBound F E g Dq Finset.univ ψ X lo hi φ G
            Jleft Jright diagonal T t ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊ *
              (naturalRegularMultiplier reg active sreg other greg ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊ : ℂ))) -
        (∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
          movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y) *
            (Real.exp (x - J) : ℂ) * (((∏ i, if active i then (1 : ℝ) else 1 - (reg i : ℝ)⁻¹ : ℝ) : ℂ) *
              correctedMixedPairAverage P (giantProgressionCutoff L) (M) c0 y) / (y : ℂ))‖ ≤
        Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) + Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L)) := by
  filter_upwards [P.moving_original_separated_diagonal_prime_rate ψ n r₀ k Afreq Wwin B D
    hAfreq hWwin hB hD] with L hrate
  dsimp only
  intro σ J _ p _ tier value hprime hdisjoint outside childBound pivotBound T hf t hT
    hlevels hcoh hsmall hfmod F E g hg Dq R hR hsmallR hden hcover reg _ hregular active sreg other greg
    X lo hi hlo hhi φ G Jleft Jright hφ hlip hout diagonal V hV hV0 hVA hwindow hpupper
    M hM hfrequency hsquare hspectator hcop q hq hqQ hqeq houtside hreg hqs hpage hsreg hother hgreg henergy
    u v r s H hH huv hshort hvH hr hrs hrshort hweight hgnorm
  by_cases hd : ∀ b, (T b).CompensationDistinct value
  · have hc : ∀ b, (T b).CompensationPrimeData value := fun b =>
      (T b).compensationPrimeData_of_units value hprime (hsmall b) (hd b)
    exact hrate σ J p tier value hprime hdisjoint outside childBound pivotBound T hf t hT
      hlevels hcoh hc hsmall hfmod F E g hg Dq R hR hsmallR hden hcover reg hregular active sreg other greg
      X lo hi hlo hhi φ G Jleft Jright hφ hlip hout diagonal V hV hV0 hVA hwindow hpupper
      M hM hfrequency hsquare hspectator hcop q hq hqQ hqeq houtside hreg hqs hpage
      hsreg hother hgreg henergy u v r s H hH huv hshort hvH hr hrs hrshort hweight hgnorm
  · obtain ⟨b, hb⟩ := not_forall.mp hd
    have horiginal (XL XR : ℕ) :
        movingOriginalSupportedOuterPair p value outside childBound pivotBound F E g Dq Finset.univ
          ψ X lo hi φ G Jleft Jright diagonal T t XL XR = 0 := by
      have hz := movingSupportedWeight_zero_of_compensation_collision value outside
        (T b) (hcoh b) hb XL XR
      cases b <;> simp only [movingOriginalSupportedOuterPair, hz, map_zero, zero_mul, mul_zero]
    have hsep (nodes : Bool → List MovingFormulaNode) (a b' : ℕ) :
        movingSeparatedPairResidueCoefficient p value outside F E g Dq Finset.univ T nodes R a b' = 0 := by
      have hz := movingSeparatedResidueCoefficient_zero_of_compensation_collision p value outside
        (F b) (E b) g (Dq b) Finset.univ (T b) (nodes b) R a b' (hcoh b) hb
      cases b <;> simp only [movingSeparatedPairResidueCoefficient, hz, map_zero, zero_mul, mul_zero]
    simp [horiginal, hsep, correctedMixedPairAverage, complexPrimeInterval, complexIntegerInterval]
    positivity

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternCostRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter


theorem movingPattern_total_cost_le_exp (n : ℕ) (C L : ℝ) (hC : 1 ≤ C) (hL : 1 ≤ L) :
    (2 : ℝ) ^ ((4 * n * 2 ^ n) ^ 2) *
        (max 2 (Real.exp (C * L))) ^ (4 * n * 2 ^ n) ≤
      Real.exp ((((4 * n * 2 ^ n) ^ 2 + 4 * n * 2 ^ n : ℕ) : ℝ) * C * L) := by
  let J := 4 * n * 2 ^ n
  have hCL : 1 ≤ C * L := by
    calc
      1 = (1 : ℝ) * 1 := by norm_num
      _ ≤ C * L := mul_le_mul hC hL (by norm_num) (by linarith)
  have he : (2 : ℝ) ≤ Real.exp (C * L) := by
    have h := Real.add_one_le_exp (C * L)
    linarith
  rw [max_eq_right he]
  calc
    _ ≤ (Real.exp (C * L)) ^ (J ^ 2) * (Real.exp (C * L)) ^ J :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) he _) (by positivity)
    _ = Real.exp (((J ^ 2 + J : ℕ) : ℝ) * C * L) := by
      rw [← pow_add, ← Real.exp_nat_mul]
      congr 1
      ring


theorem movingPattern_internal_error_rate (n : ℕ) (C B c : ℝ)
    (hC : 1 ≤ C) (_hB : 0 ≤ B) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      ((2 : ℝ) ^ ((4 * n * 2 ^ n) ^ 2) *
        (max 2 (Real.exp (C * L))) ^ (4 * n * 2 ^ n)) *
        Real.exp (B * L ^ 2 + B * L * Real.exp ((1 / 1000 : ℝ) * L)) *
        Real.exp (-c * Real.exp ((1 / 100 : ℝ) * L)) ≤
      Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)) := by
  let K : ℝ := ((4 * n * 2 ^ n) ^ 2 + 4 * n * 2 ^ n : ℕ)
  let D := B + K * C
  filter_upwards [internal_prime_error D c hc, eventually_ge_atTop (1 : ℝ)] with L hrate hL
  have hK : 0 ≤ K := by positivity
  have hC0 : 0 ≤ C := by linarith
  have hpow : L ≤ L ^ 2 := by nlinarith
  have hKL : K * C * L ≤ K * C * L ^ 2 :=
    mul_le_mul_of_nonneg_left hpow (mul_nonneg hK hC0)
  have hrest : B * L * Real.exp ((1 / 1000 : ℝ) * L) ≤
      D * L * Real.exp ((1 / 1000 : ℝ) * L) := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    dsimp only [D]
    linarith [mul_nonneg hK hC0]
  have hexp : K * C * L + (B * L ^ 2 + B * L * Real.exp ((1 / 1000 : ℝ) * L)) ≤
      D * L ^ 2 + D * L * Real.exp ((1 / 1000 : ℝ) * L) := by
    dsimp only [D] at *
    nlinarith
  apply le_trans _ hrate
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  calc
    _ ≤ Real.exp (K * C * L) * Real.exp (B * L ^ 2 + B * L * Real.exp ((1 / 1000 : ℝ) * L)) :=
      mul_le_mul_of_nonneg_right (movingPattern_total_cost_le_exp n C L hC hL) (Real.exp_nonneg _)
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingInternalErrorRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter

noncomputable def movingInternalArithmeticError (n c d : ℕ) (F U α β V : ℝ) : ℝ :=
  ((2 * (2 ^ n - 1 : ℕ)) * c * Real.exp (-V)) +
    2 * ((c * (2 + 2 * (2 ^ n - 1)) : ℕ) : ℝ) *
      ((2 * ((n + 1) * d) : ℕ) * α +
        (Real.log (2 * ((2 * (F * U ^ d)) ^ (n + 1)) ^ 2) / V) * β)


theorem moving_internal_log_height (n d : ℕ) (F U C D L : ℝ)
    (hF : 1 ≤ F) (hU : 1 ≤ U) (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 1 ≤ L)
    (hfreq : Real.log F ≤ C * L) (hdegree : (d : ℝ) ≤ D * L)
    (hvalue : Real.log U ≤ Real.exp ((12 / 1000 : ℝ) * L)) :
    Real.log (2 * ((2 * (F * U ^ d)) ^ (n + 1)) ^ 2) ≤
      (1 + 2 * ((n : ℝ) + 1) * (1 + C + D)) * L *
        Real.exp ((12 / 1000 : ℝ) * L) := by
  have hF0 : 0 < F := lt_of_lt_of_le (by norm_num) hF
  have hU0 : 0 < U := lt_of_lt_of_le (by norm_num) hU
  have hexp : 1 ≤ Real.exp ((12 / 1000 : ℝ) * L) :=
    Real.one_le_exp_iff.mpr (by linarith)
  have heq : Real.log (2 * ((2 * (F * U ^ d)) ^ (n + 1)) ^ 2) =
      Real.log 2 + 2 * ((n : ℝ) + 1) *
        (Real.log 2 + Real.log F + (d : ℝ) * Real.log U) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity), Real.log_pow,
      Real.log_pow, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
      Real.log_mul hF0.ne' (pow_ne_zero _ hU0.ne'), Real.log_pow]
    push_cast
    ring
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hd : (d : ℝ) * Real.log U ≤ D * L * Real.exp ((12 / 1000 : ℝ) * L) :=
    mul_le_mul hdegree hvalue (Real.log_nonneg hU) (by positivity)
  have hCL : C * L ≤ C * L * Real.exp ((12 / 1000 : ℝ) * L) :=
    le_mul_of_one_le_right (by positivity) hexp
  have hunit : 1 ≤ L * Real.exp ((12 / 1000 : ℝ) * L) :=
    one_le_mul_of_one_le_of_one_le hL hexp
  have hinn : Real.log 2 + Real.log F + (d : ℝ) * Real.log U ≤
      (1 + C + D) * L * Real.exp ((12 / 1000 : ℝ) * L) := by
    nlinarith
  rw [heq]
  have hm := mul_le_mul_of_nonneg_left hinn
    (show 0 ≤ 2 * ((n : ℝ) + 1) by positivity)
  nlinarith


theorem moving_internal_error_small (n c : ℕ) (C D E : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    ∀ᶠ L : ℝ in atTop, ∀ (d : ℕ) (F U α β : ℝ),
      1 ≤ F → 1 ≤ U → 0 ≤ α →
      α ≤ Real.exp (E * L - Real.exp ((39 / 10000 : ℝ) * L)) → 0 ≤ β →
      Real.log F ≤ C * L → (d : ℝ) ≤ D * L →
      Real.log U ≤ Real.exp ((12 / 1000 : ℝ) * L) →
      β ≤ Real.exp (E * L - Real.exp ((1 / 100 : ℝ) * L)) →
      movingInternalArithmeticError n c d F U α β (Real.exp ((1 / 100 : ℝ) * L)) ≤
      Real.exp (-((1 / 2 : ℝ) * Real.exp ((39 / 10000 : ℝ) * L))) := by
  let K : ℝ := 1 + 2 * ((n : ℝ) + 1) * (1 + C + D)
  let a : ℝ := (2 * (2 ^ n - 1 : ℕ)) * c
  let b : ℝ := 2 * (c * (2 + 2 * (2 ^ n - 1)) : ℕ)
  let H : ℝ := a + b * (2 * ((n : ℝ) + 1) * D + K)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hrate := arithmetic_exponent_absorption 0 (39 / 10000) 0
    (H + E + 12 / 1000) (1 / 2) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hrate, eventually_ge_atTop (1 : ℝ)] with L hrate hL
  intro d F U α β hF hU hα0 hα hβ hfreq hdegree hvalue hβbound
  have hheight := moving_internal_log_height n d F U C D L hF hU hC hD hL hfreq hdegree hvalue
  have hV : 1 ≤ Real.exp ((1 / 100 : ℝ) * L) :=
    Real.one_le_exp_iff.mpr (by linarith)
  have hheight0 : 0 ≤ Real.log (2 * ((2 * (F * U ^ d)) ^ (n + 1)) ^ 2) := by
    apply Real.log_nonneg
    have hbase : 1 ≤ 2 * (F * U ^ d) := by
      have := one_le_mul_of_one_le_of_one_le hF (one_le_pow₀ hU (n := d))
      linarith
    have := one_le_pow₀ (one_le_pow₀ hbase (n := n + 1)) (n := 2)
    linarith
  have hquot : Real.log (2 * ((2 * (F * U ^ d)) ^ (n + 1)) ^ 2) /
      Real.exp ((1 / 100 : ℝ) * L) ≤ K * L * Real.exp ((12 / 1000 : ℝ) * L) :=
    (div_le_self hheight0 hV).trans hheight
  have hdeg : ((2 * ((n + 1) * d) : ℕ) : ℝ) ≤ 2 * ((n : ℝ) + 1) * D * L := by
    push_cast
    have hh := mul_le_mul_of_nonneg_left hdegree (show 0 ≤ 2 * ((n : ℝ) + 1) by positivity)
    nlinarith
  have hsave : Real.exp ((39 / 10000 : ℝ) * L) ≤ Real.exp ((1 / 100 : ℝ) * L) :=
    Real.exp_le_exp.mpr (by linarith)
  have hβcommon : β ≤ Real.exp (E * L - Real.exp ((39 / 10000 : ℝ) * L)) :=
    hβbound.trans (Real.exp_le_exp.mpr (by linarith))
  have hexp : 1 ≤ Real.exp ((12 / 1000 : ℝ) * L) :=
    Real.one_le_exp_iff.mpr (by linarith)
  have hunit : 1 ≤ L * Real.exp ((12 / 1000 : ℝ) * L) :=
    one_le_mul_of_one_le_of_one_le hL hexp
  have he0 : 0 ≤ E * L := mul_nonneg hE (by linarith)
  have he : Real.exp (-Real.exp ((1 / 100 : ℝ) * L)) ≤
      Real.exp (E * L - Real.exp ((39 / 10000 : ℝ) * L)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hterms :
      a * Real.exp (-Real.exp ((1 / 100 : ℝ) * L)) +
        b * (((2 * ((n + 1) * d) : ℕ) : ℝ) * α +
          Real.log (2 * ((2 * (F * U ^ d)) ^ (n + 1)) ^ 2) /
            Real.exp ((1 / 100 : ℝ) * L) * β) ≤
      H * L * Real.exp ((12 / 1000 : ℝ) * L) *
        Real.exp (E * L - Real.exp ((39 / 10000 : ℝ) * L)) := by
    have hdeg' : 2 * ((n : ℝ) + 1) * D * L ≤
        2 * ((n : ℝ) + 1) * D * L * Real.exp ((12 / 1000 : ℝ) * L) :=
      le_mul_of_one_le_right (by positivity) hexp
    have hαterm := mul_le_mul hdeg hα hα0 (by positivity)
    have hβterm := mul_le_mul hquot hβcommon hβ (by positivity)
    have hsum := add_le_add hαterm hβterm
    have hsum' :
        ((2 * ((n + 1) * d) : ℕ) : ℝ) * α +
            Real.log (2 * ((2 * (F * U ^ d)) ^ (n + 1)) ^ 2) /
              Real.exp ((1 / 100 : ℝ) * L) * β ≤
        (2 * ((n : ℝ) + 1) * D * L + K * L * Real.exp ((12 / 1000 : ℝ) * L)) *
          Real.exp (E * L - Real.exp ((39 / 10000 : ℝ) * L)) :=
      hsum.trans_eq (by ring)
    have hbm := mul_le_mul_of_nonneg_left
      (hsum'.trans (mul_le_mul_of_nonneg_right (add_le_add hdeg' le_rfl) (Real.exp_nonneg _))) hb
    have ham := mul_le_mul_of_nonneg_left he ha
    have ha' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hunit ha)
      (Real.exp_nonneg (E * L - Real.exp ((39 / 10000 : ℝ) * L)))
    simp only [mul_one] at ha'
    exact (add_le_add (ham.trans ha') hbm).trans_eq (by dsimp only [H]; ring)
  change a * _ + b * _ ≤ _
  apply hterms.trans
  have hpref : H * L ≤ Real.exp (H * L) := by
    linarith [Real.add_one_le_exp (H * L)]
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpref (Real.exp_nonneg ((12 / 1000 : ℝ) * L)))
    (Real.exp_nonneg (E * L - Real.exp ((39 / 10000 : ℝ) * L)))
  apply hh.trans
  simp only [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [pow_one, zero_mul, Real.exp_zero, mul_one] at hrate
  have : (H + E + 12 / 1000) * L ≤ (1 / 2 : ℝ) * Real.exp ((39 / 10000 : ℝ) * L) := by
    have hc : 0 ≤ (H + E + 12 / 1000) * L := by positivity
    nlinarith
  linarith


theorem moving_internal_error_with_cost (n c : ℕ) (C D E Cprior B : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) (hCprior : 1 ≤ Cprior) (_hB : 0 ≤ B) :
    ∀ᶠ L : ℝ in atTop, ∀ (d : ℕ) (F U α β : ℝ),
      1 ≤ F → 1 ≤ U → 0 ≤ α →
      α ≤ Real.exp (E * L - Real.exp ((39 / 10000 : ℝ) * L)) → 0 ≤ β →
      Real.log F ≤ C * L → (d : ℝ) ≤ D * L →
      Real.log U ≤ Real.exp ((12 / 1000 : ℝ) * L) →
      β ≤ Real.exp (E * L - Real.exp ((1 / 100 : ℝ) * L)) →
      ((2 : ℝ) ^ ((4 * n * 2 ^ n) ^ 2) *
        (max 2 (Real.exp (Cprior * L))) ^ (4 * n * 2 ^ n)) *
        Real.exp (B * L ^ 2 + B * L * Real.exp ((1 / 1000 : ℝ) * L)) *
        movingInternalArithmeticError n c d F U α β (Real.exp ((1 / 100 : ℝ) * L)) ≤
          Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)) := by
  let J : ℝ := ((4 * n * 2 ^ n) ^ 2 + 4 * n * 2 ^ n : ℕ)
  let B' := B + J * Cprior
  filter_upwards [moving_internal_error_small n c C D E hC hD hE,
    arithmetic_error_absorption (1 / 1000) (39 / 10000) (2 / 1000) B' (1 / 2) 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hsmall hcost hL
  intro d F U α β hF hU hα0 hα hβ hfreq hdegree hvalue hβbound
  have hJ : 0 ≤ J := by positivity
  have hJL : J * Cprior * L ≤ J * Cprior * L ^ 2 := by
    have hC0 : 0 ≤ Cprior := by linarith
    exact mul_le_mul_of_nonneg_left (by nlinarith : L ≤ L ^ 2) (mul_nonneg hJ hC0)
  have hrest : B * L * Real.exp ((1 / 1000 : ℝ) * L) ≤
      B' * L * Real.exp ((1 / 1000 : ℝ) * L) := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    dsimp only [B']
    nlinarith [mul_nonneg hJ (show 0 ≤ Cprior by linarith)]
  have hbudget :
      ((2 : ℝ) ^ ((4 * n * 2 ^ n) ^ 2) *
        (max 2 (Real.exp (Cprior * L))) ^ (4 * n * 2 ^ n)) *
        Real.exp (B * L ^ 2 + B * L * Real.exp ((1 / 1000 : ℝ) * L)) ≤
      Real.exp (B' * L ^ 2 + B' * L * Real.exp ((1 / 1000 : ℝ) * L)) := by
    apply (mul_le_mul_of_nonneg_right
      (movingPattern_total_cost_le_exp n Cprior L hCprior hL) (Real.exp_nonneg _)).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [B']
    nlinarith
  have hs := hsmall d F U α β hF hU hα0 hα hβ hfreq hdegree hvalue hβbound
  exact ((mul_le_mul_of_nonneg_left hs (by positivity)).trans
    (mul_le_mul_of_nonneg_right hbudget (Real.exp_nonneg _))).trans
      (by simpa only [neg_mul] using hcost)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternMixedPrimeInitialNormRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap


theorem PublishedProgressionInput.movingPattern_initial_mixed_prime_norm_rate
    (P : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A Wwin Bφ Dφ F Cmass : ℝ)
    (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (hF : 0 ≤ F) (hCmass : 1 ≤ Cmass)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi),
      hi - lo ≤ Real.exp (Wwin * m) →
      ∀ (Bidx Cidx Cell : Type) [Fintype Cell] (N : ℕ)
        (e : Fin (N + 1) ≃ Bidx ⊕ Cidx) (tierB : Bidx → ℕ) (tierC : Cidx → ℕ)
        (t : Bool → FrequencyTree ℤ n)
        (small : Bool → TreeLeafTuple (List Bidx) n)
        (slot : (TreeLeafIndex n × Fin m) ↪ Bidx)
        (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
        (pattern : Bool × MovingSampleIndex n → Cidx)
        (base : Fin (N + 1) → ℕ) (primes : Finset ℕ)
        (hprimes : ∀ p ∈ primes, p.Prime)
        (hbase : ∀ i ∉ Set.range (movingPatternBulkEmbedding e slot), (base i).Prime)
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
        (deleted : (TreeLeafIndex n × Fin m) → Finset ℕ),
      let data := movingPatternFinBulkData e n m t small slot perm pattern
      let M := ∏ i, bulkResidueModuli r p i
      let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
        (fun c => u j c.1) (fun c => v j c.1)
      let amp := 2 * (‖movingDataWeight (Fw false) (Ew false) (data false)‖ *
        ‖movingDataWeight (Fw true) (Ew true) (data true)‖)
      let freq := frozenBulkFrequencyFactor base (movingPatternBulkEmbedding e slot) outside
        Fw Ew data childBound R r P Qfreq y
      let spec := fun i => frozenBulkSpectatorHaar base n m t
        (fun b => movingPatternFiniteSmall e n (small b)) (movingPatternFiniteSamples e n pattern)
        (twist i) perm (normalizedResidueTransform (sets i))
      let a := fun z => freq (bulkResidueEquiv r p _hc z).1 *
        ∏ i, spec i ((bulkResidueEquiv r p _hc z).2 i)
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
      (∀ j, ((deleted j).card : ℝ) ≤ Real.exp (Cmass * L)) →
      (∀ j, Real.exp (-Cmass * L) ≤ ∑ q ∈ S j, (q : ℝ)⁻¹) →
      (∀ j i, i ∉ Set.range (movingPatternBulkEmbedding e slot) → base i ∈ deleted j) →
      (∀ q ∈ outside, q.Prime) → (∀ j q, q ∈ outside → q ∈ deleted j) →
      0 ≤ A₀ →
      (∀ z : (TreeLeafIndex n × Fin m) → ℝ, (∀ j, 0 ≤ z j) →
        (Fintype.card ((TreeLeafIndex n × Fin m) → (ZMod M)ˣ) : ℝ)⁻¹ *
          ∑ w, ‖a w * ∏ j, pageGiantWeight P (bulkProgressionCutoff L) M
            (w j).val.val (z j)‖ ≤ A₀) →
      ∀ _c₀ : Cell × (ZMod M)ˣ,
      ∀ initial : (TreeLeafIndex n × Fin m) → Finset ℕ,
      (∀ j, initial j ⊆ S j) → (∀ j, S j \ deleted j ⊆ initial j) →
      ‖∑ x : (TreeLeafIndex n × Fin m) → primes,
        ((∏ j, primeSubsetPrior primes (initial j) (x j) : ℝ) : ℂ) *
          movingPatternPrimeBulkHaar e t small slot perm pattern base primes hprimes hbase
            childBound pivotBound hfreq Fw Ew outside R r p
            (fun i => normalizedResidueTransform (sets i)) twist P Qfreq
            y ψ X lo hi hlo hhi φ G XL U x‖ ≤
        ((((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) *
          Bφ ^ (2 ^ n - 1)) ^ 2) * A₀) * 2 ^ Fintype.card (TreeLeafIndex n × Fin m) +
          Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
          2 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)) := by
  have hconditional := P.movingPattern_original_mixed_prime_norm_rate ψ n r₀ k
    A Wwin Bφ Dφ F Cmass hA hWwin hF hCmass hBφ hDφ
  filter_upwards [hconditional, movingPattern_bad_event_rate_window ψ n r₀ k
    A Wwin Bφ Dφ F (Cmass + 1) hA hWwin hF,
    P.original_harmonic_box_rate Cmass hCmass, eventually_ge_atTop (2000 : ℝ)]
    with L hconditional hbad hnormal hL
  dsimp only
  intro lo hi hlo hhi hwindow Bidx Cidx Cell _ N e tierB tierC t small slot perm pattern base primes hprimes hbase
    childBound pivotBound hfreq Fw Ew outside R r _ p _ hc _ twist sets Qfreq y X A₀ j₀ φ G XL U u v deleted
    hsmall hB htier hsmallLen hR hr hV hsets hsetsp hamp hy hpupper hMQ hφ hlip hφout
    hcard hu hulow huv hshort hsep hMcell hS hdel hmass hdelbase hout hdelout hA₀ hlocal c₀
    initial hsub hretain
  let m := spectatorBulkCount k L
  let data := movingPatternFinBulkData e n m t small slot perm pattern
  let M := ∏ i, bulkResidueModuli r p i
  let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
    (fun c => u j c.1) (fun c => v j c.1)
  let amp := 2 * (‖movingDataWeight (Fw false) (Ew false) (data false)‖ *
    ‖movingDataWeight (Fw true) (Ew true) (data true)‖)
  let Z := fun j => (∑ q ∈ S j \ deleted j, (q : ℝ)⁻¹)⁻¹
  let W := (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
    (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
  have hQ := bulkProgressionCutoff_bounds L hL
  have hnorm (j) : 0 < (∑ q ∈ S j \ deleted j, (q : ℝ)⁻¹) ∧
      Z j ≤ Real.exp ((Cmass + 1) * L) ∧
      Z j * (∑ c, ∫ x in Set.Ioc (u j c) (v j c), (x : ℝ)⁻¹) ≤ 2 := by
    have heq := unitPrimeCellSupport_eq M (u j) (v j) (hMcell j)
    have hh := hnormal Cell (bulkProgressionCutoff L) hQ.1 hQ.2 hcard
      (u j) (v j) (deleted j) (hu j) (hulow j) (huv j) (hshort j) (hsep j) (hdel j)
    simpa only [← heq, S, Z] using hh (by simpa only [← heq, S] using hmass j)
  have hlow (j) (q : ℕ) (hq : q ∈ S j) :
      Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (q : ℝ) := by
    obtain ⟨c, _, hqc⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, _, hql, _⟩ := mem_primeLogCellSet_iff.mp hqc
    exact (Real.le_log_iff_exp_le (by exact_mod_cast hqp.pos)).mp ((hulow j c.1).trans hql.le)
  have hZ0 (j) : 0 ≤ Z j := inv_nonneg.mpr (hnorm j).1.le
  have hamp0 : 0 ≤ amp := by dsimp only [amp]; positivity
  have hbd := hbad lo hi hhi hwindow p S deleted Z amp ((Cmass + 1) * L)
    (Real.exp ((39 / 10000 : ℝ) * L)) hpupper hZ0 (fun j => (hnorm j).2.1)
    (fun j => (hdel j).trans (Real.exp_le_exp.mpr (by nlinarith))) le_rfl hamp0 hamp le_rfl hlow
  have hdeletedBound := hconditional lo hi hlo hhi hwindow Bidx Cidx Cell N e tierB tierC t small slot perm pattern
    base primes hprimes hbase childBound pivotBound hfreq Fw Ew outside R r p hc twist sets Qfreq y X A₀
    j₀ φ G XL U u v deleted hsmall hB htier hsmallLen hR hr hV hsets hsetsp hamp hy hpupper hMQ
    hφ hlip hφout hcard hu hulow huv hshort hsep hMcell hS hdel hmass hdelbase hout hdelout
    hA₀ hlocal c₀
  let cost := (amp * ∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) * W
  have hpoint (x : (TreeLeafIndex n × Fin m) → primes) :
      ‖movingPatternPrimeBulkHaar e t small slot perm pattern base primes hprimes hbase
        childBound pivotBound hfreq Fw Ew outside R r p
        (fun i => normalizedResidueTransform (sets i)) twist P Qfreq
        y ψ X lo hi hlo hhi φ G XL U x‖ ≤ cost :=
    movingPatternPrimeBulkHaar_norm e tierB tierC t small slot perm pattern hB htier
      base primes hprimes hbase childBound pivotBound hfreq Fw Ew outside R r p
      (fun i => normalizedResidueTransform (sets i)) twist P Qfreq y
      j₀ ψ X lo hi (Real.exp (A * m)) hlo hhi hV φ G Bφ Dφ hBφ hDφ hφ hlip hφout XL U
      hy (fun i => (p i : ℝ)) (fun i => Nat.cast_nonneg _)
      (fun i z => normalizedResidueTransform_norm_le_prime (sets i) (hsets i) (hsetsp i) z) x
  have hcollision : 0 ≤ cost * (Fintype.card (TreeLeafIndex n × Fin m) : ℝ) ^ 2 *
      Real.exp ((Cmass + 1) * L - Real.exp ((39 / 10000 : ℝ) * L)) := by
    dsimp only [cost, W, amp]
    positivity
  have hreturnCost := (le_add_of_nonneg_left hcollision).trans hbd
  have hcost0 : 0 ≤ cost := by dsimp only [cost, W, amp]; positivity
  have hfinal := @nested_prime_prior_three_errors (TreeLeafIndex n × Fin m)
    inferInstance primes S initial deleted hS hsub hretain (fun j => (hnorm j).1)
    (fun x => movingPatternPrimeBulkHaar e t small slot perm pattern base primes hprimes hbase
      childBound pivotBound hfreq Fw Ew outside R r p
      (fun i => normalizedResidueTransform (sets i)) twist P Qfreq
      y ψ X lo hi hlo hhi φ G XL U x)
    cost (((((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) *
      Bφ ^ (2 ^ n - 1)) ^ 2) * A₀) * 2 ^ Fintype.card (TreeLeafIndex n × Fin m)) (Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)))
    (Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))) hcost0 hpoint
    (by simpa only [finite_univ_canonical, m, S, M] using hdeletedBound)
    (by simpa only [finite_univ_canonical, cost, W, m, Z] using hreturnCost)
  simpa only [finite_univ_canonical, m, S, M] using hfinal

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternMixedPrimeSelectedNormRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap


theorem PublishedProgressionInput.movingPattern_selected_mixed_prime_norm_rate
    (P : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A Wwin Bφ Dφ F Cmass : ℝ)
    (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (hF : 0 ≤ F) (hCmass : 1 ≤ Cmass)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi),
      hi - lo ≤ Real.exp (Wwin * m) →
      ∀ (Bidx Cidx Cell : Type) [Fintype Cell] (N : ℕ)
        (e : Fin (N + 1) ≃ Bidx ⊕ Cidx) (tierB : Bidx → ℕ) (tierC : Cidx → ℕ)
        (t : Bool → FrequencyTree ℤ n)
        (small : Bool → TreeLeafTuple (List Bidx) n)
        (slot : (TreeLeafIndex n × Fin m) ↪ Bidx)
        (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
        (pattern : Bool × MovingSampleIndex n → Cidx)
        (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
        (base : Fin (N + 1) → primes)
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
        (deleted : (TreeLeafIndex n × Fin m) → Finset ℕ),
      let data := movingPatternFinBulkData e n m t small slot perm pattern
      let M := ∏ i, bulkResidueModuli r p i
      let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
        (fun c => u j c.1) (fun c => v j c.1)
      let amp := 2 * (‖movingDataWeight (Fw false) (Ew false) (data false)‖ *
        ‖movingDataWeight (Fw true) (Ew true) (data true)‖)
      let freq := frozenBulkFrequencyFactor (fun i => (base i : ℕ)) (movingPatternBulkEmbedding e slot) outside
        Fw Ew data childBound R r P Qfreq y
      let spec := fun i => frozenBulkSpectatorHaar (fun i => (base i : ℕ)) n m t
        (fun b => movingPatternFiniteSmall e n (small b)) (movingPatternFiniteSamples e n pattern)
        (twist i) perm (normalizedResidueTransform (sets i))
      let a := fun z => freq (bulkResidueEquiv r p _hc z).1 *
        ∏ i, spec i ((bulkResidueEquiv r p _hc z).2 i)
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
      (∀ j, ((deleted j).card : ℝ) ≤ Real.exp (Cmass * L)) →
      (∀ j, Real.exp (-Cmass * L) ≤ ∑ q ∈ S j, (q : ℝ)⁻¹) →
      (∀ j i, i ∉ Set.range (movingPatternBulkEmbedding e slot) → (base i : ℕ) ∈ deleted j) →
      (∀ q ∈ outside, q.Prime) → (∀ j q, q ∈ outside → q ∈ deleted j) →
      0 ≤ A₀ →
      (∀ z : (TreeLeafIndex n × Fin m) → ℝ, (∀ j, 0 ≤ z j) →
        (Fintype.card ((TreeLeafIndex n × Fin m) → (ZMod M)ˣ) : ℝ)⁻¹ *
          ∑ w, ‖a w * ∏ j, pageGiantWeight P (bulkProgressionCutoff L) M
            (w j).val.val (z j)‖ ≤ A₀) →
      ∀ _c₀ : Cell × (ZMod M)ˣ,
      ∀ initial : (TreeLeafIndex n × Fin m) → Finset ℕ,
      (∀ j, initial j ⊆ S j) → (∀ j, S j \ deleted j ⊆ initial j) →
      ∀ ν : Bidx → primes → ℝ,
      (∀ j, ν (slot j) = primeSubsetPrior primes (initial j)) →
      ‖movingPatternBulkMean e ν slot
        (movingPatternPrimeObservable e t small slot perm pattern primes hprimes
          childBound pivotBound hfreq Fw Ew outside R r p
          (fun i => normalizedResidueTransform (sets i)) twist P Qfreq
          y ψ X lo hi hlo hhi φ G XL U) base‖ ≤
        ((((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) *
          Bφ ^ (2 ^ n - 1)) ^ 2) * A₀) * 2 ^ Fintype.card (TreeLeafIndex n × Fin m) +
          Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
          2 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)) := by
  filter_upwards [P.movingPattern_initial_mixed_prime_norm_rate ψ n r₀ k A Wwin Bφ Dφ F Cmass
    hA hWwin hF hCmass hBφ hDφ] with L hrate
  dsimp only
  intro lo hi hlo hhi hwindow Bidx Cidx Cell _ N e tierB tierC t small slot perm pattern primes hprimes base
    childBound pivotBound hfreq Fw Ew outside R r _ p _ hc _ twist sets Qfreq y X A₀ j₀ φ G XL U u v deleted
    hsmall hB htier hsmallLen hR hr hV hsets hsetsp hamp hy hpupper hMQ hφ hlip hφout
    hcard hu hulow huv hshort hsep hMcell hS hdel hmass hdelbase hout hdelout hA₀ hlocal c₀
    initial hsub hretain ν hν
  rw [movingPatternBulkMean_primeObservable]
  · exact hrate lo hi hlo hhi hwindow Bidx Cidx Cell N e tierB tierC t small slot perm pattern
      (fun i => (base i : ℕ)) primes hprimes (fun i _ => hprimes _ (base i).property)
      childBound pivotBound hfreq Fw Ew outside R r p hc twist sets Qfreq y X A₀ j₀ φ G XL U u v deleted
      hsmall hB htier hsmallLen hR hr hV hsets hsetsp hamp hy hpupper hMQ hφ hlip hφout
      hcard hu hulow huv hshort hsep hMcell hS hdel hmass hdelbase hout hdelout hA₀ hlocal c₀
      initial hsub hretain
  · exact hν

end Ostmann

end OAI

end
