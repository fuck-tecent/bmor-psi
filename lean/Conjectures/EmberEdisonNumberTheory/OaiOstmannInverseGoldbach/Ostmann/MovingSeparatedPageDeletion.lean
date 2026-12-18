import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedAverages
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkIdentity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkLogContinuity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkBoxReassembly
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkPairPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkProductDensity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkIntegrands
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternGiantSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedAverageNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AdaptivePivotCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOccurrenceRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FrequencyBulkSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexPrimeWeights
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PageRegularAverage

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimePageCRT.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem crtUnitPairEquiv_to_external {B : Type*} [Fintype B] (a : B → ℕ)
    (hc : Pairwise (fun i j => (a i).Coprime (a j)))
    (z : (ZMod (∏ i, a i))ˣ × (ZMod (∏ i, a i))ˣ) (i : B) :
    crtExternalPairEquiv a hc ((z.1 : ZMod (∏ i, a i)), z.2) i =
      ((crtUnitPairEquiv a hc z i).1.val, (crtUnitPairEquiv a hc z i).2) := by
  rcases z with ⟨x, y⟩
  simp only [crtExternalPairEquiv_apply, crtUnitPairEquiv_apply,
    crtUnitEquiv_apply, ZMod.prodEquivPi_apply]
  rfl


noncomputable def movingArithmeticPrimePageFactor {I : Type*}
    (r : ℕ) (q : I → ℕ) (P : Finset ℕ) (S : Finset I)
    (input : PublishedProgressionInput) (Q : ℕ) (x y : ℝ)
    (f : ∀ b, ZMod (movingArithmeticModuli r q P S b) ×
      (ZMod (movingArithmeticModuli r q P S b))ˣ → ℂ) :
    ∀ b, (ZMod (movingArithmeticModuli r q P S b))ˣ ×
      (ZMod (movingArithmeticModuli r q P S b))ˣ → ℂ
  | .inl u, z => f (.inl u) (z.1.val, z.2) *
      pageGiantWeight input Q r (show (ZMod r)ˣ from z.1).val.val x *
      pageGiantWeight input Q r (show (ZMod r)ˣ from z.2).val.val y
  | .inr b, z => f (.inr b) (z.1.val, z.2)

theorem movingArithmeticPrimePageFactor_product {I : Type*}
    (r : ℕ) (q : I → ℕ) (P : Finset ℕ) (S : Finset I)
    (input : PublishedProgressionInput) (Q : ℕ) (x y : ℝ)
    (f : ∀ b, ZMod (movingArithmeticModuli r q P S b) ×
      (ZMod (movingArithmeticModuli r q P S b))ˣ → ℂ)
    (v : ∀ b, (ZMod (movingArithmeticModuli r q P S b))ˣ ×
      (ZMod (movingArithmeticModuli r q P S b))ˣ) :
    (∏ b, movingArithmeticPrimePageFactor r q P S input Q x y f b (v b)) =
      (∏ b, f b ((v b).1.val, (v b).2)) *
        pageGiantWeight input Q r
          (show (ZMod r)ˣ from (v (.inl ())).1).val.val x *
        pageGiantWeight input Q r
          (show (ZMod r)ˣ from (v (.inl ())).2).val.val y := by
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, movingArithmeticPrimePageFactor]
  ring

section
variable {σ I : Type*} (q : I → ℕ) [∀ i, Fact (q i).Prime]
  (value : σ → ℕ) (outside : List ℕ)
  (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
  (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
  (g : ∀ i, ZMod (q i) → ℂ) (D : Bool → ∀ i, (ZMod (q i))ˣ)
  {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
  (R : ℤ) (r : ℕ) [NeZero r] (P : Finset ℕ) (S : Finset I)
  [∀ b, NeZero (movingArithmeticModuli r q P S b)]
  [NeZero (∏ b, movingArithmeticModuli r q P S b)]
  (hf : ∀ side, (T side).Frequencies (· ≠ 0))
  (hR : ∀ side, (T side).frequencyProduct ∣ R)
  (hfrequency : R ^ (n + 1) ∣ (r : ℤ))
  (hcover : ∀ side, ∀ o ∈ (T side).occurrences,
    ∀ i ∈ o.current.compensationSlots, value i ∈ P)
  (hc : Pairwise (fun b c => (movingArithmeticModuli r q P S b).Coprime
    (movingArithmeticModuli r q P S c)))
  (input : PublishedProgressionInput) (Q : ℕ)
  (hpage : pageAtModulus (∏ b, movingArithmeticModuli r q P S b) (selectedPageZero input Q) =
    pageAtModulus r (selectedPageZero input Q))

include hf hR hfrequency hcover hc hpage


theorem movingSeparatedPairResidueCoefficient_prime_page_average (x y : ℝ) :
    correctedPrimePairAverage input Q (∏ b, movingArithmeticModuli r q P S b)
      (movingSeparatedPairResidueCoefficient q value outside F E g D S T nodes R) x y =
    ∏ b, (Fintype.card ((ZMod (movingArithmeticModuli r q P S b))ˣ ×
      (ZMod (movingArithmeticModuli r q P S b))ˣ) : ℂ)⁻¹ *
      ∑ z, movingArithmeticPrimePageFactor r q P S input Q x y
        (movingArithmeticLocalFactor q value outside F E g D T nodes R r P S) b z := by
  let a := movingArithmeticModuli r q P S
  let e := crtUnitPairEquiv a hc
  let f := movingArithmeticLocalFactor q value outside F E g D T nodes R r P S
  let fP := movingArithmeticPrimePageFactor r q P S input Q x y f
  have hpageA : pageAtModulus (∏ b, a b) (selectedPageZero input Q) =
      pageAtModulus r (selectedPageZero input Q) := hpage
  have he (z : (ZMod (∏ b, a b))ˣ × (ZMod (∏ b, a b))ˣ) :
      movingSeparatedPairResidueCoefficient q value outside F E g D S T nodes R
          z.1.val.val z.2.val.val *
        pageGiantWeight input Q (∏ b, a b) z.1.val.val x *
        pageGiantWeight input Q (∏ b, a b) z.2.val.val y =
      ∏ b, fP b (e z b) := by
    have hp (i : Bool) (w : ℝ) :
        pageGiantWeight input Q (∏ b, a b) (if i then z.1.val.val else z.2.val.val) w =
        pageGiantWeight input Q r
          (if i then (e z (.inl ())).1.val.val else (e z (.inl ())).2.val.val) w := by
      have hcast := crtExternalPairEquiv_casts a hc (z.1.val, z.2) (.inl ())
      rw [crtUnitPairEquiv_to_external] at hcast
      have hm : Nat.ModEq r (if i then z.1.val.val else z.2.val.val)
          (if i then (e z (.inl ())).1.val.val else (e z (.inl ())).2.val.val) := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        cases i
        · change (z.2.val.val : ZMod r) = ((e z (.inl ())).2.val.val : ZMod r)
          calc
            _ = (show ZMod r from (e z (.inl ())).2.val) := congrArg Prod.snd hcast
            _ = _ := (ZMod.natCast_zmod_val (show ZMod r from (e z (.inl ())).2.val)).symm
        · change (z.1.val.val : ZMod r) = ((e z (.inl ())).1.val.val : ZMod r)
          calc
            _ = (show ZMod r from (e z (.inl ())).1.val) := congrArg Prod.fst hcast
            _ = _ := (ZMod.natCast_zmod_val (show ZMod r from (e z (.inl ())).1.val)).symm
      calc
        _ = pageGiantWeight input Q r (if i then z.1.val.val else z.2.val.val) w := by
          simp only [pageGiantWeight, hpageA]
        _ = _ := pageGiantWeight_modEq input Q r _ _ hm w
    have hleft := hp true x
    have hright := hp false y
    simp only [ite_true, Bool.false_eq_true, ite_false] at hleft hright
    rw [movingSeparatedPairResidueCoefficient_crt q value outside F E g D T nodes
      R r P S hf hR hfrequency hcover hc (z.1.val, z.2), hleft, hright]
    simp_rw [crtUnitPairEquiv_to_external]
    exact (movingArithmeticPrimePageFactor_product r q P S input Q x y f (e z)).symm
  unfold correctedPrimePairAverage
  have hsum : (∑ z : (ZMod (∏ b, a b))ˣ × (ZMod (∏ b, a b))ˣ,
      movingSeparatedPairResidueCoefficient q value outside F E g D S T nodes R
        z.1.val.val z.2.val.val *
        pageGiantWeight input Q (∏ b, a b) z.1.val.val x *
        pageGiantWeight input Q (∏ b, a b) z.2.val.val y) =
      ∑ z : (ZMod (∏ b, a b))ˣ × (ZMod (∏ b, a b))ˣ, ∏ b, fP b (e z b) :=
    Finset.sum_congr rfl (fun z _ => he z)
  rw [hsum, e.sum_comp (fun z => ∏ b, fP b (z b)), Fintype.card_congr e, Fintype.card_pi]
  rw [← Fintype.prod_sum]
  simp only [Nat.cast_prod, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rfl

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeFrequencyAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingFrequencyCorePrimeAverage {σ : Type*} (value : σ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (R : ℤ)
    (r : ℕ) [NeZero r] (input : PublishedProgressionInput) (Q : ℕ) (x y : ℝ) : ℂ :=
  (Fintype.card ((ZMod r)ˣ × (ZMod r)ˣ) : ℂ)⁻¹ *
    ∑ z : (ZMod r)ˣ × (ZMod r)ˣ,
      movingFrequencyCore value F E T R z.1.val.val z.2.val.val *
        (pageGiantWeight input Q r z.1.val.val x * pageGiantWeight input Q r z.2.val.val y)

noncomputable def movingFrequencyPrimeAverage {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (R : ℤ) (r : ℕ) [NeZero r] (input : PublishedProgressionInput) (Q : ℕ) (x y : ℝ) : ℂ :=
  correctedPrimePairAverage input Q r
    (fun a b => movingFrequencyPairFactor value outside F E T nodes R a b) x y

theorem movingFrequencyPrimeAverage_core {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (R : ℤ) (r : ℕ) [NeZero r] (input : PublishedProgressionInput) (Q : ℕ) (x y : ℝ) :
    movingFrequencyPrimeAverage value outside F E T nodes R r input Q x y =
      (if ∀ b, movingRegularOutsidePairwise value outside (T b) ∧
        (∀ f ∈ nodes b, f.guard.frequencyBounds) then (1 : ℂ) else 0) *
      movingFrequencyCorePrimeAverage value F E T R r input Q x y := by
  simp only [movingFrequencyPrimeAverage, correctedPrimePairAverage,
    movingFrequencyPairFactor_core, movingFrequencyCorePrimeAverage, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

section
variable {σ : Type*} (base : σ → ℕ) (tier : σ → ℕ) (S : Finset ℤ) (n m R : ℕ)
  [NeZero (R ^ (n - 1 + 2))] (t : FrequencyTree (S × S) n)
  (hS : ∀ s ∈ S, s ≠ 0) (hR : ∀ b (j : Fin (2 ^ n - 1)),
    (singleTreeNodeFrequencies S n (frequencyPairProjection S n b t) j.val).root.natAbs ∣ R)
  (slot : (TreeLeafIndex n × Fin m) ↪ σ)
  (small : Bool → TreeLeafTuple (List σ) n) (a : Bool → MovingSampleSlots σ n)
  (hslot : ∀ j, n ≤ tier (slot j))
  (hsmall : ∀ b i, i ∈ flattenMovingSlots n (small b) → i ∉ Set.range slot)
  (ha : ∀ b, (a b).Levels tier)
  (hbase : ∀ i ∉ Set.range slot, IsCoprime (base i : ℤ) (R : ℤ))
  (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
  (E : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℤ → ℤ → ℝ)
  (N : ℕ) (D : ℝ) (hD : 0 ≤ D) (hN : ∀ s ∈ S, s.natAbs ≤ N)
  (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D)
  (hm : 0 < m)

include hslot hsmall ha hbase hS hR hD hN hdiv hm in

theorem frequencyModelBulkPrime_mean_le (input : PublishedProgressionInput)
    (Q : ℕ) (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    let T := fun b => buildMovingSlotData n
      (frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t))
      (small b) (bulkSlotLeaves n m slot) (a b)
    (Fintype.card (TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ) : ℝ)⁻¹ *
        (∑ z : TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ,
          ‖movingFrequencyCorePrimeAverage (Function.extend slot (fun j => (z j).val.val) base)
            F E T R (R ^ (n - 1 + 2)) input Q X Y‖) ≤
      4 * ((‖movingDataWeight (F false) (E false) (T false)‖ *
        ‖movingDataWeight (F true) (E true) (T true)‖) *
      ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod) := by
  intro T
  have h := uniform_average_norm_average_mul_le
    (A := TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ)
    (B := (ZMod (R ^ (n - 1 + 2)))ˣ × (ZMod (R ^ (n - 1 + 2)))ˣ)
    (fun z (xy : (ZMod (R ^ (n - 1 + 2)))ˣ × (ZMod (R ^ (n - 1 + 2)))ˣ) =>
      movingFrequencyCore (Function.extend slot (fun j => (z j).val.val) base) F E T R
        xy.1.val.val xy.2.val.val)
    (fun xy => pageGiantWeight input Q (R ^ (n - 1 + 2)) xy.1.val.val X *
      pageGiantWeight input Q (R ^ (n - 1 + 2)) xy.2.val.val Y)
    4 ((‖movingDataWeight (F false) (E false) (T false)‖ *
      ‖movingDataWeight (F true) (E true) (T true)‖) *
      ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod) (by norm_num)
    (fun xy => by
      rw [norm_mul]
      exact (mul_le_mul
        (pageGiantWeight_norm_le_two input Q (R ^ (n - 1 + 2)) _ X hX)
        (pageGiantWeight_norm_le_two input Q (R ^ (n - 1 + 2)) _ Y hY)
        (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
    (fun xy => frequencyModelBulkCore_mean_le base tier S n m R t hS hR slot small a
      hslot hsmall ha hbase F E N D hD hN hdiv hm xy.1.val.val xy.2.val.val)
  simpa only [movingFrequencyCorePrimeAverage] using h

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingCompensationSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingRegularOutsidePairwise_root {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (h : movingRegularOutsidePairwise value outside T) :
    (T.regularSlots.map value).Pairwise Nat.Coprime := by
  have hr : (T.regularSlots.map value ++ outside).Pairwise Nat.Coprime := by
    cases T with
    | leaf => exact h
    | node => exact h.1
  exact (List.pairwise_append.mp hr).1

theorem movingFullOutsidePairwise_regular {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ)
    (h : movingFullOutsidePairwise value outside T XL XR) :
    movingRegularOutsidePairwise value outside T := by
  induction T generalizing XL XR with
  | leaf s regular =>
    exact h.tail.tail
  | node s CL CR U left right ihL ihR =>
    exact ⟨h.1.tail.tail, ihL _ _ h.2.1, ihR _ _ h.2.2⟩

theorem MovingSlotData.compensationDistinct_of_regularSupport {σ : Type*}
    (value : σ → ℕ) (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hc : T.RegularCoherent) (h : movingRegularOutsidePairwise value outside T) :
    T.CompensationDistinct value := by
  induction T with
  | leaf => trivial
  | node s CL CR U left right ihL ihR =>
    have hp := movingRegularOutsidePairwise_root value outside left h.2.1
    have hperm := (hc.1.map value).pairwise_iff (R := Nat.Coprime) (fun h => h.symm)
    have hu : ((U ++ CL).map value).Pairwise Nat.Coprime := hperm.mp hp
    rw [List.map_append] at hu
    exact ⟨(List.pairwise_append.mp hu).1, ihL hc.2.2.1 h.2.1,
      ihR hc.2.2.2 h.2.2⟩

theorem movingSupportedWeight_zero_of_compensation_collision {σ : Type*}
    (value : σ → ℕ) (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hc : T.RegularCoherent) (hbad : ¬ T.CompensationDistinct value)
    (XL XR : ℕ) (z : ℂ) : movingSupportedWeight value outside T XL XR z = 0 := by
  apply ite_eq_right
  intro h
  exact hbad (T.compensationDistinct_of_regularSupport value outside hc
    (movingFullOutsidePairwise_regular value outside T XL XR h.1))

theorem movingFrequencyPrimeAverage_zero_of_compensation_collision {σ : Type*}
    (value : σ → ℕ) (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (R : ℤ) (r : ℕ) [NeZero r] (input : PublishedProgressionInput) (Q : ℕ) (x y : ℝ)
    (hc : ∀ b, (T b).RegularCoherent)
    (hbad : ¬ ∀ b, (T b).CompensationDistinct value) :
    movingFrequencyPrimeAverage value outside F E T nodes R r input Q x y = 0 := by
  rw [movingFrequencyPrimeAverage_core]
  have hn : ¬ ∀ b, movingRegularOutsidePairwise value outside (T b) ∧
      (∀ f ∈ nodes b, f.guard.frequencyBounds) := by
    intro h
    exact hbad (fun b => (T b).compensationDistinct_of_regularSupport value outside
      (hc b) (h b).1)
  rw [ite_eq_right hn, zero_mul]

theorem MovingSlotData.compensationPrimeData_of_units {σ : Type*}
    (value : σ → ℕ) (hprime : ∀ i, (value i).Prime) {n : ℕ} (T : MovingSlotData σ n)
    (hu : ∀ i, T.Frequencies (fun s => IsCoprime s (value i : ℤ)))
    (hd : T.CompensationDistinct value) : T.CompensationPrimeData value := by
  induction T with
  | leaf => trivial
  | node s CL CR U left right ihL ihR =>
    refine ⟨?_, hd.1, ?_, ihL (fun i => (hu i).2.1) hd.2.1,
      ihR (fun i => (hu i).2.2) hd.2.2⟩
    · intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact hprime i
    · intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      apply (hprime i).coprime_iff_not_dvd.mp
      have h := (hu i).1
      change IsCoprime s (value i : ℤ) at h
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] at h
      exact Nat.coprime_comm.mp h

theorem movingSeparatedResidueCoefficient_zero_of_compensation_collision {σ I : Type*}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : MovingSlotData σ n) (nodes : List MovingFormulaNode) (R x y : ℤ)
    (hc : T.RegularCoherent) (hbad : ¬ T.CompensationDistinct value) :
    movingSeparatedResidueCoefficient q value outside F E g D S T nodes R x y = 0 := by
  apply ite_eq_right
  intro h
  exact hbad (T.compensationDistinct_of_regularSupport value outside hc h.1)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternArithmeticData.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingPatternFinBulkData_regular_coherent {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m)) (pattern : Bool × MovingSampleIndex n → C)
    (b : Bool) : (movingPatternFinBulkData e n m t small slot perm pattern b).RegularCoherent := by
  rw [movingPatternFinBulkData_build]
  exact buildMovingSlotData_regular_coherent _ _ _ _ _


theorem movingPatternFinBulkData_internal_cover {A B C : Type*} [Fintype C] {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (hB : ∀ j, n ≤ tierB j) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (value : A → ℕ) (x : Fin (N + 1) → A) :
    ∀ b, ∀ o ∈ (movingPatternFinBulkData e n m t small slot perm pattern b).occurrences,
      ∀ i ∈ o.current.compensationSlots,
        value (x i) ∈ Finset.univ.image (fun c : C => value (x (e.symm (.inr c)))) := by
  intro b o ho i hi
  let tier := (Sum.elim tierB tierC) ∘ e
  let T := movingPatternFinBulkData e n m t small slot perm pattern b
  have hlevels : T.Levels tier :=
    movingPatternFinBulkData_levels e tierB tierC n m t small slot perm pattern hB htier b
  have hlt := T.occurrence_compensation_level tier hlevels o ho i hi
  have hbound := (T.occurrence_bounds tier hlevels o ho).2.1
  have hiN : tier i < n := lt_of_lt_of_le hlt (by omega)
  cases he : e i with
  | inl j =>
    have hj := hB j
    simp only [tier, Function.comp_apply, he, Sum.elim_inl] at hiN
    omega
  | inr c =>
    apply Finset.mem_image.mpr
    refine ⟨c, Finset.mem_univ _, ?_⟩
    have hh := e.symm_apply_apply i
    rw [he] at hh
    rw [hh]


theorem movingPatternFinBulkData_regular_product {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (pattern : Bool × MovingSampleIndex n → C) (value : Fin (N + 1) → ℕ) (b : Bool) :
    MovingSlotReversal.naturalProduct value
      (movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern b).regularSlots =
    MovingSlotReversal.naturalProduct value
      (flattenMovingSlots n (movingPatternFiniteSmall e n small) ++
        flattenMovingSlots n (bulkSlotLeaves n m (movingPatternBulkEmbedding e slot))) := by
  rw [movingPatternFinBulkData_build]
  have hp := buildMovingSlotData_regular_perm n (t b)
    (movingPatternFiniteSmall e n small)
    (bulkSlotLeaves n m (movingPatternBulkEmbedding e slot))
    (movingPatternFiniteSamples e n pattern b)
  have he : (if b then bulkSlotLeaves n m (movingPatternBulkEmbedding e slot ∘ (Equiv.refl _).symm)
      else bulkSlotLeaves n m (movingPatternBulkEmbedding e slot)) =
      bulkSlotLeaves n m (movingPatternBulkEmbedding e slot) := by cases b <;> rfl
  rw [he]
  exact (hp.map value).prod_eq

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternPermutedProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem bulkSlotLeaves_perm_matching {σ : Type*} (n m : ℕ)
    (slot : (TreeLeafIndex n × Fin m) ↪ σ)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m)) :
    (flattenMovingSlots n (bulkSlotLeaves n m (slot ∘ perm.symm))).Perm
      (flattenMovingSlots n (bulkSlotLeaves n m slot)) := by
  apply (List.perm_ext_iff_of_nodup
    (bulkSlotLeaves_nodup n m _ (slot.injective.comp perm.symm.injective))
    (bulkSlotLeaves_nodup n m slot slot.injective)).mpr
  intro i
  rw [mem_flatten_bulkSlotLeaves, mem_flatten_bulkSlotLeaves]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨perm.symm j, hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨perm j, ?_⟩
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hj


theorem movingPatternFinBulkData_regular_product_permuted {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C) (value : Fin (N + 1) → ℕ) (b : Bool) :
    MovingSlotReversal.naturalProduct value
      (movingPatternFinBulkData e n m t (fun _ => small) slot perm pattern b).regularSlots =
    MovingSlotReversal.naturalProduct value
      (flattenMovingSlots n (movingPatternFiniteSmall e n small) ++
        flattenMovingSlots n (bulkSlotLeaves n m (movingPatternBulkEmbedding e slot))) := by
  rw [movingPatternFinBulkData_build]
  let bulk := if b then bulkSlotLeaves n m (movingPatternBulkEmbedding e slot ∘ perm.symm)
    else bulkSlotLeaves n m (movingPatternBulkEmbedding e slot)
  have hp := buildMovingSlotData_regular_perm n (t b)
    (movingPatternFiniteSmall e n small) bulk (movingPatternFiniteSamples e n pattern b)
  have hb : (flattenMovingSlots n bulk).Perm
      (flattenMovingSlots n (bulkSlotLeaves n m (movingPatternBulkEmbedding e slot))) := by
    cases b
    · exact List.Perm.refl _
    · exact bulkSlotLeaves_perm_matching n m (movingPatternBulkEmbedding e slot) perm
  exact ((hp.trans ((List.Perm.refl _).append hb)).map value).prod_eq

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkPrimeCellMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

noncomputable def bulkConstant {σ : Type*} (c : ℂ) : BulkIntegrand σ where
  toFun _ := c
  measurable := measurable_const
  bounded := ⟨‖c‖, norm_nonneg _, fun _ => le_rfl⟩

theorem bulkConstant_average_one {σ : Type*} [Fintype σ]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (i : σ) (x : σ → ℝ) :
    (bulkConstant (σ := σ) 1).average μ i x = (μ.real Set.univ : ℂ) := by
  change (∫ _t : ℝ, (1 : ℂ) ∂μ) = _
  simp only [integral_const, Complex.real_smul, mul_one]

theorem primeLogCell_page_mass_error (P : PublishedProgressionInput)
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1) :
    |(primeLogCellMeasure q a u v).real Set.univ -
      (primeGiantMeasure P Q q a u v).real Set.univ| ≤ bulkPrimeErrorFactor P Q u := by
  rw [primeLogCellMeasure_mass, sum_primeLogCellSet_reciprocal,
    primeGiantMeasure, intervalDensityMeasure_mass u v _
      (selectedPrimeLogDensity_integrable P Q q a u v (by linarith))
      (selectedPrimeLogDensity_nonneg P Q q a u v (by linarith))]
  have h := P.uniform_log_interval hQ hq hqQ ha hu huv hshort
  exact h.trans (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * Real.exp (-u)))


theorem PublishedProgressionInput.bulk_cell_page_mass_le_two
    (P : PublishedProgressionInput) {C : Type*} [Fintype C]
    (Q : ℕ) (hQ : 2 ≤ Q) (q a : C → ℕ) (u v : C → ℝ)
    (hq : ∀ c, 1 ≤ q c) (hqQ : ∀ c, q c ≤ Q) (ha : ∀ c, (a c).Coprime (q c))
    (hu : ∀ c, 1 ≤ u c) (huv : ∀ c, u c ≤ v c) (hshort : ∀ c, v c ≤ u c + 1)
    (Z : ℝ) (hZ : 0 ≤ Z)
    (hmass : (bulkCellMixture Z (fun c => primeLogCellMeasure (q c) (a c) (u c) (v c))).real Set.univ ≤ 1)
    (herror : Z * ∑ c, bulkPrimeErrorFactor P Q (u c) ≤ 1) :
    (bulkCellMixture Z (fun c => primeGiantMeasure P Q (q c) (a c) (u c) (v c))).real Set.univ ≤ 2 := by
  let μ := fun c => primeLogCellMeasure (q c) (a c) (u c) (v c)
  let ν := fun c => primeGiantMeasure P Q (q c) (a c) (u c) (v c)
  let _ : ∀ c, IsFiniteMeasure (ν c) := fun c =>
    finite_primeGiantMeasure P Q (q c) (a c) (u c) (v c) (by linarith [hu c])
  have hc (c : C) (x : Unit → ℝ) :
      ‖(bulkConstant (σ := Unit) 1).average (μ c) () x -
        (bulkConstant (σ := Unit) 1).average (ν c) () x‖ ≤ bulkPrimeErrorFactor P Q (u c) := by
    rw [bulkConstant_average_one, bulkConstant_average_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact primeLogCell_page_mass_error P hQ (hq c) (hqQ c) (ha c) (u c) (v c) (hu c) (huv c) (hshort c)
  have h := (bulkConstant (σ := Unit) 1).cellMixture_comparison Z hZ μ ν ()
    (fun c => bulkPrimeErrorFactor P Q (u c)) hc (fun _ => 0)
  rw [bulkConstant_average_one, bulkConstant_average_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  have hh := (abs_le.mp (h.trans herror)).1
  change (bulkCellMixture Z μ).real Set.univ ≤ 1 at hmass
  change (bulkCellMixture Z ν).real Set.univ ≤ 2
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkPageProductIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem bulk_page_product_integral {J : Type*} [Fintype J]
    (P : PublishedProgressionInput) (Q : ℕ) (q a : J → ℕ) (u v : J → ℝ)
    (hu : ∀ j, 0 < u j) (f : (J → ℝ) → ℂ) :
    (∫ x, f x ∂Measure.pi (fun j => primeGiantMeasure P Q (q j) (a j) (u j) (v j))) =
      ∫ x, f x * ∏ j, (selectedPrimeLogDensity P Q (q j) (a j) (x j) : ℂ)
        ∂Measure.pi (fun j => volume.restrict (Set.Ioc (u j) (v j))) := by
  let μ : J → Measure ℝ := fun j => volume.restrict (Set.Ioc (u j) (v j))
  let ρ : J → ℝ → ℝ := fun j x => max (selectedPrimeLogDensity P Q (q j) (a j) x) 0
  have hρ (j : J) : Measurable (ρ j) := (measurable_selectedPrimeLogDensity P Q (q j) (a j)).max measurable_const
  have hi (j : J) : Integrable (ρ j) (μ j) := by
    have hb : Integrable (selectedPrimeLogDensity P Q (q j) (a j)) (μ j) :=
      selectedPrimeLogDensity_integrable P Q (q j) (a j) (u j) (v j) (hu j)
    apply hb.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (max_eq_left (selectedPrimeLogDensity_nonneg P Q (q j) (a j)
      (u j) (v j) (hu j).le x hx)).symm
  have hpos (j : J) (x : ℝ) : 0 ≤ ρ j x := le_max_right _ _
  have he (j : J) : (μ j).withDensity (fun x => ENNReal.ofReal (ρ j x)) =
      primeGiantMeasure P Q (q j) (a j) (u j) (v j) := by
    unfold primeGiantMeasure intervalDensityMeasure
    congr 1
    funext x
    dsimp only [ρ]
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]
    exact max_eq_left bot_le
  have h := bulk_integral_product_density μ ρ hρ hi hpos f
  simp only [he] at h
  refine h.trans (integral_congr_ae ?_)
  have hm : ∀ᵐ x ∂Measure.pi μ, ∀ j, x j ∈ Set.Ioc (u j) (v j) :=
    Filter.eventually_all.mpr (fun j =>
      (Measure.tendsto_eval_ae_ae (μ := μ) (i := j)).eventually (ae_restrict_mem measurableSet_Ioc))
  filter_upwards [hm] with x hx
  congr 1
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  exact max_eq_left (selectedPrimeLogDensity_nonneg P Q (q j) (a j) (u j) (v j)
    (hu j).le (x j) (hx j))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkResidueIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem BulkIntegrand.page_density_integrable {J : Type*} [Fintype J]
    (f : BulkIntegrand J) (P : PublishedProgressionInput) (Q : ℕ)
    (q a : J → ℕ) (u v : J → ℝ) (hu : ∀ j, 0 < u j) :
    Integrable (fun x => f x * ∏ j, (selectedPrimeLogDensity P Q (q j) (a j) (x j) : ℂ))
      (Measure.pi (fun j => volume.restrict (Set.Ioc (u j) (v j)))) := by
  have hp : Integrable (fun x : J → ℝ => ∏ j, (selectedPrimeLogDensity P Q (q j) (a j) (x j) : ℂ))
      (Measure.pi (fun j => volume.restrict (Set.Ioc (u j) (v j)))) := by
    exact Integrable.fintype_prod (f := fun j x =>
      (selectedPrimeLogDensity P Q (q j) (a j) x : ℂ))
      (fun j => (selectedPrimeLogDensity_integrable P Q (q j) (a j) (u j) (v j) (hu j)).ofReal)
  obtain ⟨C, _, hC⟩ := f.bounded
  exact hp.bdd_mul f.measurable.aestronglyMeasurable (Filter.Eventually.of_forall hC)


theorem bulk_page_residue_integral {J Z : Type*} [Fintype J] [Fintype Z]
    (P : PublishedProgressionInput) (Q : ℕ) (q : J → ℕ) (a : Z → J → ℕ)
    (u v : J → ℝ) (hu : ∀ j, 0 < u j) (f : Z → BulkIntegrand J) :
    (∑ z, ∫ x, f z x ∂Measure.pi (fun j => primeGiantMeasure P Q (q j) (a z j) (u j) (v j))) =
      ∫ x, ∑ z, f z x * ∏ j, (selectedPrimeLogDensity P Q (q j) (a z j) (x j) : ℂ)
        ∂Measure.pi (fun j => volume.restrict (Set.Ioc (u j) (v j))) := by
  simp_rw [bulk_page_product_integral P Q q _ u v hu]
  exact (integral_finsetSum _ (fun z _ => (f z).page_density_integrable P Q q (a z) u v hu)).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkSignedIntegralBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem bulk_frequency_page_mean_le {J : Type*} [Fintype J]
    (P : PublishedProgressionInput) (Q r : ℕ) [NeZero r]
    (y : J → ℝ) (hy : ∀ j, 0 ≤ y j) (F : (J → (ZMod r)ˣ) → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hF : ∀ a, ‖F a‖ ≤ C) :
    ‖bulkFrequencyPageMean P Q r y F‖ ≤ C * 2 ^ Fintype.card J := by
  have hc : (Fintype.card (J → (ZMod r)ˣ) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold bulkFrequencyPageMean
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card (J → (ZMod r)ˣ) : ℝ)⁻¹ * ∑ _a : J → (ZMod r)ˣ, C * 2 ^ Fintype.card J := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul, norm_prod]
      apply mul_le_mul (hF a) _ (Finset.prod_nonneg fun j _ => norm_nonneg _) hC
      calc
        _ ≤ ∏ _j : J, (2 : ℝ) := Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
          (fun j _ => pageGiantWeight_norm_le_two P Q r (a j).val.val (y j) (hy j))
        _ = _ := by simp only [Finset.prod_const, Finset.card_univ]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

theorem bulk_signed_integral_bound {I J : Type*} [Fintype I] [Fintype J]
    (r : ℕ) [NeZero r] (p : I → ℕ) [∀ i, NeZero (p i)]
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (P : PublishedProgressionInput) (Q : ℕ)
    (hpage : pageAtModulus (∏ i, bulkResidueModuli r p i) (selectedPageZero P Q) =
      pageAtModulus r (selectedPageZero P Q))
    (u v : J → ℝ) (hu : ∀ j, 0 < u j)
    (F : (J → ℝ) → (J → (ZMod r)ˣ) → ℂ)
    (G : ∀ i, (J → (ZMod (p i))ˣ) → ℂ) (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hF : ∀ y, (∀ j, y j ∈ Set.Ioc (u j) (v j)) → ∀ a, ‖F y a‖ ≤ C)
    (hlocal : ∀ i, ‖(Fintype.card (J → (ZMod (p i))ˣ) : ℂ)⁻¹ * ∑ z, G i z‖ ≤ δ)
    (f : (J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ) → BulkIntegrand J)
    (hf : ∀ z y, f z y = F y (bulkResidueEquiv r p hc z).1 *
      ∏ i, G i ((bulkResidueEquiv r p hc z).2 i)) :
    ‖∑ z, ∫ y, f z y ∂Measure.pi (fun j =>
      primeGiantMeasure P Q (∏ i, bulkResidueModuli r p i) (z j).val.val (u j) (v j))‖ ≤
      (C * 2 ^ Fintype.card J) * δ ^ Fintype.card I *
        ∏ j, ∫ x in Set.Ioc (u j) (v j), (x : ℝ)⁻¹ := by
  let μ : J → Measure ℝ := fun j => volume.restrict (Set.Ioc (u j) (v j))
  have hi (j : J) : Integrable (fun x : ℝ => x⁻¹) (μ j) := by
    have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc (u j) (v j)) :=
      continuousOn_inv₀.mono (fun x hx => ne_of_gt (lt_of_lt_of_le (hu j) hx.1))
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hp : Integrable (fun y : J → ℝ => ∏ j, (y j)⁻¹) (Measure.pi μ) :=
    Integrable.fintype_prod hi
  rw [bulk_page_residue_integral P Q (fun _ => ∏ i, bulkResidueModuli r p i)
    (fun z j => (z j).val.val) u v hu f]
  have hb : ∀ᵐ y ∂Measure.pi μ,
      ‖∑ z, f z y * ∏ j, (selectedPrimeLogDensity P Q (∏ i, bulkResidueModuli r p i)
        (z j).val.val (y j) : ℂ)‖ ≤
      ((C * 2 ^ Fintype.card J) * δ ^ Fintype.card I) * ∏ j, (y j)⁻¹ := by
    have hm : ∀ᵐ y ∂Measure.pi μ, ∀ j, y j ∈ Set.Ioc (u j) (v j) :=
      Filter.eventually_all.mpr (fun j =>
        (Measure.tendsto_eval_ae_ae (μ := μ) (i := j)).eventually (ae_restrict_mem measurableSet_Ioc))
    filter_upwards [hm] with y hy
    have hny (j : J) : 0 < y j := (hu j).trans (hy j).1
    simp_rw [hf]
    have hb := bulk_prime_density_norm r p hc P Q hpage y (F y) G δ hlocal
    have hw := bulk_frequency_page_mean_le P Q r y (fun j => (hny j).le) (F y) C hC (hF y hy)
    have he (j : J) : ‖(y j : ℂ)⁻¹‖ = (y j)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hny j).le]
    simp_rw [he] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw (pow_nonneg hδ _))
      (Finset.prod_nonneg fun j _ => inv_nonneg.mpr (hny j).le))
  have hn := norm_integral_le_of_norm_le
    (hp.const_mul ((C * 2 ^ Fintype.card J) * δ ^ Fintype.card I)) hb
  simpa only [integral_const_mul, integral_fintype_prod_eq_prod] using hn

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkPrimeAtoms.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

noncomputable def primeCellAtomWeight (q a : ℕ) (u v : ℝ) (p : ℕ) : ℝ :=
  if p ∈ primeLogCellSet q a u v then (p : ℝ)⁻¹ else 0

theorem primeCellAtomWeight_nonneg (q a : ℕ) (u v : ℝ) (p : ℕ) :
    0 ≤ primeCellAtomWeight q a u v p := by
  unfold primeCellAtomWeight
  split_ifs <;> positivity

theorem primeLogCellMeasure_ambient (P : Finset ℕ) (q a : ℕ) (u v : ℝ)
    (hP : primeLogCellSet q a u v ⊆ P) :
    primeLogCellMeasure q a u v =
      ∑ p : P, ENNReal.ofReal (primeCellAtomWeight q a u v p) • Measure.dirac (Real.log (p : ℕ)) := by
  have hs : P.filter (fun p => p ∈ primeLogCellSet q a u v) = primeLogCellSet q a u v := by
    ext p
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨hP h, h⟩⟩
  rw [Finset.sum_coe_sort P (fun p => ENNReal.ofReal (primeCellAtomWeight q a u v p) •
    Measure.dirac (Real.log p))]
  unfold primeLogCellMeasure
  rw [← hs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p ∈ primeLogCellSet q a u v <;> simp [primeCellAtomWeight, hp]


theorem BulkIntegrand.integral_prime_cell_product {J : Type*} [Fintype J]
    (f : BulkIntegrand J) (P : Finset ℕ) (q a : J → ℕ) (u v : J → ℝ)
    (hP : ∀ j, primeLogCellSet (q j) (a j) (u j) (v j) ⊆ P) :
    (∫ y, f y ∂Measure.pi (fun j => primeLogCellMeasure (q j) (a j) (u j) (v j))) =
      ∑ x : J → P, ((∏ j, primeCellAtomWeight (q j) (a j) (u j) (v j) (x j) : ℝ) : ℂ) *
        f (fun j => Real.log (x j : ℕ)) := by
  simp_rw [primeLogCellMeasure_ambient P _ _ _ _ (hP _)]
  exact f.integral_atomic_product _ _ (fun j x => primeCellAtomWeight_nonneg _ _ _ _ x)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternUniformBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingPattern_class_card_le {C : Type*} [Fintype C] (n : ℕ)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) :
    Fintype.card C ≤ 4 * n * 2 ^ n := by
  have hinj : Function.Injective (fun c => (rep c).val) := by
    intro c d h
    have hh := congrArg pattern h
    simpa only [(rep c).property, (rep d).property] using hh
  simpa only [card_movingSamplePairIndex] using Fintype.card_le_of_injective _ hinj


theorem movingPattern_loss_le (n r : ℕ) (hr : r ≤ 4 * n * 2 ^ n)
    (E : ℝ) (hE : 0 ≤ E) :
    (2 : ℝ) ^ r * E ^ (4 * n * 2 ^ n - r) ≤
      (max 2 E) ^ (4 * n * 2 ^ n) := by
  have hK : 0 ≤ max (2 : ℝ) E := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)
  calc
    _ ≤ (max 2 E) ^ r * (max 2 E) ^ (4 * n * 2 ^ n - r) :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) r)
        (pow_le_pow_left₀ hE (le_max_right _ _) _) (by positivity) (pow_nonneg hK _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hr]

theorem movingPattern_quotient_card_le (n : ℕ)
    (s : Setoid (Bool × MovingSampleIndex n)) :
    Fintype.card (Quotient s) ≤ 4 * n * 2 ^ n := by
  have h := Fintype.card_le_of_surjective
    (Quotient.mk'' : Bool × MovingSampleIndex n → Quotient s) Quotient.mk''_surjective
  simpa only [card_movingSamplePairIndex] using h


theorem movingPattern_error_sum_le (n : ℕ) (E D : ℝ) (hE : 0 ≤ E) (hD : 0 ≤ D) :
    letI := sampleSetoidFintype (Bool × MovingSampleIndex n)
    ∀ R : Setoid (Bool × MovingSampleIndex n) → ℂ,
      (∀ s, ‖R s‖ ≤ D * ((2 : ℝ) ^ Fintype.card (Quotient s) *
        E ^ (4 * n * 2 ^ n - Fintype.card (Quotient s)))) →
      ‖∑ s, R s‖ ≤ (2 : ℝ) ^ ((4 * n * 2 ^ n) ^ 2) *
        (D * (max 2 E) ^ (4 * n * 2 ^ n)) := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  intro R hR
  have hp := movingSamplePair_pattern_count n
  dsimp only at hp
  have hcard : (Fintype.card (Setoid (Bool × MovingSampleIndex n)) : ℝ) ≤
      (2 : ℝ) ^ ((4 * n * 2 ^ n) ^ 2) := by exact_mod_cast hp
  calc
    ‖∑ s, R s‖ ≤ ∑ s, ‖R s‖ := norm_sum_le _ _
    _ ≤ ∑ _s : Setoid (Bool × MovingSampleIndex n), D * (max 2 E) ^ (4 * n * 2 ^ n) := by
      apply Finset.sum_le_sum
      intro s _
      exact (hR s).trans (mul_le_mul_of_nonneg_left
        (movingPattern_loss_le n _ (movingPattern_quotient_card_le n s) E hE) hD)
    _ = (Fintype.card (Setoid (Bool × MovingSampleIndex n)) : ℝ) *
        (D * (max 2 E) ^ (4 * n * 2 ^ n)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternFlagBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingPattern_flagged_weight_bound {A B C : Type*} [Fintype B] [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ) (prime : A → ℕ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) (E : ℝ)
    (hprime : ∀ a, (prime a).Prime) (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (G : (Fin (N + 1) → A) → ℂ) (D : ℝ) (hD : 0 ≤ D) (hG : ∀ x, ‖G x‖ ≤ D)
    (x : Fin (N + 1) → A) :
    ‖movingOriginalPatternWeight e μ ν prime n pattern G x *
        movingPatternFlagProduct e prime n t small bulk pattern rep x‖ ≤
      (D * ((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C))) *
        productPrior (fun i => Sum.elim ν
          (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x := by
  have h := movingPattern_fin_prior_bound e μ ν prime n pattern rep E hprime hμ hν hbound
    (movingPatternInjectionGuard e G) D hD (movingPatternInjectionGuard_norm e G D hD hG) x
  change ‖movingOriginalPatternWeight e μ ν prime n pattern G x‖ *
    (∏ c, internalLineScalar true (prime (x (e.symm (.inr c))))) ≤ _ at h
  apply le_trans _ h
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold movingPatternFlagProduct
  rw [norm_prod]
  apply Finset.prod_le_prod₀
  · intro c _
    exact norm_nonneg _
  · intro c _
    rw [Complex.norm_real, Real.norm_of_nonneg (internalLineFlagWeight_nonneg _ _ _)]
    exact internalLineFlagWeight_le_scalar _ _ _


theorem movingPattern_flagged_mean_bound {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ) (prime : A → ℕ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) (E : ℝ)
    (hprime : ∀ a, (prime a).Prime) (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hmass : ∀ j, ∑ a, μ j a = 1) (hnmass : ∀ j, ∑ a, ν j a = 1)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (G : (Fin (N + 1) → A) → ℂ) (D : ℝ) (hD : 0 ≤ D) (hG : ∀ x, ‖G x‖ ≤ D) :
    ‖∑ x, movingOriginalPatternWeight e μ ν prime n pattern G x *
        movingPatternFlagProduct e prime n t small bulk pattern rep x‖ ≤
      D * ((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)) := by
  let law := fun i : Fin (N + 1) =>
    Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)
  have hlaw (i) : ∑ a, law i a = 1 := by
    dsimp only [law]
    cases e i with
    | inl b => exact hnmass b
    | inr c => exact hmass _
  calc
    _ ≤ ∑ x, (D * ((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C))) *
        productPrior law x := norm_sum_le_of_le _ (fun x _ =>
      movingPattern_flagged_weight_bound e μ ν prime n t small bulk pattern rep E
        hprime hμ hν hbound G D hD hG x)
    _ = _ := by rw [← Finset.mul_sum, productPrior_mass law hlaw, mul_one]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSamplePrimeExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem complexPrimeInterval_sum {I : Type*} (q a : ℕ) (u v : ℝ)
    (S : Finset I) (F : I → ℝ → ℂ) :
    complexPrimeInterval q a u v (fun x => ∑ i ∈ S, F i x) =
      ∑ i ∈ S, complexPrimeInterval q a u v (F i) := by
  unfold complexPrimeInterval
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p.Prime ∧ Nat.ModEq q p a
  · simp [h]
  · simp [h]

theorem complexPrimeInterval_const_mul (q a : ℕ) (u v : ℝ) (c : ℂ) (F : ℝ → ℂ) :
    complexPrimeInterval q a u v (fun x => c * F x) =
      c * complexPrimeInterval q a u v F := by
  unfold complexPrimeInterval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp only [mul_assoc, mul_zero]

theorem complexPrimePair_sum {I : Type*} (u v r s : ℝ)
    (S : Finset I) (F : I → ℝ → ℝ → ℂ) :
    complexPrimeInterval 1 0 r s (fun y =>
      complexPrimeInterval 1 0 u v (fun x => ∑ i ∈ S, F i x y)) =
    ∑ i ∈ S, complexPrimeInterval 1 0 r s (fun y =>
      complexPrimeInterval 1 0 u v (fun x => F i x y)) := by
  simp_rw [complexPrimeInterval_sum]

theorem complexPrimePair_const_mul (u v r s : ℝ) (c : ℂ) (F : ℝ → ℝ → ℂ) :
    complexPrimeInterval 1 0 r s (fun y =>
      complexPrimeInterval 1 0 u v (fun x => c * F x y)) =
    c * complexPrimeInterval 1 0 r s (fun y =>
      complexPrimeInterval 1 0 u v (fun x => F x y)) := by
  simp_rw [complexPrimeInterval_const_mul]


theorem movingCompensatedAverage_prime_pair_patterns {A : Type*} [Fintype A]
    (μ : ℕ → A → ℝ) (value : A → ℕ) (n : ℕ)
    (H K : ℝ → ℝ → MovingSampleSlots A n → ℂ) (u v r s : ℝ) :
    letI := sampleSetoidFintype (Bool × MovingSampleIndex n)
    complexPrimeInterval 1 0 r s (fun y => complexPrimeInterval 1 0 u v (fun x =>
      movingCompensatedAverage μ value n (H x y) *
        star (movingCompensatedAverage μ value n (K x y)))) =
    ∑ eqp : Setoid (Bool × MovingSampleIndex n),
      ∑ z : {z : Quotient eqp → A // Function.Injective z},
        let a := (movingSamplePairCoordinates A n).symm (fun i => z.val (Quotient.mk'' i))
        (internalPatternWeight (fun i => Quotient.mk'' i)
          (fun i => μ (movingSampleTier i.2)) value z.val : ℂ) *
          complexPrimeInterval 1 0 r s (fun y => complexPrimeInterval 1 0 u v (fun x =>
            H x y a.1 * star (K x y a.2))) := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  simp_rw [movingCompensatedAverage_pair_patterns, complexPrimeInterval_sum]
  apply Finset.sum_congr rfl
  intro eqp _
  apply Finset.sum_congr rfl
  intro z _
  simp_rw [mul_assoc, complexPrimeInterval_const_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalPrimeExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingOriginalSampleAverage_compensated {σ I : Type*} [Fintype σ]
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (μ : ℕ → σ → ℝ) (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n) (XL XR : ℕ) :
    movingOriginalSampleAverage q value outside μ childBound pivotBound F g Dq S ψ X lo hi φ G
      n t small bulk XL XR =
    movingCompensatedAverage μ value n (fun a =>
      movingSupportedWeight value outside (buildMovingSlotData n t small bulk a) XL XR
        (movingOriginalGiantWeight q value childBound pivotBound F (fun _ _ _ _ => 1)
          g Dq S ψ X lo hi φ G (buildMovingSlotData n t small bulk a) t XL XR)) := by
  rw [movingOriginalSampleAverage_eq, movingSupportedSampledWeight_eq]
  congr 1
  funext a
  exact movingSupportedSampleTerm_original q value outside childBound pivotBound F g Dq S
    ψ X lo hi φ G n t small bulk XL XR a


theorem movingOriginal_prime_pair_patterns {σ I : Type*} [Fintype σ]
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (μ : ℕ → σ → ℝ) (childBound pivotBound : ℕ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List σ) n)
    (u v r s : ℝ) :
    letI := sampleSetoidFintype (Bool × MovingSampleIndex n)
    let W := fun b x y => movingOriginalSampleAverage q value outside μ childBound pivotBound
      (F b) g (Dq b) S ψ X lo hi φ G n (t b) (small b) (bulk b) ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊
    let H := fun b x y a =>
      movingSupportedWeight value outside (buildMovingSlotData n (t b) (small b) (bulk b) a)
        ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊
        (movingOriginalGiantWeight q value childBound pivotBound (F b) (fun _ _ _ _ => 1)
          g (Dq b) S ψ X lo hi φ G (buildMovingSlotData n (t b) (small b) (bulk b) a) (t b)
          ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊)
    complexPrimeInterval 1 0 r s (fun y => complexPrimeInterval 1 0 u v (fun x =>
      W false x y * star (W true x y))) =
      ∑ eqp : Setoid (Bool × MovingSampleIndex n),
        ∑ z : {z : Quotient eqp → σ // Function.Injective z},
          let a := (movingSamplePairCoordinates σ n).symm (fun i => z.val (Quotient.mk'' i))
          (internalPatternWeight (fun i => Quotient.mk'' i)
            (fun i => μ (movingSampleTier i.2)) value z.val : ℂ) *
            complexPrimeInterval 1 0 r s (fun y => complexPrimeInterval 1 0 u v (fun x =>
              H false x y a.1 * star (H true x y a.2))) := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  dsimp only
  simp_rw [movingOriginalSampleAverage_compensated]
  exact movingCompensatedAverage_prime_pair_patterns μ value n _ _ u v r s

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFrequencyPrimeSquare.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap ComplexConjugate


theorem movingFrequencyCoefficient_original_prime_square {σ I : Type} [Fintype σ]
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (μ : ℕ → σ → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (s : ℤ) (small bulk : TreeLeafTuple (List σ) n) (u v r w : ℝ) :
    let W := fun (a : MovingDescendantFrequencyIndex V n) (x y : ℝ) =>
      movingOriginalSampleAverage q value outside μ childBound pivotBound F g Dq S ψ X lo hi φ G
        n (movingRootedFrequencyTree V n s a) small bulk ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊
    complexPrimeInterval 1 0 r w (fun y => complexPrimeInterval 1 0 u v (fun x =>
      (‖movingFrequencyCoefficient value outside μ childBound pivotBound V
        (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G n s small bulk
        ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊‖ ^ 2 : ℂ))) =
      ∑ a : MovingDescendantFrequencyIndex V n, ∑ b : MovingDescendantFrequencyIndex V n,
        complexPrimeInterval 1 0 r w (fun y => complexPrimeInterval 1 0 u v (fun x =>
          W a x y * star (W b x y))) := by
  intro W
  have heq (x y : ℝ) :
      (‖movingFrequencyCoefficient value outside μ childBound pivotBound V
        (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G n s small bulk
        ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊‖ ^ 2 : ℂ) =
      ∑ a : MovingDescendantFrequencyIndex V n, ∑ b : MovingDescendantFrequencyIndex V n,
        W a x y * star (W b x y) := by
    rw [movingFrequencyCoefficient_original]
    change (‖∑ a, W a x y‖ ^ 2 : ℂ) = _
    calc
      _ = (∑ a, W a x y) * star (∑ b, W b x y) := by
        rw [Complex.star_def, Complex.mul_conj']
      _ = _ := by
        simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
  simp_rw [heq, complexPrimeInterval_sum]


def sameRootScheduledPairEmbedding (V : ℕ → ℕ) (n : ℕ) :
    (transferFrequencyRange (V n) ×
      (MovingDescendantFrequencyIndex V n × MovingDescendantFrequencyIndex V n)) ↪
    (ScheduledFrequencyIndex V n × ScheduledFrequencyIndex V n) where
  toFun a := ((scheduledFrequencyRootEquiv V n).symm (a.1, a.2.1),
    (scheduledFrequencyRootEquiv V n).symm (a.1, a.2.2))
  inj' := by
    intro a b h
    have hl := congrArg (scheduledFrequencyRootEquiv V n) (congrArg Prod.fst h)
    have hr := congrArg (scheduledFrequencyRootEquiv V n) (congrArg Prod.snd h)
    simp only [Equiv.apply_symm_apply] at hl hr
    apply Prod.ext
    · exact congrArg (fun t : transferFrequencyRange (V n) ×
        MovingDescendantFrequencyIndex V n => t.1) hl
    · apply Prod.ext
      · exact congrArg (fun t : transferFrequencyRange (V n) ×
          MovingDescendantFrequencyIndex V n => t.2) hl
      · exact congrArg (fun t : transferFrequencyRange (V n) ×
          MovingDescendantFrequencyIndex V n => t.2) hr


theorem same_root_scheduled_pair_sum_le (V : ℕ → ℕ) (n : ℕ)
    (F : ScheduledFrequencyIndex V n → ScheduledFrequencyIndex V n → ℝ)
    (hF : ∀ a b, 0 ≤ F a b) :
    (∑ s : transferFrequencyRange (V n), ∑ a : MovingDescendantFrequencyIndex V n,
      ∑ b : MovingDescendantFrequencyIndex V n,
        F ((scheduledFrequencyRootEquiv V n).symm (s, a))
          ((scheduledFrequencyRootEquiv V n).symm (s, b))) ≤
    ∑ a : ScheduledFrequencyIndex V n, ∑ b : ScheduledFrequencyIndex V n, F a b := by
  let e := sameRootScheduledPairEmbedding V n
  have h : (∑ t ∈ Finset.univ.map e, F t.1 t.2) ≤
      ∑ t : ScheduledFrequencyIndex V n × ScheduledFrequencyIndex V n, F t.1 t.2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map e))
    (by intro a _ _; exact hF a.1 a.2)
  rw [Finset.sum_map] at h
  change (∑ a : transferFrequencyRange (V n) ×
    (MovingDescendantFrequencyIndex V n × MovingDescendantFrequencyIndex V n),
    F ((scheduledFrequencyRootEquiv V n).symm (a.1, a.2.1))
      ((scheduledFrequencyRootEquiv V n).symm (a.1, a.2.2))) ≤ _ at h
  simpa only [Fintype.sum_prod_type] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSeparatedPageDeletion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingArithmeticModuli_coprime_product {I J : Type*} [Fintype I] [Fintype J]
    (r : ℕ) (p : I → ℕ) (P : Finset ℕ) (reg : J → ℕ)
    (hp : ∀ i, (p i).Prime) (hP : ∀ q ∈ P, q.Prime) (hreg : ∀ j, (reg j).Prime)
    (hr : ∀ j, (reg j).Coprime r)
    (hregP : ∀ j q, q ∈ P → reg j ≠ q) (hregp : ∀ j i, reg j ≠ p i) :
    (∏ j, reg j).Coprime (∏ b, movingArithmeticModuli r p P Finset.univ b) := by
  rw [movingArithmeticModuli_product]
  apply Nat.coprime_prod_left_iff.mpr
  intro j _
  apply (hr j).mul_right
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.pow_right
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact (hreg j).coprime_iff_not_dvd.mpr (fun h => hregP j q hq
      ((Nat.prime_dvd_prime_iff_eq (hreg j) (hP q hq)).mp h))
  · apply Nat.coprime_prod_right_iff.mpr
    intro i _
    exact (hreg j).coprime_iff_not_dvd.mpr (fun h => hregp j i
      ((Nat.prime_dvd_prime_iff_eq (hreg j) (hp i)).mp h))


theorem frequencyModel_deleted_prime_coprime {I : Type*} [Fintype I]
    (S : Finset ℤ) (n V cutoff : ℕ) (t : FrequencyTree (S × S) n)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ V) (hcut : V < cutoff)
    (P : Finset ℕ) (p : I → ℕ) (hP : ∀ q ∈ P, q.Prime) (hp : ∀ i, (p i).Prime)
    (q : ℕ) (hq : q.Prime) (hlarge : cutoff ≤ q)
    (hneqP : q ∉ P) (hneqp : ∀ i, q ≠ p i) :
    q.Coprime (∏ b, movingArithmeticModuli (frequencyModelBase S n t ^ (n - 1 + 2))
      p P Finset.univ b) := by
  rw [movingArithmeticModuli_product]
  apply ((prime_coprime_frequencyModelBase S V q n hq (hcut.trans_le hlarge) hS t).pow_right _).mul_right
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.pow_right
    apply Nat.coprime_prod_right_iff.mpr
    intro a ha
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    exact hneqP (((Nat.prime_dvd_prime_iff_eq hq (hP a ha)).mp hd).symm ▸ ha)
  · apply Nat.coprime_prod_right_iff.mpr
    intro i _
    exact hq.coprime_iff_not_dvd.mpr (fun hd => hneqp i
      ((Nat.prime_dvd_prime_iff_eq hq (hp i)).mp hd))


theorem frequencyModel_regular_page_projection {I J : Type*} [Fintype I] [Fintype J]
    (S : Finset ℤ) (n V cutoff : ℕ) (t : FrequencyTree (S × S) n)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ V) (hcut : V < cutoff)
    (P : Finset ℕ) (p : I → ℕ) (reg : J → ℕ) (z : Option PrimitiveRealZero)
    (hP : ∀ q ∈ P, q.Prime) (hp : ∀ i, (p i).Prime)
    (hreg : ∀ j, (reg j).Prime ∧ cutoff ≤ reg j)
    (hdeleteP : ∀ e, z = some e → ∀ q,
      deletedConductorPrime e.modulus cutoff = some q → q ∉ P)
    (hdeletep : ∀ e, z = some e → ∀ q,
      deletedConductorPrime e.modulus cutoff = some q → ∀ i, q ≠ p i)
    (hdeletereg : ∀ e, z = some e → ∀ q,
      deletedConductorPrime e.modulus cutoff = some q → ∀ j, q ≠ reg j) :
    pageAtModulus ((∏ j, reg j) *
      ∏ b, movingArithmeticModuli (frequencyModelBase S n t ^ (n - 1 + 2)) p P Finset.univ b) z =
    pageAtModulus (∏ b, movingArithmeticModuli (frequencyModelBase S n t ^ (n - 1 + 2))
      p P Finset.univ b) z := by
  apply pageAtModulus_regular_factor z _ _ cutoff
  · intro q hq hd
    obtain ⟨j, _, hj⟩ := (hq.prime.dvd_finsetProd_iff reg).mp hd
    have he := (Nat.prime_dvd_prime_iff_eq hq (hreg j).1).mp hj
    exact he.symm ▸ (hreg j).2
  · intro e he q hq hd
    have hs := deletedConductorPrime_spec hq
    have harith := frequencyModel_deleted_prime_coprime S n V cutoff t hS hcut P p hP hp
      q hs.1 hs.2.2 (hdeleteP e he q hq) (hdeletep e he q hq)
    have hr : q.Coprime (∏ j, reg j) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j _
      exact hs.1.coprime_iff_not_dvd.mpr (fun h => hdeletereg e he q hq j
        ((Nat.prime_dvd_prime_iff_eq hs.1 (hreg j).1).mp h))
    exact hs.1.coprime_iff_not_dvd.mp (hr.mul_right harith) hd

end Ostmann

end OAI

end
