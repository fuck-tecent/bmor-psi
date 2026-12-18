import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkWeightedErrorRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkMean
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FrequencyBulkSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPolynomialRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedPageDeletion
import Mathlib.Data.Nat.PrimeFin
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteReconstructedCoprimality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOriginalGiantWeight
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkPairPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkLogContinuity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRecursiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingLogLeaves
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTwoCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledHistoryEmbedding

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternPrimeObservable.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

section
variable {B C I : Type*} [Fintype I] {N n m : ℕ}
  (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
  (small : Bool → TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
  (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
  (pattern : Bool × MovingSampleIndex n → C)
  (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
  (childBound pivotBound : ℕ → ℕ)
  (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
  (F : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℂ)
  (E : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℤ → ℤ → ℝ)
  (outside : List ℕ) (R : ℤ) (r : ℕ) [NeZero r]
  (p : I → ℕ) [∀ i, Fact (p i).Prime] (g : ∀ i, ZMod (p i) → ℂ)
  (twist : ∀ i, Bool → (ZMod (p i))ˣ) (P : PublishedProgressionInput) (Q : ℕ) (y : ℝ)
  (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
  (φ : ℝ → ℝ) (G : ℕ → ℝ) (L U : ℝ)


noncomputable def movingPatternPrimeObservable (x : Fin (N + 1) → primes) : ℂ :=
  let value := fun i => (x i : ℕ)
  let data := movingPatternFinBulkData e n m t small slot perm pattern
  let nodes := fun b => (data b).formulaNodes value
    (fun i => (hprimes _ (x i).property).ne_zero) childBound pivotBound
    (movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hfreq b)
    (.prime false) (.prime true)
  movingRealKernelPair value data nodes ψ X lo hi hlo hhi φ G L U *
    (movingFrequencyPageAverage value outside F E data nodes R r P Q y *
      ∏ i, movingSpectatorHaarAverage value (p i) (g i) (twist i) data)

theorem movingPatternPrimeObservable_join (base : Fin (N + 1) → primes)
    (z : TreeLeafIndex n × Fin m → primes) :
    movingPatternPrimeObservable e t small slot perm pattern primes hprimes
      childBound pivotBound hfreq F E outside R r p g twist P Q y ψ X lo hi hlo hhi φ G L U
      (joinBulkNonbulk (movingPatternBulkEmbedding e slot) z (fun i => base i)) =
    movingPatternPrimeBulkHaar e t small slot perm pattern (fun i => (base i : ℕ)) primes
      hprimes (fun i _ => hprimes _ (base i).property) childBound pivotBound hfreq F E outside
      R r p g twist P Q y ψ X lo hi hlo hhi φ G L U z := by
  have hv : (fun i => (joinBulkNonbulk (A := primes) (movingPatternBulkEmbedding e slot) z
      (fun j => base j) i : ℕ)) =
      primeBulkValues (fun i => (base i : ℕ)) (movingPatternBulkEmbedding e slot) z := by
    funext i
    by_cases hi : i ∈ Set.range (movingPatternBulkEmbedding e slot)
    · obtain ⟨j, rfl⟩ := hi
      rw [joinBulkNonbulk_bulk, primeBulkValues_at]
    · rw [joinBulkNonbulk_nonbulk (movingPatternBulkEmbedding e slot) z
        (fun j => base j) ⟨i, hi⟩, primeBulkValues_off _ _ _ i hi]
  let eval : {v : Fin (N + 1) → ℕ // ∀ i, v i ≠ 0} → ℂ := fun v =>
    let data := movingPatternFinBulkData e n m t small slot perm pattern
    let nodes := fun b => (data b).formulaNodes v.val v.property childBound pivotBound
      (movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hfreq b)
      (.prime false) (.prime true)
    movingRealKernelPair v.val data nodes ψ X lo hi hlo hhi φ G L U *
      (movingFrequencyPageAverage v.val outside F E data nodes R r P Q y *
        ∏ i, movingSpectatorHaarAverage v.val (p i) (g i) (twist i) data)
  let left : {v : Fin (N + 1) → ℕ // ∀ i, v i ≠ 0} :=
    ⟨fun i => (joinBulkNonbulk (A := primes) (movingPatternBulkEmbedding e slot) z
        (fun j => base j) i : ℕ),
      fun i => (hprimes _ ((joinBulkNonbulk (A := primes)
        (movingPatternBulkEmbedding e slot) z (fun j => base j)) i).property).ne_zero⟩
  let right : {v : Fin (N + 1) → ℕ // ∀ i, v i ≠ 0} :=
    ⟨primeBulkValues (fun i => (base i : ℕ)) (movingPatternBulkEmbedding e slot) z,
      fun i => (primeBulkValues_prime (fun i => (base i : ℕ))
        (movingPatternBulkEmbedding e slot) z hprimes
        (fun i _ => hprimes _ (base i).property) i).ne_zero⟩
  change eval left = eval right
  exact congrArg eval (Subtype.ext hv)


theorem movingPatternBulkMean_primeObservable (base : Fin (N + 1) → primes)
    (ν : B → primes → ℝ) (initial : (TreeLeafIndex n × Fin m) → Finset ℕ)
    (hν : ∀ j, ν (slot j) = primeSubsetPrior primes (initial j)) :
    movingPatternBulkMean e ν slot
      (movingPatternPrimeObservable e t small slot perm pattern primes hprimes
        childBound pivotBound hfreq F E outside R r p g twist P Q y ψ X lo hi hlo hhi φ G L U) base =
    ∑ z : TreeLeafIndex n × Fin m → primes,
      ((∏ j, primeSubsetPrior primes (initial j) (z j) : ℝ) : ℂ) *
        movingPatternPrimeBulkHaar e t small slot perm pattern (fun i => (base i : ℕ)) primes
          hprimes (fun i _ => hprimes _ (base i).property) childBound pivotBound hfreq F E outside
          R r p g twist P Q y ψ X lo hi hlo hhi φ G L U z := by
  unfold movingPatternBulkMean
  apply Finset.sum_congr rfl
  intro z _
  rw [movingPatternPrimeObservable_join]
  simp only [hν]

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRegularCollisionSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingSupportedWeight_zero_of_not_regular {σ : Type*}
    (value : σ → ℕ) (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hbad : ¬ movingRegularOutsidePairwise value outside T)
    (XL XR : ℕ) (z : ℂ) : movingSupportedWeight value outside T XL XR z = 0 := by
  apply ite_eq_right
  intro h
  exact hbad (movingFullOutsidePairwise_regular value outside T XL XR h.1)

theorem movingOriginalSupportedOuterPair_zero_of_not_regular {σ I : Type*}
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (childBound pivotBound : ℕ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : Bool → ∀ i, (ZMod (p i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) {n : ℕ} (T : Bool → MovingSlotData σ n)
    (t : Bool → FrequencyTree ℤ n) (hbad : ¬ ∀ b, movingRegularOutsidePairwise value outside (T b))
    (XL XR : ℕ) :
    movingOriginalSupportedOuterPair p value outside childBound pivotBound F E g Dq S ψ X lo hi
      φ G Jleft Jright diagonal T t XL XR = 0 := by
  obtain ⟨b, hb⟩ := not_forall.mp hbad
  have hz := movingSupportedWeight_zero_of_not_regular value outside (T b) hb XL XR
  cases b <;> simp only [movingOriginalSupportedOuterPair, hz, map_zero, zero_mul, mul_zero]

theorem movingFrequencyPageAverage_zero_of_not_regular {σ : Type*}
    (value : σ → ℕ) (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (R : ℤ) (r : ℕ) [NeZero r] (input : PublishedProgressionInput) (Q : ℕ) (y : ℝ)
    (hbad : ¬ ∀ b, movingRegularOutsidePairwise value outside (T b)) :
    movingFrequencyPageAverage value outside F E T nodes R r input Q y = 0 := by
  rw [movingFrequencyPageAverage_core]
  have hn : ¬ ∀ b, movingRegularOutsidePairwise value outside (T b) ∧
      (∀ f ∈ nodes b, f.guard.frequencyBounds) := fun h => hbad (fun b => (h b).1)
  rw [ite_eq_right hn, zero_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRegularDiagonal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate


noncomputable def primeProductTransform (g : ∀ p : ℕ, ZMod p → ℂ)
    (D H : ℕ) (s : ℤ) : ℂ :=
  ∏ p ∈ H.primeFactors, g p ((s : ZMod p) * ((D * (H / p) : ℕ) : ZMod p)⁻¹)

theorem primeTuple_image_factors {J : Type*} [Fintype J]
    (p : J → ℕ) (hp : ∀ j, (p j).Prime) :
    Finset.univ.image p = (∏ j, p j).primeFactors := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · intro hq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨hp j, Finset.dvd_prod_of_mem p (Finset.mem_univ j),
      (Finset.prod_pos (fun j _ => (hp j).pos)).ne'⟩
  · rintro ⟨hq, hd, _⟩
    obtain ⟨j, rfl⟩ := prime_dvd_prime_product p hp q hq hd
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩


theorem movingRegularTransform_eq_primeProduct {J : Type*} [Fintype J]
    (p : J → ℕ) [∀ j, Fact (p j).Prime] (hinj : Function.Injective p)
    (g : ∀ q : ℕ, ZMod q → ℂ) (D : ℕ) (s : ℤ) :
    movingRegularTransform p (fun j => g (p j)) D s =
      primeProductTransform g D (∏ j, p j) s := by
  have hc (j : J) : tupleCofactor p j = (∏ i, p i) / p j := by
    rw [← tupleCofactor_mul p j]
    exact (Nat.mul_div_cancel_left _ (Fact.out : (p j).Prime).pos).symm
  unfold movingRegularTransform primeProductTransform
  rw [← primeTuple_image_factors p (fun j => Fact.out), Finset.prod_image]
  · exact Finset.prod_congr rfl (fun j _ => by rw [hc j])
  · intro i _ j _ hij
    exact hinj hij

theorem movingRegularTransform_order_independent {J K : Type*} [Fintype J] [Fintype K]
    (p : J → ℕ) (q : K → ℕ) [∀ j, Fact (p j).Prime] [∀ k, Fact (q k).Prime]
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hprod : (∏ j, p j) = ∏ k, q k)
    (g : ∀ r : ℕ, ZMod r → ℂ) (D : ℕ) (s : ℤ) :
    movingRegularTransform p (fun j => g (p j)) D s =
      movingRegularTransform q (fun k => g (q k)) D s := by
  rw [movingRegularTransform_eq_primeProduct p hp,
    movingRegularTransform_eq_primeProduct q hq, hprod]


theorem diagonal_common_transform {A K : Type*} [Fintype A] [Fintype K]
    (key : A → K) (W : A → ℂ) (G : K → ℂ) :
    (∑ a, ∑ b, if key a = key b then
      (W a * G (key a)) * conj (W b * G (key b)) else 0).re =
      ∑ k, ‖G k‖ ^ 2 * ‖groupedCoefficient key W k‖ ^ 2 := by
  rw [← diagonal_real_eq_sum_sq key W (fun k => ‖G k‖ ^ 2)]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : key a = key b
  · rw [ite_eq_left h, ite_eq_left h, ← h, map_mul]
    have hn : G (key a) * conj (G (key a)) = (‖G (key a)‖ ^ 2 : ℝ) := by
      rw [Complex.mul_conj']
      norm_cast
    calc
      _ = (G (key a) * conj (G (key a))) * W a * conj (W b) := by ring
      _ = _ := by rw [hn]; rfl
  · rw [ite_eq_right h, ite_eq_right h]


theorem diagonal_common_transform_drop_giant {A K : Type*} [Fintype A] [Fintype K]
    (key : A → K) (W : A → ℂ) (giant regular : K → ℂ)
    (hgiant : ∀ k, ‖giant k‖ ≤ 1) :
    (∑ a, ∑ b, if key a = key b then
      (W a * (giant (key a) * regular (key a))) *
        conj (W b * (giant (key b) * regular (key b))) else 0).re ≤
      ∑ k, ‖regular k‖ ^ 2 * ‖groupedCoefficient key W k‖ ^ 2 := by
  rw [diagonal_common_transform key W (fun k => giant k * regular k)]
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [norm_mul, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (hgiant k))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRegularMultiplierIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingRegularOther_eq_cofactor {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) (slots : List σ) (j : Fin slots.length) :
    movingRegularOther value outside slots j =
      ((outside.prod * tupleCofactor (fun i => value (slots.get i)) j : ℕ) : ℤ) := by
  unfold movingRegularOther tupleCofactor
  congr 2
  apply Finset.prod_congr
  · ext i
    simp only [Finset.mem_erase, Finset.mem_univ]
  · intro i _
    rfl

theorem naturalRegularMultiplier_eq_transform_norm {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (active : I → Bool) (s : ℤ)
    (D : ℕ) (g : ∀ i, ZMod (p i) → ℂ) (XL XR : ℕ) :
    naturalRegularMultiplier p active s
      (fun i => ((D * tupleCofactor p i : ℕ) : ZMod (p i))) g XL XR =
      ‖movingRegularTransform p (fun i x => if active i then g i x else 1)
        (D * XL * XR) s‖ ^ 2 := by
  rw [movingRegularTransform, norm_prod, ← Finset.prod_pow]
  unfold naturalRegularMultiplier
  apply Finset.prod_congr rfl
  intro i _
  cases ha : active i
  · simp only [Bool.false_eq_true, ite_false, norm_one, one_pow]
  · simp only [ite_true]
    congr 2
    simp only [div_eq_mul_inv, Nat.cast_mul]
    congr 2
    ring

theorem movingPattern_regular_multiplier_eq_transform {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (small : TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (value : Fin (N + 1) → ℕ)
    (hprime : ∀ i, (value i).Prime) (outside : List ℕ)
    (active : Fin (movingPatternRegularSlots e n m small slot).length → Bool)
    (g : ∀ q : ℕ, ZMod q → ℂ) (s : ℤ) (XL XR : ℕ) :
    let slots := movingPatternRegularSlots e n m small slot
    let p := fun i : Fin slots.length => value (slots.get i)
    let : ∀ i, Fact (p i).Prime := fun _ => ⟨hprime _⟩
    naturalRegularMultiplier p active s
      (fun i => (movingRegularOther value outside slots i : ZMod (p i)))
      (fun i => g (p i)) XL XR =
      ‖movingRegularTransform p (fun i x => if active i then g (p i) x else 1)
        (outside.prod * XL * XR) s‖ ^ 2 := by
  dsimp only
  let : ∀ i : Fin (movingPatternRegularSlots e n m small slot).length,
      Fact (value ((movingPatternRegularSlots e n m small slot).get i)).Prime := fun _ => ⟨hprime _⟩
  simp only [movingRegularOther_eq_cofactor, Int.cast_natCast]
  exact naturalRegularMultiplier_eq_transform_norm _ active s outside.prod _ XL XR


theorem movingPattern_regular_multiplier_eq_primeProduct {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (pattern : Bool × MovingSampleIndex n → C) (value : Fin (N + 1) → ℕ)
    (hprime : ∀ i, (value i).Prime) (outside : List ℕ)
    (g : ∀ q : ℕ, ZMod q → ℂ) (s : ℤ) (XL XR : ℕ)
    (h : movingRegularOutsidePairwise value outside
      (movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern false)) :
    let slots := movingPatternRegularSlots e n m small slot
    let p := fun i : Fin slots.length => value (slots.get i)
    let : ∀ i, Fact (p i).Prime := fun _ => ⟨hprime _⟩
    naturalRegularMultiplier p (fun _ => true) s
      (fun i => (movingRegularOther value outside slots i : ZMod (p i)))
      (fun i => g (p i)) XL XR =
      ‖primeProductTransform g (outside.prod * XL * XR)
        (MovingSlotReversal.naturalProduct value slots) s‖ ^ 2 := by
  dsimp only
  let slots := movingPatternRegularSlots e n m small slot
  let p := fun i : Fin slots.length => value (slots.get i)
  let : ∀ i, Fact (p i).Prime := fun _ => ⟨hprime _⟩
  have hp := movingPattern_regular_pairwise e t small slot pattern value outside false h
  have hinj : Function.Injective p := by
    intro i j he
    by_contra hne
    have hc := hp hne
    change (p i).Coprime (p j) at hc
    rw [he, Nat.coprime_self] at hc
    exact (hprime _).ne_one hc
  rw [movingPattern_regular_multiplier_eq_transform e small slot value hprime outside
    (fun _ => true) g s XL XR]
  simp only [ite_true]
  change ‖movingRegularTransform p (fun i => g (p i)) (outside.prod * XL * XR) s‖ ^ 2 =
    ‖primeProductTransform g (outside.prod * XL * XR)
      (MovingSlotReversal.naturalProduct value slots) s‖ ^ 2
  rw [movingRegularTransform_eq_primeProduct p hinj, naturalProduct_eq_finprod]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSupportedRegularProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingOriginalSupportedOuterPair_regular_product {B C I : Type*} [Fintype I]
    {N n m : ℕ} (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (pattern : Bool × MovingSampleIndex n → C) (value : Fin (N + 1) → ℕ)
    (hprime : ∀ i, (value i).Prime) (outside : List ℕ)
    (p : I → ℕ) [∀ i, Fact (p i).Prime]
    (gspec : ∀ i, ZMod (p i) → ℂ) (Dq : Bool → ∀ i, (ZMod (p i))ˣ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (s : ℤ)
    (childBound pivotBound : ℕ → ℕ)
    (F : Bool → {d : ℕ} → MovingSlotData (Fin (N + 1)) d → ℤ → ℂ)
    (E : Bool → {d : ℕ} → MovingSlotData (Fin (N + 1)) d → ℤ → ℤ → ℤ → ℝ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) (XL XR : ℕ) :
    let slots := movingPatternRegularSlots e n m small slot
    let q := fun i : Fin slots.length => value (slots.get i)
    let : ∀ i, Fact (q i).Prime := fun _ => ⟨hprime _⟩
    let T := movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern
    let W := movingOriginalSupportedOuterPair p value outside childBound pivotBound F E gspec Dq
      Finset.univ ψ X lo hi φ G Jleft Jright diagonal T t XL XR
    W * (naturalRegularMultiplier q (fun _ => true) s
      (fun i => (movingRegularOther value outside slots i : ZMod (q i)))
      (fun i => greg (q i)) XL XR : ℂ) =
    W * (‖primeProductTransform greg (outside.prod * XL * XR)
      (MovingSlotReversal.naturalProduct value slots) s‖ ^ 2 : ℝ) := by
  dsimp only
  let T := movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern
  let slots := movingPatternRegularSlots e n m small slot
  let : ∀ i : Fin slots.length, Fact (value (slots.get i)).Prime := fun _ => ⟨hprime _⟩
  by_cases hgood : movingRegularOutsidePairwise value outside (T false)
  · rw [movingPattern_regular_multiplier_eq_primeProduct e t small slot pattern value hprime
      outside greg s XL XR hgood]
  · have hbad : ¬ ∀ b, movingRegularOutsidePairwise value outside (T b) := fun h => hgood (h false)
    have hz := movingOriginalSupportedOuterPair_zero_of_not_regular p value outside childBound
      pivotBound F E gspec Dq Finset.univ ψ X lo hi φ G Jleft Jright diagonal T t hbad XL XR
    change _ * _ = _ * _
    rw [hz, zero_mul, zero_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSlotStateRelabel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def MovingSlotState.map {σ τ : Type*} (f : σ → τ) (x : MovingSlotState σ) :
    MovingSlotState τ := ⟨x.depth, x.data.map f, x.leftGiant, x.rightGiant⟩

@[simp] theorem MovingSlotState.map_depth {σ τ : Type*} (f : σ → τ)
    (x : MovingSlotState σ) : (x.map f).depth = x.depth := rfl

@[simp] theorem MovingSlotState.map_data {σ τ : Type*} (f : σ → τ)
    (x : MovingSlotState σ) : (x.map f).data = x.data.map f := rfl

@[simp] theorem MovingSlotState.map_leftGiant {σ τ : Type*} (f : σ → τ)
    (x : MovingSlotState σ) : (x.map f).leftGiant = x.leftGiant := rfl

@[simp] theorem MovingSlotState.map_rightGiant {σ τ : Type*} (f : σ → τ)
    (x : MovingSlotState σ) : (x.map f).rightGiant = x.rightGiant := rfl

@[simp] theorem MovingSlotState.leftProduct_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (x : MovingSlotState σ) :
    (x.map f).leftProduct value = x.leftProduct (value ∘ f) := by
  rcases x with ⟨n, T, XL, XR⟩
  cases T <;> simp only [MovingSlotState.map, MovingSlotData.map,
    MovingSlotState.leftProduct, MovingSlotReversal.naturalProduct_map]

@[simp] theorem MovingSlotState.rightProduct_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (x : MovingSlotState σ) :
    (x.map f).rightProduct value = x.rightProduct (value ∘ f) := by
  rcases x with ⟨n, T, XL, XR⟩
  cases T <;> simp only [MovingSlotState.map, MovingSlotData.map,
    MovingSlotState.rightProduct, MovingSlotReversal.naturalProduct_map]

@[simp] theorem MovingSlotState.compensation_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (x : MovingSlotState σ) :
    (x.map f).compensation value = x.compensation (value ∘ f) := by
  rcases x with ⟨n, T, XL, XR⟩
  cases T <;> simp only [MovingSlotState.map, MovingSlotData.map,
    MovingSlotState.compensation, MovingSlotReversal.naturalProduct_map]

@[simp] theorem MovingSlotState.child_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (b : Bool) (x : MovingSlotState σ) (P : ℕ) :
    (x.map f).child value b P = (x.child (value ∘ f) b P).map f := by
  rcases x with ⟨n, T, XL, XR⟩
  cases T <;> cases b <;> simp only [MovingSlotState.map, MovingSlotData.map,
    MovingSlotState.child, MovingSlotReversal.naturalProduct_map, Bool.false_eq_true,
    ite_true, ite_false] <;> rfl

@[simp] theorem movingSlotSystem_leftState_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (childBound pivotBound : ℕ → ℕ) (x : MovingSlotState σ) (P : ℕ) :
    (movingSlotSystem value childBound pivotBound).leftState (x.map f) P =
      ((movingSlotSystem (value ∘ f) childBound pivotBound).leftState x P).map f :=
  MovingSlotState.child_map f value true x P

@[simp] theorem movingSlotSystem_rightState_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (childBound pivotBound : ℕ → ℕ) (x : MovingSlotState σ) (P : ℕ) :
    (movingSlotSystem value childBound pivotBound).rightState (x.map f) P =
      ((movingSlotSystem (value ∘ f) childBound pivotBound).rightState x P).map f :=
  MovingSlotState.child_map f value false x P

@[simp] theorem movingHistoryPivot_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (childBound pivotBound : ℕ → ℕ) (x : MovingSlotState σ)
    (s v w : ℤ) :
    historyPivot (movingSlotSystem value childBound pivotBound) (x.map f) s v w =
      historyPivot (movingSlotSystem (value ∘ f) childBound pivotBound) x s v w := by
  simp only [historyPivot, movingSlotSystem, MovingSlotState.leftProduct_map,
    MovingSlotState.rightProduct_map]

theorem movingValidTransferNode_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (childBound pivotBound : ℕ → ℕ) (x : MovingSlotState σ)
    (s v w : ℤ) (P : ℕ) :
    ValidTransferNode (movingSlotSystem value childBound pivotBound) (x.map f) s v w P ↔
      ValidTransferNode (movingSlotSystem (value ∘ f) childBound pivotBound) x s v w P := by
  constructor <;> intro h
  all_goals refine ⟨h.root_ne_zero, ?_, ?_, h.pivot_pos, h.pivot_bound,
    h.left_bound, h.right_bound, ?_, h.pivot_unit⟩
  all_goals first
    | simpa only [movingSlotSystem, MovingSlotState.rightProduct_map] using h.root_unit
    | simpa only [movingSlotSystem, MovingSlotState.leftProduct_map,
        MovingSlotState.rightProduct_map] using h.relation
    | simpa only [movingSlotSystem, MovingSlotState.rightProduct_map,
        MovingSlotState.map_depth] using h.range_gap


theorem movingRecursiveWeight_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (childBound pivotBound : ℕ → ℕ)
    (leaf : MovingSlotState τ → ℤ → ℂ)
    (cutoff : MovingSlotState τ → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (x : MovingSlotState σ) (t : FrequencyTree ℤ n) :
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound) leaf cutoff n (x.map f) t =
      recursiveTransferWeight (movingSlotSystem (value ∘ f) childBound pivotBound)
        (fun x => leaf (x.map f)) (fun x => cutoff (x.map f)) n x t := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [recursiveTransferWeight, movingHistoryPivot_map, movingValidTransferNode_map]
    split_ifs
    · simp only [movingSlotSystem_leftState_map, movingSlotSystem_rightState_map]
      rw [ih, ih]
    · rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalWeightRelabel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

@[simp] theorem movingSlotModulus_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (x : MovingSlotState σ) :
    movingSlotModulus value (x.map f) = movingSlotModulus (value ∘ f) x := by
  rcases x with ⟨n, T, XL, XR⟩
  cases T <;> simp only [MovingSlotState.map, MovingSlotData.map, movingSlotModulus,
    ← List.map_append, MovingSlotReversal.naturalProduct_map]

theorem movingSlotCutoff_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (childBound pivotBound : ℕ → ℕ)
    (extra : MovingSlotState τ → ℤ → ℤ → ℤ → ℝ)
    (x : MovingSlotState σ) (s v w : ℤ) :
    movingSlotCutoff value childBound pivotBound extra (x.map f) s v w =
      movingSlotCutoff (value ∘ f) childBound pivotBound
        (fun x => extra (x.map f)) x s v w := by
  simp only [movingSlotCutoff, MovingSlotState.compensation_map, movingHistoryPivot_map]

theorem movingPhiExtra_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (childBound pivotBound : ℕ → ℕ)
    (extra : MovingSlotState τ → ℤ → ℤ → ℤ → ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (x : MovingSlotState σ) (s v w : ℤ) :
    movingPhiExtra value childBound pivotBound extra φ G (x.map f) s v w =
      movingPhiExtra (value ∘ f) childBound pivotBound
        (fun x => extra (x.map f)) φ G x s v w := by
  simp only [movingPhiExtra, MovingSlotState.map_depth, movingHistoryPivot_map,
    MovingSlotState.compensation_map]

theorem movingOriginalGiantWeight_map {σ τ I : Type*} (f : σ → τ)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : τ → ℕ)
    (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData τ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData τ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (XL XR : ℕ) :
    movingOriginalGiantWeight q value childBound pivotBound F E g Dq S ψ X lo hi φ G
      (T.map f) t XL XR =
    movingOriginalGiantWeight q (value ∘ f) childBound pivotBound
      (fun T => F (T.map f)) (fun T => E (T.map f)) g Dq S ψ X lo hi φ G T t XL XR := by
  unfold movingOriginalGiantWeight
  change recursiveTransferWeight _ _ _ n
    ((⟨n, T, XL, XR⟩ : MovingSlotState σ).map f) t = _
  rw [movingRecursiveWeight_map]
  congr 1
  · funext x s
    simp only [movingWindowLeaf, movingDataLeaf, movingFourierLeaf,
      spectatorHistoryLeaf, movingSlotModulus_map, MovingSlotState.map_data]
    rfl
  · funext x s v w
    rw [movingSlotCutoff_map]
    congr 1
    funext y a b c
    rw [movingPhiExtra_map]
    rfl

@[simp] theorem MovingSlotData.regularSlots_map {σ τ : Type*} (f : σ → τ)
    {n : ℕ} (T : MovingSlotData σ n) : (T.map f).regularSlots = T.regularSlots.map f := by
  cases T <;> simp only [MovingSlotData.map, MovingSlotData.regularSlots, List.map_append]

@[simp] theorem MovingSlotData.frequencyProduct_map {σ τ : Type*} (f : σ → τ)
    {n : ℕ} (T : MovingSlotData σ n) : (T.map f).frequencyProduct = T.frequencyProduct := by
  induction T with
  | leaf => rfl
  | node s CL CR u l r ihL ihR =>
    simp only [MovingSlotData.map, MovingSlotData.frequencyProduct, ihL, ihR]

@[simp] theorem MovingSlotData.currentSlots_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ) :
    (T.map f).currentSlots value XL XR = T.currentSlots (value ∘ f) XL XR := by
  simp only [MovingSlotData.currentSlots, MovingSlotData.regularSlots_map, List.map_map]

theorem movingLocalGiantUnits_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℤ) :
    movingLocalGiantUnits value outside (T.map f) XL XR ↔
      movingLocalGiantUnits (value ∘ f) outside T XL XR := by
  simp only [movingLocalGiantUnits, MovingSlotData.frequencyProduct_map,
    MovingSlotData.regularSlots_map, MovingSlotReversal.naturalProduct_map]

theorem MovingSlotReversal.naturalPivot_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (s : MovingSlotReversal σ) (XL XR : ℕ) :
    (s.map f).naturalPivot value XL XR = s.naturalPivot (value ∘ f) XL XR := by
  simp only [MovingSlotReversal.naturalPivot, MovingSlotReversal.map,
    MovingSlotReversal.naturalProduct_map]

theorem movingLocalSupport_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (outside : List ℕ) (x : MovingSlotState σ) :
    movingLocalSupport value outside (x.map f) ↔
      movingLocalSupport (value ∘ f) outside x := by
  change (((x.data.map f).currentSlots value x.leftGiant x.rightGiant ++ outside).Pairwise Nat.Coprime ∧
      movingLocalGiantUnits value outside (x.data.map f) x.leftGiant x.rightGiant) ↔ _
  rw [MovingSlotData.currentSlots_map, movingLocalGiantUnits_map]
  rfl

theorem movingFullSupport_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ) :
    movingFullSupport value outside (T.map f) XL XR ↔
      movingFullSupport (value ∘ f) outside T XL XR := by
  induction T generalizing XL XR with
  | leaf s regular =>
    change movingLocalSupport value outside
      ((⟨0, .leaf s regular, XL, XR⟩ : MovingSlotState σ).map f) ↔ _
    exact movingLocalSupport_map f value outside _
  | node s CL CR u l r ihL ihR =>
    have hlocal := movingLocalSupport_map f value outside
      (⟨_, .node s CL CR u l r, XL, XR⟩ : MovingSlotState σ)
    change movingLocalSupport value outside
      ⟨_, .node s (CL.map f) (CR.map f) (u.map f) (l.map f) (r.map f), XL, XR⟩ ↔ _ at hlocal
    simp only [MovingSlotData.map, movingFullSupport_node, MovingSlotData.step_map,
      MovingSlotReversal.naturalPivot_map, ihL, ihR, hlocal]

theorem movingSupportedWeight_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (XL XR : ℕ) (z : ℂ) :
    movingSupportedWeight value outside (T.map f) XL XR z =
      movingSupportedWeight (value ∘ f) outside T XL XR z := by
  simp only [movingSupportedWeight, movingFullSupport_map]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternDiagonalObservable.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap

noncomputable def movingOriginalPatternDiagonalObservable {B C J : Type*} [Fintype J]
    {N n m : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (pattern : Bool × MovingSampleIndex n → C)
    (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
    (reg : J → Fin (N + 1)) (active : J → Bool) (sreg : ℤ)
    (other : (Fin (N + 1) → primes) → J → ℤ)
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (f : ℤ → ℂ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v a b center : ℝ)
    (x : Fin (N + 1) → primes) : ℂ := by
  let value := fun i => (x i : ℕ)
  let : ∀ j, Fact (value (reg j)).Prime := fun j => ⟨hprimes _ (x (reg j)).property⟩
  exact complexPrimeInterval 1 0 a b (fun y => complexIntegerInterval 1 0 u v center (fun z =>
    movingOriginalSupportedOuterPair p value outside childBound pivotBound
      (fun _ {_} _ => f) (fun _ {_} _ _ _ _ => 1) g (fun _ => Dq) Finset.univ
      ψ X lo hi φ G Jleft Jright diagonal
      (movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern)
      t ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ *
    (naturalRegularMultiplier (fun j => value (reg j)) active sreg
      (fun j => (other x j : ZMod (value (reg j)))) (fun j => greg (value (reg j)))
      ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ : ℂ)))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternDiagonalProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem movingOriginalPatternDiagonalObservable_primeProduct {B C : Type*}
    {N n m : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (pattern : Bool × MovingSampleIndex n → C)
    (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (s : ℤ)
    (f : ℤ → ℂ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v a b center : ℝ)
    (x : Fin (N + 1) → primes) :
    let slots := movingPatternRegularSlots e n m small slot
    let value := fun i => (x i : ℕ)
    movingOriginalPatternDiagonalObservable e t small slot pattern primes hprimes p g Dq
      slots.get (fun _ => true) s
      (fun x => movingRegularOther (fun i => (x i : ℕ)) outside slots) greg f outside
      childBound pivotBound ψ X lo hi φ G Jleft Jright diagonal u v a b center x =
    complexPrimeInterval 1 0 a b (fun y => complexIntegerInterval 1 0 u v center (fun z =>
      movingOriginalSupportedOuterPair p value outside childBound pivotBound
        (fun _ {_} _ => f) (fun _ {_} _ _ _ _ => 1) g (fun _ => Dq) Finset.univ
        ψ X lo hi φ G Jleft Jright diagonal
        (movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern)
        t ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ *
      (‖primeProductTransform greg (outside.prod * ⌊Real.exp z⌋₊ * ⌊Real.exp y⌋₊)
        (MovingSlotReversal.naturalProduct value slots) s‖ ^ 2 : ℝ))) := by
  dsimp only
  unfold movingOriginalPatternDiagonalObservable
  dsimp only
  apply congrArg (complexPrimeInterval 1 0 a b)
  funext y
  apply congrArg (complexIntegerInterval 1 0 u v center)
  funext z
  exact movingOriginalSupportedOuterPair_regular_product e t small slot pattern
    (fun i => (x i : ℕ)) (fun i => hprimes _ (x i).property) outside p g (fun _ => Dq)
    greg s childBound pivotBound (fun _ {_} _ => f) (fun _ {_} _ _ _ _ => 1)
    ψ X lo hi φ G Jleft Jright diagonal ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingMatchedRegularProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingOriginalSupportedOuterPair_matched_regular_product {B C I : Type*} [Fintype I]
    {N n m : ℕ} (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C) (value : Fin (N + 1) → ℕ)
    (hprime : ∀ i, (value i).Prime) (outside : List ℕ)
    (p : I → ℕ) [∀ i, Fact (p i).Prime]
    (gspec : ∀ i, ZMod (p i) → ℂ) (Dq : Bool → ∀ i, (ZMod (p i))ˣ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (s : ℤ)
    (childBound pivotBound : ℕ → ℕ)
    (F : Bool → {d : ℕ} → MovingSlotData (Fin (N + 1)) d → ℤ → ℂ)
    (E : Bool → {d : ℕ} → MovingSlotData (Fin (N + 1)) d → ℤ → ℤ → ℤ → ℝ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) (XL XR : ℕ) :
    let slots := movingPatternRegularSlots e n m small slot
    let q := fun i : Fin slots.length => value (slots.get i)
    let : ∀ i, Fact (q i).Prime := fun _ => ⟨hprime _⟩
    let T := movingPatternFinBulkData e n m t (fun _ => small) slot perm pattern
    let W := movingOriginalSupportedOuterPair p value outside childBound pivotBound F E gspec Dq
      Finset.univ ψ X lo hi φ G Jleft Jright diagonal T t XL XR
    W * (naturalRegularMultiplier q (fun _ => true) s
      (fun i => (movingRegularOther value outside slots i : ZMod (q i)))
      (fun i => greg (q i)) XL XR : ℂ) =
    W * (‖primeProductTransform greg (outside.prod * XL * XR)
      (MovingSlotReversal.naturalProduct value slots) s‖ ^ 2 : ℝ) := by
  dsimp only
  let T := movingPatternFinBulkData e n m t (fun _ => small) slot perm pattern
  let slots := movingPatternRegularSlots e n m small slot
  let : ∀ i : Fin slots.length, Fact (value (slots.get i)).Prime := fun _ => ⟨hprime _⟩
  by_cases hgood : movingRegularOutsidePairwise value outside (T false)
  · rw [movingPattern_regular_multiplier_eq_primeProduct e t small slot pattern value hprime
      outside greg s XL XR hgood]
  · have hbad : ¬ ∀ b, movingRegularOutsidePairwise value outside (T b) := fun h => hgood (h false)
    have hz := movingOriginalSupportedOuterPair_zero_of_not_regular p value outside childBound
      pivotBound F E gspec Dq Finset.univ ψ X lo hi φ G Jleft Jright diagonal T t hbad XL XR
    change _ * _ = _ * _
    rw [hz, zero_mul, zero_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternMatchedObservable.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap

noncomputable def movingOriginalPatternMatchedObservable {B C J : Type*} [Fintype J]
    {N n m : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m)) (pattern : Bool × MovingSampleIndex n → C)
    (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
    (reg : J → Fin (N + 1)) (active : J → Bool) (sreg : ℤ)
    (other : (Fin (N + 1) → primes) → J → ℤ)
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (f : ℤ → ℂ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v a b center : ℝ)
    (x : Fin (N + 1) → primes) : ℂ := by
  let value := fun i => (x i : ℕ)
  let : ∀ j, Fact (value (reg j)).Prime := fun j => ⟨hprimes _ (x (reg j)).property⟩
  exact complexPrimeInterval 1 0 a b (fun y => complexIntegerInterval 1 0 u v center (fun z =>
    movingOriginalSupportedOuterPair p value outside childBound pivotBound
      (fun _ {_} _ => f) (fun _ {_} _ _ _ _ => 1) g (fun _ => Dq) Finset.univ
      ψ X lo hi φ G Jleft Jright diagonal
      (movingPatternFinBulkData e n m t (fun _ => small) slot perm pattern)
      t ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ *
    (naturalRegularMultiplier (fun j => value (reg j)) active sreg
      (fun j => (other x j : ZMod (value (reg j)))) (fun j => greg (value (reg j)))
      ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ : ℂ)))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternMatchedProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem movingOriginalPatternMatchedObservable_primeProduct {B C : Type*}
    {N n m : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m)) (pattern : Bool × MovingSampleIndex n → C)
    (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (s : ℤ)
    (f : ℤ → ℂ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v a b center : ℝ)
    (x : Fin (N + 1) → primes) :
    let slots := movingPatternRegularSlots e n m small slot
    let value := fun i => (x i : ℕ)
    movingOriginalPatternMatchedObservable e t small slot perm pattern primes hprimes p g Dq
      slots.get (fun _ => true) s
      (fun x => movingRegularOther (fun i => (x i : ℕ)) outside slots) greg f outside
      childBound pivotBound ψ X lo hi φ G Jleft Jright diagonal u v a b center x =
    complexPrimeInterval 1 0 a b (fun y => complexIntegerInterval 1 0 u v center (fun z =>
      movingOriginalSupportedOuterPair p value outside childBound pivotBound
        (fun _ {_} _ => f) (fun _ {_} _ _ _ _ => 1) g (fun _ => Dq) Finset.univ
        ψ X lo hi φ G Jleft Jright diagonal
        (movingPatternFinBulkData e n m t (fun _ => small) slot perm pattern)
        t ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ *
      (‖primeProductTransform greg (outside.prod * ⌊Real.exp z⌋₊ * ⌊Real.exp y⌋₊)
        (MovingSlotReversal.naturalProduct value slots) s‖ ^ 2 : ℝ))) := by
  dsimp only
  unfold movingOriginalPatternMatchedObservable
  dsimp only
  apply congrArg (complexPrimeInterval 1 0 a b)
  funext y
  apply congrArg (complexIntegerInterval 1 0 u v center)
  funext z
  exact movingOriginalSupportedOuterPair_matched_regular_product e t small slot perm pattern
    (fun i => (x i : ℕ)) (fun i => hprimes _ (x i).property) outside p g (fun _ => Dq)
    greg s childBound pivotBound (fun _ {_} _ => f) (fun _ {_} _ _ _ _ => 1)
    ψ X lo hi φ G Jleft Jright diagonal ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSampleDiagonalExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem complexIntegerInterval_sum {I : Type*} (q a : ℕ) (u v G : ℝ)
    (S : Finset I) (F : I → ℝ → ℂ) :
    complexIntegerInterval q a u v G (fun x => ∑ i ∈ S, F i x) =
      ∑ i ∈ S, complexIntegerInterval q a u v G (F i) := by
  unfold complexIntegerInterval
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

theorem complexIntegerInterval_const_mul (q a : ℕ) (u v G : ℝ)
    (c : ℂ) (F : ℝ → ℂ) :
    complexIntegerInterval q a u v G (fun x => c * F x) =
      c * complexIntegerInterval q a u v G F := by
  unfold complexIntegerInterval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact mul_assoc _ _ _


theorem movingCompensatedAverage_diagonal_patterns {A : Type*} [Fintype A]
    (μ : ℕ → A → ℝ) (value : A → ℕ) (n : ℕ)
    (H K : ℝ → ℝ → MovingSampleSlots A n → ℂ)
    (W : ℝ → ℝ → ℂ) (u v r s center : ℝ) :
    letI := sampleSetoidFintype (Bool × MovingSampleIndex n)
    complexPrimeInterval 1 0 r s (fun y => complexIntegerInterval 1 0 u v center (fun x =>
      (movingCompensatedAverage μ value n (H x y) *
        star (movingCompensatedAverage μ value n (K x y))) * W x y)) =
    ∑ eqp : Setoid (Bool × MovingSampleIndex n),
      ∑ z : {z : Quotient eqp → A // Function.Injective z},
        let a := (movingSamplePairCoordinates A n).symm (fun i => z.val (Quotient.mk'' i))
        (internalPatternWeight (fun i => Quotient.mk'' i)
          (fun i => μ (movingSampleTier i.2)) value z.val : ℂ) *
          complexPrimeInterval 1 0 r s (fun y => complexIntegerInterval 1 0 u v center
            (fun x => (H x y a.1 * star (K x y a.2)) * W x y)) := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  simp_rw [movingCompensatedAverage_pair_patterns, Finset.sum_mul,
    complexIntegerInterval_sum, complexPrimeInterval_sum]
  apply Finset.sum_congr rfl
  intro eqp _
  apply Finset.sum_congr rfl
  intro z _
  simp_rw [mul_assoc, complexIntegerInterval_const_mul, complexPrimeInterval_const_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/AtomIntervalRanges.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

noncomputable def atomInterval {I : Type*} (role : I → CopyScheduleRole)
    (lo hi : I → ℕ) (n : ℕ) (v : CopyScheduleAtoms role n) : ScheduleAtomRange role n where
  atoms := [v]
  lower := lo (copyScheduleOrigin n v.val)
  upper := hi (copyScheduleOrigin n v.val)

noncomputable def atomIntervalRanges {I : Type*} [Fintype I] (role : I → CopyScheduleRole)
    (lo hi : I → ℕ) (n : ℕ) : List (ScheduleAtomRange role n) :=
  Finset.univ.toList.map (atomInterval role lo hi n)

theorem atomInterval_holds_iff {I : Type*} (role : I → CopyScheduleRole)
    (lo hi : I → ℕ) (n : ℕ) (v : CopyScheduleAtoms role n) (x : CopyScheduleAtoms role n → ℕ) :
    (atomInterval role lo hi n v).Holds x ↔
      lo (copyScheduleOrigin n v.val) ≤ x v ∧ x v ≤ hi (copyScheduleOrigin n v.val) := by
  simp only [atomInterval, ScheduleAtomRange.Holds, List.map_singleton, List.prod_singleton,
    Set.mem_Icc, Nat.cast_le]

theorem atomIntervalRanges_holds_iff {I : Type*} [Fintype I] (role : I → CopyScheduleRole)
    (lo hi : I → ℕ) (n : ℕ) (x : CopyScheduleAtoms role n → ℕ) :
    (∀ r ∈ atomIntervalRanges role lo hi n, r.Holds x) ↔
      ∀ v, lo (copyScheduleOrigin n v.val) ≤ x v ∧ x v ≤ hi (copyScheduleOrigin n v.val) := by
  constructor
  · intro h v
    apply (atomInterval_holds_iff role lo hi n v x).mp
    apply h
    exact List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩
  · intro h r hr
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
    exact (atomInterval_holds_iff role lo hi n v x).mpr (h v)

theorem atomIntervalRanges_copied {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (lo hi : I → ℕ) (n M : ℕ)
    (u : CopyScheduleY role n → ℕ) (l r : CopyScheduleH role n → ℕ)
    (hL : ∀ a ∈ atomIntervalRanges role lo hi n,
      a.Holds (scheduledInsertedAtoms role n M l u))
    (hR : ∀ a ∈ atomIntervalRanges role lo hi n,
      a.Holds (scheduledInsertedAtoms role n M r u)) :
    ∀ a ∈ atomIntervalRanges role lo hi (n + 1),
      a.Holds (scheduledCopiedAssignment role n u l r) := by
  apply (atomIntervalRanges_holds_iff role lo hi (n + 1) _).mpr
  have hL' := (atomIntervalRanges_holds_iff role lo hi n _).mp hL
  have hR' := (atomIntervalRanges_holds_iff role lo hi n _).mp hR
  intro v
  obtain ⟨j, rfl⟩ := (copyScheduleSurvivorEquiv role n).symm.surjective v
  rcases j with ⟨b, h⟩ | y
  · cases b
    · have hh := hR' ⟨h.val, h.property.1⟩
      change lo (copyScheduleOrigin n h.val) ≤ r h ∧ r h ≤ hi (copyScheduleOrigin n h.val)
      simpa only [scheduledInsertedAtoms_H] using hh
    · have hh := hL' ⟨h.val, h.property.1⟩
      change lo (copyScheduleOrigin n h.val) ≤ l h ∧ l h ≤ hi (copyScheduleOrigin n h.val)
      simpa only [scheduledInsertedAtoms_H] using hh
  · have hh := hL' ⟨y.val, y.property.1⟩
    change lo (copyScheduleOrigin n y.val) ≤ u y ∧ u y ≤ hi (copyScheduleOrigin n y.val)
    simpa only [scheduledInsertedAtoms_Y] using hh


theorem fullAtomTransferWeight_copied_intervals {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (lo hi : I → ℕ)
    (childBound pivotBound : ℕ → ℕ) (leaf : ScheduleAtomState role → ℤ → ℂ)
    (n M : ℕ) (u : CopyScheduleY role n → ℕ) (l r : CopyScheduleH role n → ℕ)
    (t t' : FrequencyTree ℤ n)
    (hL : fullAtomTransferWeight role childBound pivotBound (atomIntervalRanges role lo hi) leaf n
      (scheduledInsertedAtoms role n M l u) t ≠ 0)
    (hR : fullAtomTransferWeight role childBound pivotBound (atomIntervalRanges role lo hi) leaf n
      (scheduledInsertedAtoms role n M r u) t' ≠ 0) :
    ∀ a ∈ atomIntervalRanges role lo hi (n + 1), a.Holds (scheduledCopiedAssignment role n u l r) := by
  exact atomIntervalRanges_copied role lo hi n M u l r
    (fun a ha => fullAtomTransferWeight_top_range role childBound pivotBound _ leaf n _ t hL a ha)
    (fun a ha => fullAtomTransferWeight_top_range role childBound pivotBound _ leaf n _ t' hR a ha)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/AtomIntervalComplexity.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

theorem atomIntervalRanges_singleton {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (lo hi : I → ℕ) (n : ℕ)
    (r : ScheduleAtomRange role n) (hr : r ∈ atomIntervalRanges role lo hi n) :
    r.atoms.length = 1 := by
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
  rfl

theorem atomIntervalRanges_length_le {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (lo hi : I → ℕ) (k n : ℕ) (hn : n ≤ k) :
    (atomIntervalRanges role lo hi n).length ≤ 3 ^ k * Fintype.card I := by
  have he : (atomIntervalRanges role lo hi n).length = Fintype.card (CopyScheduleAtoms role n) := by
    simp only [atomIntervalRanges, List.length_map, Finset.length_toList, Finset.card_univ]
  rw [he]
  exact (copyScheduleAtoms_card_le role n).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 1 ≤ 3) hn))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRegularTemplate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

abbrev MovingRegularSlot (n r m : ℕ) := TreeLeafIndex n × (Fin r ⊕ Fin m)

def movingTemplateBulk (n r m : ℕ) : (TreeLeafIndex n × Fin m) ↪ MovingRegularSlot n r m where
  toFun j := (j.1, .inr j.2)
  inj' := by intro i j h; cases i; cases j; cases h; rfl

noncomputable def movingTemplateSmall (n r m : ℕ) : TreeLeafTuple (List (MovingRegularSlot n r m)) n :=
  bulkSlotLeaves n r (fun j => (j.1, .inl j.2))

theorem movingTemplateSmall_length (n r m : ℕ) :
    MovingLeafLengthLE n (movingTemplateSmall n r m) r := bulkSlotLeaves_length n r _

theorem movingTemplateSmall_not_bulk (n r m : ℕ) :
    ∀ i ∈ flattenMovingSlots n (movingTemplateSmall n r m), i ∉ Set.range (movingTemplateBulk n r m) := by
  intro i hi hbulk
  obtain ⟨j, rfl⟩ := (mem_flatten_bulkSlotLeaves n r _ i).mp hi
  obtain ⟨k, hk⟩ := hbulk
  have hs : (Sum.inr k.2 : Fin r ⊕ Fin m) = .inl j.2 :=
    congrArg (fun z : MovingRegularSlot n r m => z.2) hk
  cases hs

theorem movingRegularSlot_card (n r m : ℕ) :
    Fintype.card (MovingRegularSlot n r m) = 2 ^ n * (r + m) := by
  simp only [MovingRegularSlot, Fintype.card_prod, card_treeLeafIndex, Fintype.card_sum,
    Fintype.card_fin]


def movingReverseTemplate (n r m : ℕ) :
    ((TreeLeafIndex n × Fin 4) ⊕ MovingRegularSlot n r m) ≃ MovingRegularSlot n (4 + r) m where
  toFun
    | .inl (j, i) => (j, .inl (Fin.castAdd r i))
    | .inr (j, .inl i) => (j, .inl (Fin.natAdd 4 i))
    | .inr (j, .inr i) => (j, .inr i)
  invFun
    | (j, .inl i) => Fin.addCases (fun a => .inl (j, a)) (fun b => .inr (j, .inl b)) i
    | (j, .inr i) => .inr (j, .inr i)
  left_inv := by
    intro x
    rcases x with (⟨j, i⟩ | ⟨j, i | i⟩) <;> simp
  right_inv := by
    rintro ⟨j, i | i⟩
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp
    · rfl

@[simp] theorem movingReverseTemplate_bulk (n r m : ℕ) (j : TreeLeafIndex n × Fin m) :
    movingReverseTemplate n r m (.inr (movingTemplateBulk n r m j)) =
      movingTemplateBulk n (4 + r) m j := rfl

@[simp] theorem movingReverseTemplate_compensation (n r m : ℕ) (j : TreeLeafIndex n × Fin 4) :
    movingReverseTemplate n r m (.inl j) = (j.1, .inl (Fin.castAdd r j.2)) := rfl

end Ostmann

end OAI

end
