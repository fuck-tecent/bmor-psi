import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialIntervalZero
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkWeightedErrorRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternGiantSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkPairPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTemplate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopConditions
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopSupport

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeSquareBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap


noncomputable def movingOriginalPrimePairMean {σ I Ω : Type}
    [Fintype σ] [Fintype Ω] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (ν : Ω → ℝ) (small bulk : Ω → TreeLeafTuple (List σ) n)
    (u v r w : ℝ) (l h : FrequencyTree ℤ n) : ℂ :=
  ∑ z, (ν z : ℂ) * complexPrimeInterval 1 0 r w (fun y =>
    complexPrimeInterval 1 0 u v (fun x =>
      movingOriginalSampleAverage q value outside μ childBound pivotBound F g Dq S ψ X lo hi
        φ G n l (small z) (bulk z) ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊ *
      star (movingOriginalSampleAverage q value outside μ childBound pivotBound F g Dq S ψ X lo hi
        φ G n h (small z) (bulk z) ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊)))

section
variable {σ I Ω : Type} [Fintype σ] [Fintype Ω]
  (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
  (μ : ℕ → σ → ℝ) (childBound pivotBound V : ℕ → ℕ)
  (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
  (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
  (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
  (n : ℕ) (ν : Ω → ℝ) (small bulk : Ω → TreeLeafTuple (List σ) n)
  (u v r w : ℝ)

theorem movingFrequencyCoefficient_original_mean_square :
    (∑ s : transferFrequencyRange (V n), ∑ z, (ν z : ℂ) *
      complexPrimeInterval 1 0 r w (fun y => complexPrimeInterval 1 0 u v (fun x =>
        (‖movingFrequencyCoefficient value outside μ childBound pivotBound V
          (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G n s.val
          (small z) (bulk z) ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊‖ ^ 2 : ℂ)))) =
    ∑ s : transferFrequencyRange (V n), ∑ a : MovingDescendantFrequencyIndex V n,
      ∑ b : MovingDescendantFrequencyIndex V n,
        movingOriginalPrimePairMean q value outside μ childBound pivotBound F g Dq S ψ X lo hi
          φ G n ν small bulk u v r w
          (movingRootedFrequencyTree V n s.val a) (movingRootedFrequencyTree V n s.val b) := by
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [movingFrequencyCoefficient_original_prime_square, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  rfl


theorem movingFrequencyCoefficient_original_arithmetic_budget
    (hV : Monotone V) (hF : ∀ d (T : MovingSlotData σ d), F T 0 = 0)
    (D K err : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hdiv : ∀ a : ℕ, a ≠ 0 → a ≤ V n ^ 2 → (a.divisors.card : ℝ) ≤ D) :
    let M := movingOriginalPrimePairMean q value outside μ childBound pivotBound F g Dq S
      ψ X lo hi φ G n ν small bulk u v r w
    (∀ t : FrequencyTree (((transferFrequencyRange (V n)).erase 0) ×
        ((transferFrequencyRange (V n)).erase 0)) n,
      ‖M (frequencyTreeMap Subtype.val n
          (frequencyPairProjection ((transferFrequencyRange (V n)).erase 0) n false t))
        (frequencyTreeMap Subtype.val n
          (frequencyPairProjection ((transferFrequencyRange (V n)).erase 0) n true t))‖ ≤
      err + K * (frequencyLeafWeight (pairedFrequencyLeaf ((transferFrequencyRange (V n)).erase 0)
        (V 0)) n t * ((frequencySplitList ((transferFrequencyRange (V n)).erase 0) n t).map
          (pairFrequencySupportBound D)).prod)) →
    ‖∑ s : transferFrequencyRange (V n), ∑ z, (ν z : ℂ) *
      complexPrimeInterval 1 0 r w (fun y => complexPrimeInterval 1 0 u v (fun x =>
        (‖movingFrequencyCoefficient value outside μ childBound pivotBound V
          (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G n s.val
          (small z) (bulk z) ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊‖ ^ 2 : ℂ)))‖ ≤
      (Fintype.card (FrequencyTree (((transferFrequencyRange (V n)).erase 0) ×
        ((transferFrequencyRange (V n)).erase 0)) n) : ℝ) * err +
        K * ((8 * D ^ 4 * (1 + Real.log (V n)) ^ 3) ^ (2 ^ n - 1) *
          (2 * (V 0 : ℝ)) ^ (2 * 2 ^ n)) := by
  intro M hpoint
  have hzL (a : ScheduledFrequencyIndex V n) (t : FrequencyTree ℤ n)
      (ha : ¬ ∀ s ∈ allFrequencyList n (scheduledFrequencyHistory V n a), s ≠ 0) :
      M (scheduledFrequencyHistory V n a) t = 0 := by
    dsimp only [M, movingOriginalPrimePairMean]
    simp_rw [movingOriginalSampleAverage_zero_frequency q value outside μ childBound pivotBound
      F hF g Dq S ψ X lo hi φ G n _ _ _ _ _ ha, zero_mul]
    simp only [complexPrimeInterval, zero_mul, ite_self, Finset.sum_const_zero, mul_zero]
  have hzR (t : FrequencyTree ℤ n) (a : ScheduledFrequencyIndex V n)
      (ha : ¬ ∀ s ∈ allFrequencyList n (scheduledFrequencyHistory V n a), s ≠ 0) :
      M t (scheduledFrequencyHistory V n a) = 0 := by
    dsimp only [M, movingOriginalPrimePairMean]
    simp_rw [movingOriginalSampleAverage_zero_frequency q value outside μ childBound pivotBound
      F hF g Dq S ψ X lo hi φ G n _ _ _ _ _ ha, star_zero, mul_zero]
    simp only [complexPrimeInterval, zero_mul, ite_self, Finset.sum_const_zero, mul_zero]
  have hb := paired_scheduled_frequency_budget V hV n D K err hD hK hdiv
    (fun a b => ‖M a b‖) (fun _ _ => norm_nonneg _)
    (fun a t ha => by rw [hzL a t ha, norm_zero])
    (fun t a ha => by rw [hzR t a ha, norm_zero]) hpoint
  rw [movingFrequencyCoefficient_original_mean_square q value outside μ childBound pivotBound V
    F g Dq S ψ X lo hi φ G n ν small bulk u v r w]
  have hs := same_root_scheduled_pair_sum_le V n
    (fun a b => ‖M (scheduledFrequencyHistory V n a) (scheduledFrequencyHistory V n b)‖)
    (fun _ _ => norm_nonneg _)
  have hh (s : transferFrequencyRange (V n)) (a : MovingDescendantFrequencyIndex V n) :
      scheduledFrequencyHistory V n ((scheduledFrequencyRootEquiv V n).symm (s, a)) =
        movingRootedFrequencyTree V n s.val a := by
    rw [scheduledFrequencyRootEquiv_history, Equiv.apply_symm_apply]
  simp_rw [hh] at hs
  apply le_trans _ (hs.trans hb)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro s _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  exact norm_sum_le _ _

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalPatternMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingOriginalPairPrimeKernel {σ I B : Type} {n : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (childBound pivotBound : ℕ → ℕ)
    (F : {d : ℕ} → MovingSlotData σ d → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (t : Bool → FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List B) n)
    (u v r w : ℝ) (y : B → σ) (a : MovingSampleSlots σ n × MovingSampleSlots σ n) : ℂ :=
  let H := fun b XL XR =>
    let T := buildMovingSlotData n (t b) (treeLeafMap (List.map y) n small)
      (treeLeafMap (List.map y) n bulk) (if b then a.2 else a.1)
    movingSupportedWeight value outside T XL XR
      (movingOriginalGiantWeight q value childBound pivotBound F (fun _ _ _ _ => 1)
        g Dq S ψ X lo hi φ G T (t b) XL XR)
  complexPrimeInterval 1 0 r w (fun y => complexPrimeInterval 1 0 u v (fun x =>
    H false ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊ * star (H true ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊)))

noncomputable def movingOriginalPatternPrimeObservable {σ I B C : Type}
    {N n : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (pattern : Bool × MovingSampleIndex n → C)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (childBound pivotBound : ℕ → ℕ)
    (F : {d : ℕ} → MovingSlotData σ d → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (t : Bool → FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List B) n)
    (u v r w : ℝ) (x : Fin (N + 1) → σ) : ℂ :=
  movingOriginalPairPrimeKernel q value outside childBound pivotBound F g Dq S
    ψ X lo hi φ G t small bulk u v r w (fun b => x (e.symm (.inl b)))
    ((movingSamplePairCoordinates σ n).symm (fun i => x (e.symm (.inr (pattern i)))))

theorem moving_external_pattern_mean {σ B : Type} [Fintype σ] [Fintype B]
    (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ) (value : σ → ℕ) (n : ℕ)
    (H : (B → σ) → (MovingSampleSlots σ n × MovingSampleSlots σ n) → ℂ) :
    let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
    ∀ (N : Setoid (Bool × MovingSampleIndex n) → ℕ)
      (e : ∀ s : Setoid (Bool × MovingSampleIndex n), Fin (N s + 1) ≃ B ⊕ Quotient s),
    (∑ y : B → σ, ((∏ b, ν b (y b) : ℝ) : ℂ) *
      ∑ s : Setoid (Bool × MovingSampleIndex n),
        ∑ z : {z : Quotient s → σ // Function.Injective z},
          (internalPatternWeight (fun i => Quotient.mk'' i)
            (fun i => μ (movingSampleTier i.2)) value z.val : ℂ) *
          H y ((movingSamplePairCoordinates σ n).symm (fun i => z.val (Quotient.mk'' i)))) =
    ∑ s : Setoid (Bool × MovingSampleIndex n), ∑ x : Fin (N s + 1) → σ,
      movingOriginalPatternWeight (e s) μ ν value n (fun i => Quotient.mk'' i)
        (fun x => H (fun b => x ((e s).symm (.inl b)))
          ((movingSamplePairCoordinates σ n).symm
            (fun i => x ((e s).symm (.inr (Quotient.mk'' i)))))) x := by
  dsimp only
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  intro N e
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  let obs := fun x : Fin (N s + 1) → σ => H (fun b => x ((e s).symm (.inl b)))
    ((movingSamplePairCoordinates σ n).symm (fun i => x ((e s).symm (.inr (Quotient.mk'' i)))))
  have heq := movingOriginalPattern_sum_fin (e s) μ ν value n (fun i => Quotient.mk'' i) obs
  dsimp only [obs] at heq
  simp only [finite_univ_canonical] at heq ⊢
  unfold movingOriginalPatternWeight
  simp only [finite_univ_canonical] at heq ⊢
  refine Eq.trans ?_ heq
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, mul_assoc]


theorem movingOriginalPrimePairMean_patterns {σ I B : Type}
    [Fintype σ] [Fintype B]
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ) (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List B) n)
    (u v r w : ℝ) :
    let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
    ∀ (N : Setoid (Bool × MovingSampleIndex n) → ℕ)
      (e : ∀ s : Setoid (Bool × MovingSampleIndex n), Fin (N s + 1) ≃ B ⊕ Quotient s),
    movingOriginalPrimePairMean q value outside μ childBound pivotBound F g Dq S ψ X lo hi
      φ G n (fun y : B → σ => ∏ b, ν b (y b))
      (fun y => treeLeafMap (List.map y) n small)
      (fun y => treeLeafMap (List.map y) n bulk) u v r w (t false) (t true) =
    ∑ s : Setoid (Bool × MovingSampleIndex n), ∑ x : Fin (N s + 1) → σ,
      movingOriginalPatternWeight (e s) μ ν value n (fun i => Quotient.mk'' i)
        (movingOriginalPatternPrimeObservable (e s) (fun i => Quotient.mk'' i)
          q value outside childBound pivotBound F g Dq S ψ X lo hi φ G t small bulk u v r w) x := by
  dsimp only
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  intro N e
  let H := movingOriginalPairPrimeKernel q value outside childBound pivotBound F g Dq S
    ψ X lo hi φ G t small bulk u v r w
  have hpair (y : B → σ) := movingOriginal_prime_pair_patterns q value outside μ
    childBound pivotBound (fun _ => F) g (fun _ => Dq) S ψ X lo hi φ G n t
    (fun _ => treeLeafMap (List.map y) n small)
    (fun _ => treeLeafMap (List.map y) n bulk) u v r w
  dsimp only at hpair
  have hexp : movingOriginalPrimePairMean q value outside μ childBound pivotBound F g Dq S
      ψ X lo hi φ G n (fun y : B → σ => ∏ b, ν b (y b))
      (fun y => treeLeafMap (List.map y) n small)
      (fun y => treeLeafMap (List.map y) n bulk) u v r w (t false) (t true) =
    ∑ y : B → σ, ((∏ b, ν b (y b) : ℝ) : ℂ) *
      ∑ s : Setoid (Bool × MovingSampleIndex n),
        ∑ z : {z : Quotient s → σ // Function.Injective z},
          (internalPatternWeight (fun i => Quotient.mk'' i)
            (fun i => μ (movingSampleTier i.2)) value z.val : ℂ) *
          H y ((movingSamplePairCoordinates σ n).symm (fun i => z.val (Quotient.mk'' i))) := by
    unfold movingOriginalPrimePairMean
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    exact hpair y
  rw [hexp]
  exact moving_external_pattern_mean μ ν value n H N e

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternPrimeRelabel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingPatternFinData_evaluate {σ B C : Type*} {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C) (x : Fin (N + 1) → σ) (b : Bool) :
    (movingPatternFinData e n t small bulk pattern b).map x =
      buildMovingSlotData n (t b)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n (small b))
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n (bulk b))
        (movingPatternSamples σ n (fun i => x (e.symm (.inr (pattern i)))) b) := by
  rw [movingPatternFinData_build, buildMovingSlotData_map]
  simp only [movingPatternFiniteSmall, treeLeafMap_list_comp, movingPatternFiniteSamples,
    movingPatternSamples_map]
  rfl


noncomputable def movingPatternSupportedPrimeTerm {σ I B C : Type}
    {N n : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (pattern : Bool × MovingSampleIndex n → C)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (childBound pivotBound : ℕ → ℕ)
    (F : {d : ℕ} → MovingSlotData σ d → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (t : Bool → FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List B) n)
    (x : Fin (N + 1) → σ) (b : Bool) (XL XR : ℕ) : ℂ :=
  let T := movingPatternFinData e n t (fun _ => small) (fun _ => bulk) pattern b
  movingSupportedWeight (value ∘ x) outside T XL XR
    (movingOriginalGiantWeight q (value ∘ x) childBound pivotBound
      (fun T => F (T.map x)) (fun _ _ _ _ => 1) g Dq S ψ X lo hi φ G T (t b) XL XR)

theorem movingOriginalPatternPrimeObservable_fin {σ I B C : Type}
    {N n : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (pattern : Bool × MovingSampleIndex n → C)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (childBound pivotBound : ℕ → ℕ)
    (F : {d : ℕ} → MovingSlotData σ d → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (t : Bool → FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List B) n)
    (u v r w : ℝ) (x : Fin (N + 1) → σ) :
    movingOriginalPatternPrimeObservable e pattern q value outside childBound pivotBound F g Dq S
      ψ X lo hi φ G t small bulk u v r w x =
    complexPrimeInterval 1 0 r w (fun y => complexPrimeInterval 1 0 u v (fun z =>
      movingPatternSupportedPrimeTerm e pattern q value outside childBound pivotBound F g Dq S
        ψ X lo hi φ G t small bulk x false ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ *
      star (movingPatternSupportedPrimeTerm e pattern q value outside childBound pivotBound F g Dq S
        ψ X lo hi φ G t small bulk x true ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊))) := by
  have hterm (b : Bool) (XL XR : ℕ) :
      let T := buildMovingSlotData n (t b)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n small)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n bulk)
        (movingPatternSamples σ n (fun i => x (e.symm (.inr (pattern i)))) b)
      movingSupportedWeight value outside T XL XR
        (movingOriginalGiantWeight q value childBound pivotBound F (fun _ _ _ _ => 1)
          g Dq S ψ X lo hi φ G T (t b) XL XR) =
      movingPatternSupportedPrimeTerm e pattern q value outside childBound pivotBound F g Dq S
        ψ X lo hi φ G t small bulk x b XL XR := by
    dsimp only
    rw [← movingPatternFinData_evaluate e t (fun _ => small) (fun _ => bulk) pattern x b,
      movingOriginalGiantWeight_map, movingSupportedWeight_map]
    rfl
  unfold movingOriginalPatternPrimeObservable movingOriginalPairPrimeKernel
  change complexPrimeInterval 1 0 r w (fun y => complexPrimeInterval 1 0 u v (fun z =>
    _ * star _)) = _
  simp_rw [← hterm]
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalDiagonalMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingExternalDiagonalWeight {σ B : Type*} {n : ℕ}
    (value : σ → ℕ) (outside : List ℕ) (small bulk : TreeLeafTuple (List B) n)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ)
    (φ : ℝ → ℝ) (Jleft Jright : ℝ) (diagonal : Bool)
    (y : B → σ) (x z : ℝ) : ℂ :=
  let XL := ⌊Real.exp x⌋₊
  let XR := ⌊Real.exp z⌋₊
  (giantOuterWeight φ Jleft Jright diagonal XL XR : ℂ) *
    (‖primeProductTransform greg (outside.prod * XL * XR)
      (MovingSlotReversal.naturalProduct (value ∘ y)
        (flattenMovingSlots n small ++ flattenMovingSlots n bulk)) sreg‖ ^ 2 : ℝ)

noncomputable def movingOriginalDiagonalKernel {σ I B : Type*} {n : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (childBound pivotBound : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (t : Bool → FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List B) n)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ)
    (y : B → σ) (a : MovingSampleSlots σ n × MovingSampleSlots σ n) : ℂ :=
  let H := fun b XL XR =>
    let T := buildMovingSlotData n (t b) (treeLeafMap (List.map y) n small)
      (treeLeafMap (List.map y) n bulk) (if b then a.2 else a.1)
    movingSupportedWeight value outside T XL XR
      (movingOriginalGiantWeight q value childBound pivotBound (fun _ => f)
        (fun _ _ _ _ => 1) g Dq S ψ X lo hi φ G T (t b) XL XR)
  complexPrimeInterval 1 0 r w (fun z => complexIntegerInterval 1 0 u v center (fun x =>
    (H false ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ *
      star (H true ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)) *
      movingExternalDiagonalWeight value outside small bulk greg sreg φ Jleft Jright diagonal y x z))

noncomputable def movingOriginalDiagonalMean {σ I B : Type*}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List B) n)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ) : ℂ :=
  ∑ y : B → σ, ((∏ b, ν b (y b) : ℝ) : ℂ) *
    complexPrimeInterval 1 0 r w (fun z => complexIntegerInterval 1 0 u v center (fun x =>
      (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
        g Dq S ψ X lo hi φ G n (t false) (treeLeafMap (List.map y) n small)
        (treeLeafMap (List.map y) n bulk) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ *
      star (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
        g Dq S ψ X lo hi φ G n (t true) (treeLeafMap (List.map y) n small)
        (treeLeafMap (List.map y) n bulk) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)) *
      movingExternalDiagonalWeight value outside small bulk greg sreg φ Jleft Jright diagonal y x z))

theorem movingOriginalDiagonalMean_patterns {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List B) n)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ)
    (N : Setoid (Bool × MovingSampleIndex n) → ℕ)
    (e : ∀ s : Setoid (Bool × MovingSampleIndex n), Fin (N s + 1) ≃ B ⊕ Quotient s) :
    let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
    movingOriginalDiagonalMean q value outside μ ν childBound pivotBound f g Dq S
      ψ X lo hi φ G n t small bulk greg sreg Jleft Jright diagonal u v r w center =
    ∑ s : Setoid (Bool × MovingSampleIndex n), ∑ x : Fin (N s + 1) → σ,
      movingOriginalPatternWeight (e s) μ ν value n (fun i => Quotient.mk'' i)
        (fun x => movingOriginalDiagonalKernel q value outside childBound pivotBound f g Dq S
          ψ X lo hi φ G t small bulk greg sreg Jleft Jright diagonal u v r w center
          (fun b => x ((e s).symm (.inl b)))
          ((movingSamplePairCoordinates σ n).symm
            (fun i => x ((e s).symm (.inr (Quotient.mk'' i)))))) x := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  dsimp only
  let H := movingOriginalDiagonalKernel q value outside childBound pivotBound f g Dq S
    ψ X lo hi φ G t small bulk greg sreg Jleft Jright diagonal u v r w center
  have hpair (y : B → σ) :
      complexPrimeInterval 1 0 r w (fun z => complexIntegerInterval 1 0 u v center (fun x =>
        (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
          g Dq S ψ X lo hi φ G n (t false) (treeLeafMap (List.map y) n small)
          (treeLeafMap (List.map y) n bulk) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ *
        star (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
          g Dq S ψ X lo hi φ G n (t true) (treeLeafMap (List.map y) n small)
          (treeLeafMap (List.map y) n bulk) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)) *
        movingExternalDiagonalWeight value outside small bulk greg sreg φ Jleft Jright diagonal y x z)) =
      ∑ s : Setoid (Bool × MovingSampleIndex n),
        ∑ a : {a : Quotient s → σ // Function.Injective a},
          (internalPatternWeight (fun i => Quotient.mk'' i)
            (fun i => μ (movingSampleTier i.2)) value a.val : ℂ) *
          H y ((movingSamplePairCoordinates σ n).symm (fun i => a.val (Quotient.mk'' i))) := by
    simp_rw [movingOriginalSampleAverage_compensated]
    exact movingCompensatedAverage_diagonal_patterns μ value n _ _ _ u v r w center
  unfold movingOriginalDiagonalMean
  simp_rw [hpair]
  exact moving_external_pattern_mean μ ν value n H N e

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalDiagonalPatterns.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingPatternRegularSlots_eq_map {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (small : TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) :
    movingPatternRegularSlots e n m small slot =
      (flattenMovingSlots n small ++ flattenMovingSlots n (bulkSlotLeaves n m slot)).map
        (fun b => e.symm (.inl b)) := by
  unfold movingPatternRegularSlots movingPatternFiniteSmall
  change _ ++ flattenMovingSlots n
    (bulkSlotLeaves n m ((fun b => e.symm (.inl b)) ∘ slot)) = _
  rw [← bulkSlotLeaves_map, flattenMovingSlots_map, flattenMovingSlots_map, List.map_append]

theorem movingOriginalDiagonalKernel_fin {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (pattern : Bool × MovingSampleIndex n → C)
    (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ)
    (f : ℤ → ℂ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v a b center : ℝ)
    (x : Fin (N + 1) → primes) :
    movingOriginalDiagonalKernel p (fun q : primes => (q : ℕ)) outside
      childBound pivotBound f g Dq Finset.univ ψ X lo hi φ G t small
      (bulkSlotLeaves n m slot) greg sreg Jleft Jright diagonal u v a b center
      (fun j => x (e.symm (.inl j)))
      ((movingSamplePairCoordinates primes n).symm
        (fun i => x (e.symm (.inr (pattern i))))) =
    movingOriginalPatternDiagonalObservable e t small slot pattern primes hprimes p g Dq
      (movingPatternRegularSlots e n m small slot).get (fun _ => true) sreg
      (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
        (movingPatternRegularSlots e n m small slot)) greg f outside childBound pivotBound
      ψ X lo hi φ G Jleft Jright diagonal u v a b center x := by
  have heval (side : Bool) :
      (movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern side).map x =
      buildMovingSlotData n (t side)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n small)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n (bulkSlotLeaves n m slot))
        (movingPatternSamples primes n (fun i => x (e.symm (.inr (pattern i)))) side) := by
    have hbulk : movingPatternBulkLeaves n m slot (Equiv.refl _) =
        fun _ => bulkSlotLeaves n m slot := by
      funext b
      cases b <;> rfl
    rw [movingPatternFinBulkData, hbulk]
    exact movingPatternFinData_evaluate e t (fun _ => small)
      (fun _ => bulkSlotLeaves n m slot) pattern x side
  have hterm (side : Bool) (XL XR : ℕ) :
      let T := buildMovingSlotData n (t side)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n small)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n (bulkSlotLeaves n m slot))
        (movingPatternSamples primes n (fun i => x (e.symm (.inr (pattern i)))) side)
      movingSupportedWeight (fun q : primes => (q : ℕ)) outside T XL XR
        (movingOriginalGiantWeight p (fun q : primes => (q : ℕ)) childBound pivotBound
          (fun _ => f) (fun _ _ _ _ => 1) g Dq Finset.univ ψ X lo hi φ G T (t side) XL XR) =
      movingSupportedWeight (fun i => (x i : ℕ)) outside
        (movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern side) XL XR
        (movingOriginalGiantWeight p (fun i => (x i : ℕ)) childBound pivotBound
          (fun _ => f) (fun _ _ _ _ => 1) g Dq Finset.univ ψ X lo hi φ G
          (movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern side)
          (t side) XL XR) := by
    dsimp only
    rw [← heval side, movingOriginalGiantWeight_map, movingSupportedWeight_map]
    rfl
  have hprod : MovingSlotReversal.naturalProduct (fun i => (x i : ℕ))
      (movingPatternRegularSlots e n m small slot) =
      MovingSlotReversal.naturalProduct (fun j => (x (e.symm (.inl j)) : ℕ))
        (flattenMovingSlots n small ++ flattenMovingSlots n (bulkSlotLeaves n m slot)) := by
    rw [movingPatternRegularSlots_eq_map, MovingSlotReversal.naturalProduct_map]
    rfl
  rw [movingOriginalPatternDiagonalObservable_primeProduct]
  unfold movingOriginalDiagonalKernel
  dsimp only
  rw [← movingPatternSamples_pair]
  dsimp only
  apply congrArg (complexPrimeInterval 1 0 a b)
  funext y
  apply congrArg (complexIntegerInterval 1 0 u v center)
  funext z
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [hterm false, hterm true]
  unfold movingExternalDiagonalWeight movingOriginalSupportedOuterPair
  dsimp only
  rw [hprod]
  exact (mul_assoc _ _ _).symm

set_option maxHeartbeats 2000000 in
theorem movingOriginalDiagonalMean_finite_patterns {B : Type} [Fintype B]
    {n m : ℕ} (t : Bool → FrequencyTree ℤ n)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (μ : ℕ → primes → ℝ) (ν : B → primes → ℝ)
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ)
    (f : ℤ → ℂ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v a b center : ℝ)
    (N : Setoid (Bool × MovingSampleIndex n) → ℕ)
    (e : ∀ s : Setoid (Bool × MovingSampleIndex n), Fin (N s + 1) ≃ B ⊕ Quotient s) :
    let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
    movingOriginalDiagonalMean p (fun q : primes => (q : ℕ)) outside μ ν childBound pivotBound
      f g Dq Finset.univ ψ X lo hi φ G n t small (bulkSlotLeaves n m slot) greg sreg
      Jleft Jright diagonal u v a b center =
      ∑ s : Setoid (Bool × MovingSampleIndex n), ∑ x : Fin (N s + 1) → primes,
        movingOriginalPatternWeight (e s) μ ν (fun q : primes => (q : ℕ)) n
          (fun i => Quotient.mk'' i)
          (movingOriginalPatternDiagonalObservable (e s) t small slot (fun i => Quotient.mk'' i)
            primes hprimes p g Dq (movingPatternRegularSlots (e s) n m small slot).get
            (fun _ => true) sreg (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
              (movingPatternRegularSlots (e s) n m small slot)) greg f outside childBound pivotBound
            ψ X lo hi φ G Jleft Jright diagonal u v a b center) x := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  dsimp only
  have hpatterns := movingOriginalDiagonalMean_patterns p (fun q : primes => (q : ℕ)) outside μ ν
    childBound pivotBound f g Dq Finset.univ ψ X lo hi φ G n t small (bulkSlotLeaves n m slot)
    greg sreg Jleft Jright diagonal u v a b center N e
  refine Eq.trans hpatterns ?_
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro x _
  have hguard (H₁ H₂ : (Fin (N s + 1) → primes) → ℂ) (hH : H₁ x = H₂ x) :
      movingPatternInjectionGuard (e s) H₁ x = movingPatternInjectionGuard (e s) H₂ x := by
    unfold movingPatternInjectionGuard
    split_ifs
    · exact hH
    · rfl
  have hkernel :=
    movingOriginalDiagonalKernel_fin (e s) t small slot (fun i => Quotient.mk'' i) primes hprimes
      p g Dq greg sreg f outside childBound pivotBound ψ X lo hi φ G Jleft Jright diagonal u v a b
      center x
  unfold movingOriginalPatternWeight
  exact congrArg (fun z : ℂ => _ * z)
    (hguard
      (fun y : Fin (N s + 1) → primes =>
        movingOriginalDiagonalKernel p (fun q : primes => (q : ℕ)) outside childBound pivotBound
          f g Dq Finset.univ ψ X lo hi φ G t small (bulkSlotLeaves n m slot) greg sreg Jleft
          Jright diagonal u v a b center (fun b => y ((e s).symm (.inl b)))
          ((movingSamplePairCoordinates primes n).symm
            (fun i => y ((e s).symm (.inr (Quotient.mk'' i))))))
      (movingOriginalPatternDiagonalObservable (e s) t small slot (fun i => Quotient.mk'' i)
        primes hprimes p g Dq (movingPatternRegularSlots (e s) n m small slot).get
        (fun _ => true) sreg (fun y => movingRegularOther (fun i => (y i : ℕ)) outside
          (movingPatternRegularSlots (e s) n m small slot)) greg f outside childBound pivotBound
        ψ X lo hi φ G Jleft Jright diagonal u v a b center)
      hkernel)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalEnergyPatterns.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap


theorem movingFrequencyCoefficient_original_pattern_bound {σ I B : Type}
    [Fintype σ] [Fintype B]
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (F : {d : ℕ} → MovingSlotData σ d → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (small bulk : TreeLeafTuple (List B) n) (u v r w : ℝ)
    (hV : Monotone V) (hF : ∀ d (T : MovingSlotData σ d), F T 0 = 0)
    (N : Setoid (Bool × MovingSampleIndex n) → ℕ)
    (e : ∀ s : Setoid (Bool × MovingSampleIndex n), Fin (N s + 1) ≃ B ⊕ Quotient s) :
    let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
    let Sfreq := (transferFrequencyRange (V n)).erase 0
    let term := fun (t : FrequencyTree (Sfreq × Sfreq) n) (s : Setoid (Bool × MovingSampleIndex n)) =>
      ∑ x : Fin (N s + 1) → σ,
        movingOriginalPatternWeight (e s) μ ν value n (fun i => Quotient.mk'' i)
          (movingOriginalPatternPrimeObservable (e s) (fun i => Quotient.mk'' i) q value
            outside childBound pivotBound F g Dq S ψ X lo hi φ G
            (fun side => frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n side t))
            small bulk u v r w) x
    ‖∑ a : transferFrequencyRange (V n), ∑ z : B → σ, ((∏ b, ν b (z b) : ℝ) : ℂ) *
      complexPrimeInterval 1 0 r w (fun y => complexPrimeInterval 1 0 u v (fun x =>
        (‖movingFrequencyCoefficient value outside μ childBound pivotBound V
          (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G n a.val
          (treeLeafMap (List.map z) n small) (treeLeafMap (List.map z) n bulk)
          ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊‖ ^ 2 : ℂ)))‖ ≤
      ∑ t : FrequencyTree (Sfreq × Sfreq) n, ∑ s : Setoid (Bool × MovingSampleIndex n), ‖term t s‖ := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  dsimp only
  let Sfreq := (transferFrequencyRange (V n)).erase 0
  let M := movingOriginalPrimePairMean q value outside μ childBound pivotBound F g Dq S
    ψ X lo hi φ G n (fun z : B → σ => ∏ b, ν b (z b))
    (fun z => treeLeafMap (List.map z) n small)
    (fun z => treeLeafMap (List.map z) n bulk) u v r w
  have hzL (a : ScheduledFrequencyIndex V n) (t : FrequencyTree ℤ n)
      (ha : ¬ ∀ s ∈ allFrequencyList n (scheduledFrequencyHistory V n a), s ≠ 0) :
      M (scheduledFrequencyHistory V n a) t = 0 := by
    dsimp only [M, movingOriginalPrimePairMean]
    simp_rw [movingOriginalSampleAverage_zero_frequency q value outside μ childBound pivotBound
      F hF g Dq S ψ X lo hi φ G n _ _ _ _ _ ha, zero_mul]
    simp only [complexPrimeInterval, zero_mul, ite_self, Finset.sum_const_zero, mul_zero]
  have hzR (t : FrequencyTree ℤ n) (a : ScheduledFrequencyIndex V n)
      (ha : ¬ ∀ s ∈ allFrequencyList n (scheduledFrequencyHistory V n a), s ≠ 0) :
      M t (scheduledFrequencyHistory V n a) = 0 := by
    dsimp only [M, movingOriginalPrimePairMean]
    simp_rw [movingOriginalSampleAverage_zero_frequency q value outside μ childBound pivotBound
      F hF g Dq S ψ X lo hi φ G n _ _ _ _ _ ha, star_zero, mul_zero]
    simp only [complexPrimeInterval, zero_mul, ite_self, Finset.sum_const_zero, mul_zero]
  have hs := same_root_scheduled_pair_sum_le V n
    (fun a b => ‖M (scheduledFrequencyHistory V n a) (scheduledFrequencyHistory V n b)‖)
    (fun _ _ => norm_nonneg _)
  have hh (a : transferFrequencyRange (V n)) (b : MovingDescendantFrequencyIndex V n) :
      scheduledFrequencyHistory V n ((scheduledFrequencyRootEquiv V n).symm (a, b)) =
        movingRootedFrequencyTree V n a.val b := by
    rw [scheduledFrequencyRootEquiv_history, Equiv.apply_symm_apply]
  simp_rw [hh] at hs
  have he := paired_scheduled_history_sum_le V hV n (fun a b => ‖M a b‖)
    (fun _ _ => norm_nonneg _) (fun a t ha => by rw [hzL a t ha, norm_zero])
    (fun t a ha => by rw [hzR t a ha, norm_zero])
  rw [movingFrequencyCoefficient_original_mean_square q value outside μ childBound pivotBound V
    F g Dq S ψ X lo hi φ G n (fun z : B → σ => ∏ b, ν b (z b))
    (fun z => treeLeafMap (List.map z) n small) (fun z => treeLeafMap (List.map z) n bulk) u v r w]
  apply le_trans _ (hs.trans (he.trans ?_))
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro a _
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro b _
    exact norm_sum_le _ _
  · apply Finset.sum_le_sum
    intro t _
    have hpatterns := movingOriginalPrimePairMean_patterns q value outside μ ν childBound
      pivotBound F g Dq S ψ X lo hi φ G n
      (fun side => frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n side t))
      small bulk u v r w N e
    change M _ _ = _ at hpatterns
    split_ifs
    · rw [hpatterns]
      exact norm_sum_le _ _
    · exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalDiagonalEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem frequencyRoot_movingRootedFrequencyTree (V : ℕ → ℕ) (n : ℕ)
    (s : ℤ) (a : MovingDescendantFrequencyIndex V n) :
    frequencyRoot n (movingRootedFrequencyTree V n s a) = s := by
  cases n <;> rfl

noncomputable def movingOriginalDiagonalEnergy {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (small bulk : TreeLeafTuple (List B) n)
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ) : ℂ :=
  ∑ s : transferFrequencyRange (V n), ∑ y : B → σ, ((∏ b, ν b (y b) : ℝ) : ℂ) *
    complexPrimeInterval 1 0 r w (fun z => complexIntegerInterval 1 0 u v center (fun x =>
      (‖movingFrequencyCoefficient value outside μ childBound pivotBound V
        (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G n s.val
        (treeLeafMap (List.map y) n small) (treeLeafMap (List.map y) n bulk)
        ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊‖ ^ 2 : ℂ) *
      movingExternalDiagonalWeight value outside small bulk greg s.val φ Jleft Jright diagonal y x z))

theorem movingOriginalDiagonalEnergy_eq {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (small bulk : TreeLeafTuple (List B) n)
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ) :
    movingOriginalDiagonalEnergy q value outside μ ν childBound pivotBound V f g Dq S
      ψ X lo hi φ G n small bulk greg Jleft Jright diagonal u v r w center =
    ∑ s : transferFrequencyRange (V n), ∑ a : MovingDescendantFrequencyIndex V n,
      ∑ b : MovingDescendantFrequencyIndex V n,
        movingOriginalDiagonalMean q value outside μ ν childBound pivotBound f g Dq S
          ψ X lo hi φ G n (fun side => if side then movingRootedFrequencyTree V n s.val b
            else movingRootedFrequencyTree V n s.val a)
          small bulk greg s.val Jleft Jright diagonal u v r w center := by
  unfold movingOriginalDiagonalEnergy
  apply Finset.sum_congr rfl
  intro s _
  have heq (y : B → σ) (x z : ℝ) :
      (‖movingFrequencyCoefficient value outside μ childBound pivotBound V
        (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G n s.val
        (treeLeafMap (List.map y) n small) (treeLeafMap (List.map y) n bulk)
        ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊‖ ^ 2 : ℂ) =
      ∑ a : MovingDescendantFrequencyIndex V n, ∑ b : MovingDescendantFrequencyIndex V n,
        movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
          g Dq S ψ X lo hi φ G n (movingRootedFrequencyTree V n s.val a)
          (treeLeafMap (List.map y) n small) (treeLeafMap (List.map y) n bulk)
          ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ *
        star (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
          g Dq S ψ X lo hi φ G n (movingRootedFrequencyTree V n s.val b)
          (treeLeafMap (List.map y) n small) (treeLeafMap (List.map y) n bulk)
          ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊) := by
    rw [movingFrequencyCoefficient_original, Complex.star_def, ← Complex.mul_conj']
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [heq, Finset.sum_mul, complexIntegerInterval_sum, complexPrimeInterval_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  rfl

theorem movingOriginalDiagonalMean_zero_frequency {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) (f : ℤ → ℂ) (hf : f 0 = 0)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List B) n)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ)
    (side : Bool) (hzero : ¬ ∀ s ∈ allFrequencyList n (t side), s ≠ 0) :
    movingOriginalDiagonalMean q value outside μ ν childBound pivotBound f g Dq S
      ψ X lo hi φ G n t small bulk greg sreg Jleft Jright diagonal u v r w center = 0 := by
  have hz := movingOriginalSampleAverage_zero_frequency q value outside μ childBound pivotBound
    (fun _ => f) (fun _ _ => hf) g Dq S ψ X lo hi φ G n (t side)
  unfold movingOriginalDiagonalMean
  cases side <;>
    simp_rw [hz _ _ _ _ hzero] <;>
    simp only [star_zero, zero_mul, mul_zero, complexPrimeInterval, complexIntegerInterval,
      Finset.sum_const_zero, ite_self]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalMatchedMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingOriginalMatchedKernel {σ I B : Type*} {n : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (childBound pivotBound : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n) (bulk : Bool → TreeLeafTuple (List B) n)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ)
    (y : B → σ) (a : MovingSampleSlots σ n × MovingSampleSlots σ n) : ℂ :=
  let H := fun b XL XR =>
    let T := buildMovingSlotData n (t b) (treeLeafMap (List.map y) n small)
      (treeLeafMap (List.map y) n (bulk b)) (if b then a.2 else a.1)
    movingSupportedWeight value outside T XL XR
      (movingOriginalGiantWeight q value childBound pivotBound (fun _ => f)
        (fun _ _ _ _ => 1) g Dq S ψ X lo hi φ G T (t b) XL XR)
  complexPrimeInterval 1 0 r w (fun z => complexIntegerInterval 1 0 u v center (fun x =>
    (H false ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ *
      star (H true ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)) *
      movingExternalDiagonalWeight value outside small (bulk false) greg sreg φ Jleft Jright diagonal y x z))

noncomputable def movingOriginalMatchedMean {σ I B : Type*}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n) (bulk : Bool → TreeLeafTuple (List B) n)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ) : ℂ :=
  ∑ y : B → σ, ((∏ b, ν b (y b) : ℝ) : ℂ) *
    complexPrimeInterval 1 0 r w (fun z => complexIntegerInterval 1 0 u v center (fun x =>
      (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
        g Dq S ψ X lo hi φ G n (t false) (treeLeafMap (List.map y) n small)
        (treeLeafMap (List.map y) n (bulk false)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ *
      star (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
        g Dq S ψ X lo hi φ G n (t true) (treeLeafMap (List.map y) n small)
        (treeLeafMap (List.map y) n (bulk true)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)) *
      movingExternalDiagonalWeight value outside small (bulk false) greg sreg φ Jleft Jright diagonal y x z))

theorem movingOriginalMatchedMean_patterns {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n) (bulk : Bool → TreeLeafTuple (List B) n)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ)
    (N : Setoid (Bool × MovingSampleIndex n) → ℕ)
    (e : ∀ s : Setoid (Bool × MovingSampleIndex n), Fin (N s + 1) ≃ B ⊕ Quotient s) :
    let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
    movingOriginalMatchedMean q value outside μ ν childBound pivotBound f g Dq S
      ψ X lo hi φ G n t small bulk greg sreg Jleft Jright diagonal u v r w center =
    ∑ s : Setoid (Bool × MovingSampleIndex n), ∑ x : Fin (N s + 1) → σ,
      movingOriginalPatternWeight (e s) μ ν value n (fun i => Quotient.mk'' i)
        (fun x => movingOriginalMatchedKernel q value outside childBound pivotBound f g Dq S
          ψ X lo hi φ G t small bulk greg sreg Jleft Jright diagonal u v r w center
          (fun b => x ((e s).symm (.inl b)))
          ((movingSamplePairCoordinates σ n).symm
            (fun i => x ((e s).symm (.inr (Quotient.mk'' i)))))) x := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  dsimp only
  let H := movingOriginalMatchedKernel q value outside childBound pivotBound f g Dq S
    ψ X lo hi φ G t small bulk greg sreg Jleft Jright diagonal u v r w center
  have hpair (y : B → σ) :
      complexPrimeInterval 1 0 r w (fun z => complexIntegerInterval 1 0 u v center (fun x =>
        (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
          g Dq S ψ X lo hi φ G n (t false) (treeLeafMap (List.map y) n small)
          (treeLeafMap (List.map y) n (bulk false)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ *
        star (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
          g Dq S ψ X lo hi φ G n (t true) (treeLeafMap (List.map y) n small)
          (treeLeafMap (List.map y) n (bulk true)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)) *
        movingExternalDiagonalWeight value outside small (bulk false) greg sreg φ Jleft Jright diagonal y x z)) =
      ∑ s : Setoid (Bool × MovingSampleIndex n),
        ∑ a : {a : Quotient s → σ // Function.Injective a},
          (internalPatternWeight (fun i => Quotient.mk'' i)
            (fun i => μ (movingSampleTier i.2)) value a.val : ℂ) *
          H y ((movingSamplePairCoordinates σ n).symm (fun i => a.val (Quotient.mk'' i))) := by
    simp_rw [movingOriginalSampleAverage_compensated]
    exact movingCompensatedAverage_diagonal_patterns μ value n _ _ _ u v r w center
  unfold movingOriginalMatchedMean
  simp_rw [hpair]
  exact moving_external_pattern_mean μ ν value n H N e

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalMatchedPatterns.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingOriginalMatchedKernel_fin {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ)
    (f : ℤ → ℂ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v a b center : ℝ)
    (x : Fin (N + 1) → primes) :
    movingOriginalMatchedKernel p (fun q : primes => (q : ℕ)) outside
      childBound pivotBound f g Dq Finset.univ ψ X lo hi φ G t small
      (movingPatternBulkLeaves n m slot perm) greg sreg Jleft Jright diagonal u v a b center
      (fun j => x (e.symm (.inl j)))
      ((movingSamplePairCoordinates primes n).symm
        (fun i => x (e.symm (.inr (pattern i))))) =
    movingOriginalPatternMatchedObservable e t small slot perm pattern primes hprimes p g Dq
      (movingPatternRegularSlots e n m small slot).get (fun _ => true) sreg
      (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
        (movingPatternRegularSlots e n m small slot)) greg f outside childBound pivotBound
      ψ X lo hi φ G Jleft Jright diagonal u v a b center x := by
  have heval (side : Bool) :
      (movingPatternFinBulkData e n m t (fun _ => small) slot perm pattern side).map x =
      buildMovingSlotData n (t side)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n small)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n
          (movingPatternBulkLeaves n m slot perm side))
        (movingPatternSamples primes n (fun i => x (e.symm (.inr (pattern i)))) side) := by
    exact movingPatternFinData_evaluate e t (fun _ => small)
      (movingPatternBulkLeaves n m slot perm) pattern x side
  have hterm (side : Bool) (XL XR : ℕ) :
      let T := buildMovingSlotData n (t side)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n small)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n
          (movingPatternBulkLeaves n m slot perm side))
        (movingPatternSamples primes n (fun i => x (e.symm (.inr (pattern i)))) side)
      movingSupportedWeight (fun q : primes => (q : ℕ)) outside T XL XR
        (movingOriginalGiantWeight p (fun q : primes => (q : ℕ)) childBound pivotBound
          (fun _ => f) (fun _ _ _ _ => 1) g Dq Finset.univ ψ X lo hi φ G T (t side) XL XR) =
      movingSupportedWeight (fun i => (x i : ℕ)) outside
        (movingPatternFinBulkData e n m t (fun _ => small) slot perm pattern side) XL XR
        (movingOriginalGiantWeight p (fun i => (x i : ℕ)) childBound pivotBound
          (fun _ => f) (fun _ _ _ _ => 1) g Dq Finset.univ ψ X lo hi φ G
          (movingPatternFinBulkData e n m t (fun _ => small) slot perm pattern side)
          (t side) XL XR) := by
    dsimp only
    rw [← heval side, movingOriginalGiantWeight_map, movingSupportedWeight_map]
    rfl
  have hprod : MovingSlotReversal.naturalProduct (fun i => (x i : ℕ))
      (movingPatternRegularSlots e n m small slot) =
      MovingSlotReversal.naturalProduct (fun j => (x (e.symm (.inl j)) : ℕ))
        (flattenMovingSlots n small ++ flattenMovingSlots n (bulkSlotLeaves n m slot)) := by
    rw [movingPatternRegularSlots_eq_map, MovingSlotReversal.naturalProduct_map]
    rfl
  rw [movingOriginalPatternMatchedObservable_primeProduct]
  unfold movingOriginalMatchedKernel
  dsimp only
  rw [← movingPatternSamples_pair]
  dsimp only
  apply congrArg (complexPrimeInterval 1 0 a b)
  funext y
  apply congrArg (complexIntegerInterval 1 0 u v center)
  funext z
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [hterm false, hterm true]
  unfold movingExternalDiagonalWeight movingOriginalSupportedOuterPair
  dsimp only
  rw [hprod]
  exact (mul_assoc _ _ _).symm

set_option maxHeartbeats 2000000 in
theorem movingOriginalMatchedMean_finite_patterns {B : Type} [Fintype B]
    {n m : ℕ} (t : Bool → FrequencyTree ℤ n)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (μ : ℕ → primes → ℝ) (ν : B → primes → ℝ)
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ)
    (f : ℤ → ℂ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v a b center : ℝ)
    (N : Setoid (Bool × MovingSampleIndex n) → ℕ)
    (e : ∀ s : Setoid (Bool × MovingSampleIndex n), Fin (N s + 1) ≃ B ⊕ Quotient s) :
    let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
    movingOriginalMatchedMean p (fun q : primes => (q : ℕ)) outside μ ν childBound pivotBound
      f g Dq Finset.univ ψ X lo hi φ G n t small (movingPatternBulkLeaves n m slot perm) greg sreg
      Jleft Jright diagonal u v a b center =
      ∑ s : Setoid (Bool × MovingSampleIndex n), ∑ x : Fin (N s + 1) → primes,
        movingOriginalPatternWeight (e s) μ ν (fun q : primes => (q : ℕ)) n
          (fun i => Quotient.mk'' i)
          (movingOriginalPatternMatchedObservable (e s) t small slot perm (fun i => Quotient.mk'' i)
            primes hprimes p g Dq (movingPatternRegularSlots (e s) n m small slot).get
            (fun _ => true) sreg (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
              (movingPatternRegularSlots (e s) n m small slot)) greg f outside childBound pivotBound
            ψ X lo hi φ G Jleft Jright diagonal u v a b center) x := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  dsimp only
  have hpatterns := movingOriginalMatchedMean_patterns p (fun q : primes => (q : ℕ)) outside μ ν
    childBound pivotBound f g Dq Finset.univ ψ X lo hi φ G n t small
    (movingPatternBulkLeaves n m slot perm) greg sreg Jleft Jright diagonal u v a b center N e
  refine Eq.trans hpatterns ?_
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro x _
  have hguard (H₁ H₂ : (Fin (N s + 1) → primes) → ℂ) (hH : H₁ x = H₂ x) :
      movingPatternInjectionGuard (e s) H₁ x = movingPatternInjectionGuard (e s) H₂ x := by
    unfold movingPatternInjectionGuard
    split_ifs
    · exact hH
    · rfl
  have hkernel :=
    movingOriginalMatchedKernel_fin (e s) t small slot perm (fun i => Quotient.mk'' i) primes
      hprimes p g Dq greg sreg f outside childBound pivotBound ψ X lo hi φ G Jleft Jright diagonal
      u v a b center x
  unfold movingOriginalPatternWeight
  exact congrArg (fun z : ℂ => _ * z)
    (hguard
      (fun y : Fin (N s + 1) → primes =>
        movingOriginalMatchedKernel p (fun q : primes => (q : ℕ)) outside childBound pivotBound
          f g Dq Finset.univ ψ X lo hi φ G t small (movingPatternBulkLeaves n m slot perm) greg
          sreg Jleft Jright diagonal u v a b center (fun b => y ((e s).symm (.inl b)))
          ((movingSamplePairCoordinates primes n).symm
            (fun i => y ((e s).symm (.inr (Quotient.mk'' i))))))
      (movingOriginalPatternMatchedObservable (e s) t small slot perm (fun i => Quotient.mk'' i)
        primes hprimes p g Dq (movingPatternRegularSlots (e s) n m small slot).get
        (fun _ => true) sreg (fun y => movingRegularOther (fun i => (y i : ℕ)) outside
          (movingPatternRegularSlots (e s) n m small slot)) greg f outside childBound pivotBound
        ψ X lo hi φ G Jleft Jright diagonal u v a b center)
      hkernel)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalMatchedCorrelation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingOriginalMatchedCorrelation {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (small : TreeLeafTuple (List B) n) (bulk : Bool → TreeLeafTuple (List B) n)
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ) : ℂ :=
  ∑ s : transferFrequencyRange (V n), ∑ y : B → σ, ((∏ b, ν b (y b) : ℝ) : ℂ) *
    complexPrimeInterval 1 0 r w (fun z => complexIntegerInterval 1 0 u v center (fun x =>
      (movingFrequencyCoefficient value outside μ childBound pivotBound V
        (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G n s.val
        (treeLeafMap (List.map y) n small) (treeLeafMap (List.map y) n (bulk false))
        ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ *
        star (movingFrequencyCoefficient value outside μ childBound pivotBound V
        (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G n s.val
        (treeLeafMap (List.map y) n small) (treeLeafMap (List.map y) n (bulk true))
        ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)) *
      movingExternalDiagonalWeight value outside small (bulk false) greg s.val φ Jleft Jright diagonal y x z))

theorem movingOriginalMatchedCorrelation_eq {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (small : TreeLeafTuple (List B) n) (bulk : Bool → TreeLeafTuple (List B) n)
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ) :
    movingOriginalMatchedCorrelation q value outside μ ν childBound pivotBound V f g Dq S
      ψ X lo hi φ G n small bulk greg Jleft Jright diagonal u v r w center =
    ∑ s : transferFrequencyRange (V n), ∑ a : MovingDescendantFrequencyIndex V n,
      ∑ b : MovingDescendantFrequencyIndex V n,
        movingOriginalMatchedMean q value outside μ ν childBound pivotBound f g Dq S
          ψ X lo hi φ G n (fun side => if side then movingRootedFrequencyTree V n s.val b
            else movingRootedFrequencyTree V n s.val a)
          small bulk greg s.val Jleft Jright diagonal u v r w center := by
  unfold movingOriginalMatchedCorrelation
  apply Finset.sum_congr rfl
  intro s _
  have heq (y : B → σ) (x z : ℝ) :
      (movingFrequencyCoefficient value outside μ childBound pivotBound V
        (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G n s.val
        (treeLeafMap (List.map y) n small) (treeLeafMap (List.map y) n (bulk false))
        ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ *
        star (movingFrequencyCoefficient value outside μ childBound pivotBound V
        (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G n s.val
        (treeLeafMap (List.map y) n small) (treeLeafMap (List.map y) n (bulk true))
        ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)) =
      ∑ a : MovingDescendantFrequencyIndex V n, ∑ b : MovingDescendantFrequencyIndex V n,
        movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
          g Dq S ψ X lo hi φ G n (movingRootedFrequencyTree V n s.val a)
          (treeLeafMap (List.map y) n small) (treeLeafMap (List.map y) n (bulk false))
          ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ *
        star (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
          g Dq S ψ X lo hi φ G n (movingRootedFrequencyTree V n s.val b)
          (treeLeafMap (List.map y) n small) (treeLeafMap (List.map y) n (bulk true))
          ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊) := by
    simp only [movingFrequencyCoefficient_original, star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [heq, Finset.sum_mul, complexIntegerInterval_sum, complexPrimeInterval_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  rfl

theorem movingOriginalMatchedMean_zero_frequency {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) (f : ℤ → ℂ) (hf : f 0 = 0)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n) (bulk : Bool → TreeLeafTuple (List B) n)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ)
    (side : Bool) (hzero : ¬ ∀ s ∈ allFrequencyList n (t side), s ≠ 0) :
    movingOriginalMatchedMean q value outside μ ν childBound pivotBound f g Dq S
      ψ X lo hi φ G n t small bulk greg sreg Jleft Jright diagonal u v r w center = 0 := by
  have hz := movingOriginalSampleAverage_zero_frequency q value outside μ childBound pivotBound
    (fun _ => f) (fun _ _ => hf) g Dq S ψ X lo hi φ G n (t side)
  unfold movingOriginalMatchedMean
  cases side <;>
    simp_rw [hz _ _ _ _ hzero] <;>
    simp only [star_zero, zero_mul, mul_zero, complexPrimeInterval, complexIntegerInterval,
      Finset.sum_const_zero, ite_self]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/IntervalArithmeticStep.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


theorem constituentPrimeGuardedAmplitude_interval_step {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (hpivot : ∀ k, role (pivot k).1 = .pivot k)
    (n : ℕ) (p : I) (hp : role p = .pivot n) (hu : ∀ i, role i = .pivot n → i = p)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (hκ : ∀ i q, q ∈ P → ‖κ i q‖ ≤ 1)
    (hQP : ∀ i, Q i ⊆ P) (hQ : ∀ i, (∑ q ∈ Q i, (q : ℝ)⁻¹) ≠ 0)
    (lo hi : I → ℕ) (cellLo cellHi : (Σ i, Fin (size i)) → ℕ)
    (hcell : ∀ i q, q ∈ Q i → cellLo i ≤ q ∧ q ≤ cellHi i)
    (childBound pivotBound : ℕ → ℕ) (leaf : ScheduleAtomState role → ℤ → ℂ)
    (hist : D → FrequencyTree ℤ n) (center : ∀ p : ℕ, ZMod p) (K V : ℕ)
    (hpLo : 0 < lo p) (hpHi : hi p ≤ pivotBound n)
    (hcellLo : lo p ≤ ∏ k : Fin (size p), cellLo ⟨p, k⟩)
    (hcellHi : (∏ k : Fin (size p), cellHi ⟨p, k⟩) ≤ hi p)
    (hroot : ∀ d, (frequencyRoot n (hist d)).natAbs ≤ childBound n)
    (hzero : ∀ x, fullAtomTransferWeight role childBound pivotBound
      (atomIntervalRanges role lo hi) leaf 0 x (0 : ℤ) = 0)
    (hsmall : ∀ d s, s ∈ allFrequencyList n (hist d) → ∀ q ∈ P, s.natAbs < q)
    (hK : (∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
      cellHi (copyScheduleOrigin n h.val)) ≤ K)
    (hgap : 2 * pivotBound n * childBound n <
      ∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n, cellLo (copyScheduleOrigin n h.val))
    (hscale : 2 * childBound n * K ≤ V * lo p) (hlarge : ∀ q ∈ P, V < q)
    (loss : ℝ) (hcost : (((size p).factorial : ℝ) *
      ∏ i : Fin (size p), (∑ q ∈ Q ⟨p, i⟩, (q : ℝ)⁻¹)⁻¹) ≤ Real.exp loss) :
    Real.exp (-loss) *
      ‖constituentPrimeGuardedAmplitude role size χ κ pivot n P hP Q
        childBound pivotBound (atomIntervalRanges role lo hi) leaf hist center‖ ^ 2 ≤
      (∑ u, (∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y)) *
        ∑ M ∈ Finset.Icc (lo p) (hi p), (constituentPivotDiagonal role size χ κ pivot n P hP Q
          childBound pivotBound (atomIntervalRanges role lo hi) leaf hist center u M).re) +
      ‖constituentPrimeGuardedAmplitude role size χ κ pivot (n + 1) P hP Q
        childBound pivotBound (atomIntervalRanges role lo hi) leaf (copiedConstituentHistory hist V) center‖ := by
  apply constituentPrimeGuardedAmplitude_step role size χ κ pivot hpivot n p hp hu P hP Q
    hκ hQP hQ childBound pivotBound (atomIntervalRanges role lo hi) leaf hist center K V
    (Finset.Icc (lo p) (hi p))
  · intro x _ hx
    apply Finset.mem_Icc.mpr
    exact ⟨hcellLo.trans (Finset.prod_le_prod (fun i _ => (hcell _ _ (hx i)).1)),
      (Finset.prod_le_prod (fun i _ => (hcell _ _ (hx i)).2)).trans hcellHi⟩
  · exact hzero
  · exact hsmall
  · intro M hM
    exact hpLo.trans_le (Finset.mem_Icc.mp hM).1
  · intro M hM
    exact (Finset.mem_Icc.mp hM).2.trans hpHi
  · intro u l d M _ _ hw
    exact Finset.mem_Icc.mpr (fullAtomTransferWeight_inserted_pivot_bounds role lo hi
      childBound pivotBound leaf n p hp M _ _ (hist d) hw)
  · intro u M _ a ha
    have hh := constituentTransferWeight_product_bounds role size n P Q childBound pivotBound
      (atomIntervalRanges role lo hi) leaf hist u M a ha cellLo cellHi hcell
    exact ⟨hroot a.2, hh.2.trans hK⟩
  · intro M hM
    exact hscale.trans (Nat.mul_le_mul_left V (Finset.mem_Icc.mp hM).1)
  · exact hlarge
  · intro u M _ a b _ hb
    have hh := constituentTransferWeight_product_bounds role size n P Q childBound pivotBound
      (atomIntervalRanges role lo hi) leaf hist u M b hb cellLo cellHi hcell
    exact hgap.trans_le hh.1
  · intro u M _ a b ha hb
    exact constituentTransferWeight_copied_intervals role size lo hi n P Q childBound pivotBound
      leaf hist u M a b ha hb
  · exact hcost

end Ostmann

end OAI

end
