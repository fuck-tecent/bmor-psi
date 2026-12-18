import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPrimeHaarError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingTemplateLiveRaw
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingIntegerRanges
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholeShellGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailPairDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TotientSqrtBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingTemplateSymmetrizedDiagonal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopConditions
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternGiantSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternPrimeNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Mathlib.Data.Nat.Choose.Bounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTemplate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLogBlockMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateDiagonalPatterns.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingTemplateWeightedDiagonalMean_patterns
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n r m : ℕ)
    (t : Bool → FrequencyTree ℤ n) (active : MovingRegularSlot n r m → Bool)
    (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (μ : ℕ → P → ℝ) (ν : MovingRegularSlot n r m → P → ℝ)
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ)
    (f : ℤ → ℂ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v a b center : ℝ)
    (N : Setoid (Bool × MovingSampleIndex n) → ℕ)
    (e : ∀ s : Setoid (Bool × MovingSampleIndex n),
      Fin (N s + 1) ≃ MovingRegularSlot n r m ⊕ Quotient s) :
    let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
    let small := movingTemplateSmall n r m
    let slot := movingTemplateBulk n r m
    let W := movingTemplateExternalMultiplier P hP n r m active outside greg sreg φ
      Jleft Jright diagonal
    movingWeightedDiagonalMean p Subtype.val outside μ ν childBound pivotBound f g Dq Finset.univ
      ψ X lo hi φ G n t small (bulkSlotLeaves n m slot) W u v a b center =
    ∑ s : Setoid (Bool × MovingSampleIndex n), ∑ x : Fin (N s + 1) → P,
      movingOriginalPatternWeight (e s) μ ν Subtype.val n (fun i => Quotient.mk'' i)
        (movingOriginalPatternDiagonalObservable (e s) t small slot (fun i => Quotient.mk'' i)
          P hP p g Dq (movingPatternRegularSlots (e s) n m small slot).get
          (fun i => active (movingPatternTemplateEquiv n r m (e s) i)) sreg
          (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
            (movingPatternRegularSlots (e s) n m small slot))
          greg f outside childBound pivotBound ψ X lo hi φ G
          Jleft Jright diagonal u v a b center) x := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  dsimp only
  let small := movingTemplateSmall n r m
  let slot := movingTemplateBulk n r m
  let W := movingTemplateExternalMultiplier P hP n r m active outside greg sreg φ
    Jleft Jright diagonal
  refine (movingWeightedDiagonalMean_patterns p Subtype.val outside μ ν childBound pivotBound
    f g Dq Finset.univ ψ X lo hi φ G n t small (bulkSlotLeaves n m slot) W u v a b center N e).trans ?_
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro x _
  have hkernel (y : Fin (N s + 1) → P) :=
    movingWeightedDiagonalKernel_fin (e s) t small slot (fun i => Quotient.mk'' i) P hP p g Dq
      (movingPatternRegularSlots (e s) n m small slot).get
      (fun i => active (movingPatternTemplateEquiv n r m (e s) i))
      (fun y => movingRegularOther (fun i => (y i : ℕ)) outside
        (movingPatternRegularSlots (e s) n m small slot))
      greg sreg f outside childBound pivotBound ψ X lo hi φ G Jleft Jright diagonal u v a b center
      W y
      (movingTemplateExternalMultiplier_pattern P hP n r m (e s) active outside greg sreg φ
        Jleft Jright diagonal y)
  exact congrArg
    (fun K => movingOriginalPatternWeight (e s) μ ν Subtype.val n (fun i => Quotient.mk'' i) K x)
    (funext hkernel)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateEnergyPatterns.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingTemplateDiagonalEnergy_pattern_bound
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (outside : List ℕ)
    (n r m : ℕ) (active : MovingRegularSlot n r m → Bool)
    (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (μ : ℕ → P → ℝ) (ν : MovingRegularSlot n r m → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ) (hf : f 0 = 0)
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v a b center : ℝ) (hV : Monotone V)
    (N : Setoid (Bool × MovingSampleIndex n) → ℕ)
    (e : ∀ s : Setoid (Bool × MovingSampleIndex n),
      Fin (N s + 1) ≃ MovingRegularSlot n r m ⊕ Quotient s) :
    let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
    let Sfreq := (transferFrequencyRange (V n)).erase 0
    let trees := fun (t : FrequencyTree (Sfreq × Sfreq) n) side =>
      frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n side t)
    let small := movingTemplateSmall n r m
    let slot := movingTemplateBulk n r m
    let W := fun s => movingTemplateExternalMultiplier P hP n r m active outside greg s φ
      Jleft Jright diagonal
    let term := fun (t : FrequencyTree (Sfreq × Sfreq) n) (s : Setoid (Bool × MovingSampleIndex n)) =>
      ∑ x : Fin (N s + 1) → P,
        movingOriginalPatternWeight (e s) μ ν Subtype.val n (fun i => Quotient.mk'' i)
          (movingOriginalPatternDiagonalObservable (e s) (trees t) small slot (fun i => Quotient.mk'' i)
            P hP p g Dq (movingPatternRegularSlots (e s) n m small slot).get
            (fun i => active (movingPatternTemplateEquiv n r m (e s) i))
            (frequencyRoot n (trees t false))
            (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
              (movingPatternRegularSlots (e s) n m small slot))
            greg f outside childBound pivotBound ψ X lo hi φ G
            Jleft Jright diagonal u v a b center) x
    ‖movingWeightedDiagonalEnergy p Subtype.val outside μ ν childBound pivotBound V f g Dq
      Finset.univ ψ X lo hi φ G n small (bulkSlotLeaves n m slot) W u v a b center‖ ≤
      ∑ t : FrequencyTree (Sfreq × Sfreq) n, ∑ s : Setoid (Bool × MovingSampleIndex n), ‖term t s‖ := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  dsimp only
  apply (movingWeightedDiagonalEnergy_history_bound P outside n m p μ ν childBound pivotBound V
    f hf g Dq ψ X lo hi φ G (movingTemplateSmall n r m)
    (bulkSlotLeaves n m (movingTemplateBulk n r m))
    (fun s => movingTemplateExternalMultiplier P hP n r m active outside greg s φ
      Jleft Jright diagonal) u v a b center hV).trans
  apply Finset.sum_le_sum
  intro t _
  rw [movingTemplateWeightedDiagonalMean_patterns P hP n r m _ active p μ ν g Dq greg _
    f outside childBound pivotBound ψ X lo hi φ G Jleft Jright diagonal u v a b center N e]
  exact norm_sum_le _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateDiagonalRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap

theorem movingTemplateDiagonalEnergy_pattern_rate
    (ψ : 𝓢(ℝ, ℂ)) (n k : ℕ) (hk : 0 < k) (hn : n ≤ k)
    (Bwindow Cfreq Cprior ε : ℝ) (hCfreq : 0 ≤ Cfreq) (hCprior : 1 ≤ Cprior)
    (hε : 0 < ε) (hdepth : 8 * Cprior ≤ (k : ℝ) ^ 3) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∃ D : ℝ, 0 ≤ D ∧
        (∀ d : ℕ, d ≠ 0 → (d : ℝ) ≤ Real.exp (2 * Cfreq * m) →
          (d.divisors.card : ℝ) ≤ D) ∧
        ∀ (r₀ : ℕ)
          (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
          (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
          (μ : ℕ → primes → ℝ) (ν : MovingRegularSlot n r₀ m → primes → ℝ)
          (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
          (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
          (X Δ hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
          (active : MovingRegularSlot n r₀ m → Bool)
          (greg : ∀ q : ℕ, ZMod q → ℂ) (outside : List ℕ)
          (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ)
          (N : Setoid (Bool × MovingSampleIndex n) → ℕ)
          (e : ∀ s : Setoid (Bool × MovingSampleIndex n), Fin (N s + 1) ≃ MovingRegularSlot n r₀ m ⊕ Quotient s),
        let small := movingTemplateSmall n r₀ m
        let slot := movingTemplateBulk n r₀ m
        let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
        let Sfreq := (transferFrequencyRange (V n)).erase 0
        let trees := fun (t : FrequencyTree (Sfreq × Sfreq) n) side =>
          frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n side t)
        let K := ((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt (Real.exp Δ)) ^ (2 ^ n) *
            Bwindow ^ (2 ^ n - 1)) ^ 2 *
          ((2 : ℝ) ^ (2 ^ n * m) * 4 * 3 ^ (2 ^ n * m)) * 2 ^ (2 ^ n * m)
        let err := Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
          4 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))
        let term := fun (t : FrequencyTree (Sfreq × Sfreq) n) (s : Setoid (Bool × MovingSampleIndex n)) =>
          ∑ x : Fin (N s + 1) → primes,
            movingOriginalPatternWeight (e s) μ ν (fun q : primes => (q : ℕ)) n
              (fun i => Quotient.mk'' i)
              (movingOriginalPatternDiagonalObservable (e s) (trees t) small slot
                (fun i => Quotient.mk'' i) primes hprimes p g Dq
                (movingPatternRegularSlots (e s) n m small slot).get (fun i => active (movingPatternTemplateEquiv n r₀ m (e s) i))
                (frequencyRoot n (trees t false))
                (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
                  (movingPatternRegularSlots (e s) n m small slot)) greg f outside
                childBound pivotBound ψ X (Real.exp Δ) hi φ G Jleft Jright diagonal u v r w center) x
        Monotone V → f 0 = 0 →
        (Sfreq.card : ℝ) ≤ Real.exp (Cfreq * m) →
        (V n : ℝ) ≤ Real.exp (Cfreq * m) →
        (V 0 : ℝ) ≤ Real.exp (Δ + Real.sqrt (4 * m)) →
        (∀ s t, ‖term t s‖ ≤
          ((2 : ℝ) ^ Fintype.card (Quotient s) *
            (Real.exp (Cprior * L)) ^ (4 * n * 2 ^ n - Fintype.card (Quotient s))) *
          (err + K * (frequencyLeafWeight (pairedFrequencyLeaf Sfreq (V 0)) n t *
            ((frequencySplitList Sfreq n t).map (pairFrequencySupportBound D)).prod))) →
        ‖movingWeightedDiagonalEnergy p (fun q : primes => (q : ℕ)) outside μ ν
          childBound pivotBound V f g Dq Finset.univ ψ X (Real.exp Δ) hi φ G n small
          (bulkSlotLeaves n m slot)
          (fun s => movingTemplateExternalMultiplier primes hprimes n r₀ m active outside greg s φ
            Jleft Jright diagonal) u v r w center‖ ≤
          Real.exp ((2 ^ n : ℕ) * Δ + (Real.log 12 + 1) * (2 ^ n : ℕ) * m + ε * m) +
            5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)) := by
  filter_upwards [arithmetic_diagonal_pattern_norm_rate ψ n k hk hn
    Bwindow Cfreq Cprior ε hCfreq hCprior hε hdepth] with L hrate
  dsimp only at hrate ⊢
  obtain ⟨D, hD, hdiv, hrate⟩ := hrate
  refine ⟨D, hD, hdiv, ?_⟩
  intro r₀ primes hprimes p _ μ ν childBound pivotBound V f g Dq X Δ hi φ G
    active greg outside Jleft Jright diagonal u v r w center N e
  let m := spectatorBulkCount k L
  let small := movingTemplateSmall n r₀ m
  let slot := movingTemplateBulk n r₀ m
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  let Sfreq := (transferFrequencyRange (V n)).erase 0
  let trees := fun (t : FrequencyTree (Sfreq × Sfreq) n) side =>
    frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n side t)
  let term := fun (t : FrequencyTree (Sfreq × Sfreq) n) (s : Setoid (Bool × MovingSampleIndex n)) =>
    ∑ x : Fin (N s + 1) → primes,
      movingOriginalPatternWeight (e s) μ ν (fun q : primes => (q : ℕ)) n (fun i => Quotient.mk'' i)
        (movingOriginalPatternDiagonalObservable (e s) (trees t) small slot (fun i => Quotient.mk'' i)
          primes hprimes p g Dq (movingPatternRegularSlots (e s) n m small slot).get (fun i => active (movingPatternTemplateEquiv n r₀ m (e s) i))
          (frequencyRoot n (trees t false))
          (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
            (movingPatternRegularSlots (e s) n m small slot)) greg f outside childBound pivotBound
          ψ X (Real.exp Δ) hi φ G Jleft Jright diagonal u v r w center) x
  intro hV hf hcard hVn hV0 hterm
  have hS : ∀ s ∈ Sfreq, s ≠ 0 ∧ s.natAbs ≤ V n := by
    intro s hs
    exact ⟨(Finset.mem_erase.mp hs).1,
      (mem_transferFrequencyRange _ _).mp (Finset.mem_erase.mp hs).2⟩
  have hsum := hrate Sfreq (V n) (V 0) Δ
    (Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
      4 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))) hcard hS hVn hV0 (by positivity) le_rfl
    (fun s t => (‖term t s‖ : ℂ)) (by
      intro s t
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact hterm s t)
  have hnonneg : 0 ≤ ∑ s : Setoid (Bool × MovingSampleIndex n),
      ∑ t : FrequencyTree (Sfreq × Sfreq) n, ‖term t s‖ := by positivity
  simp only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg hnonneg] at hsum
  have hactual := movingTemplateDiagonalEnergy_pattern_bound primes hprimes outside n r₀
    (spectatorBulkCount k L) active p μ ν childBound pivotBound V f hf g Dq ψ X (Real.exp Δ)
    hi φ G greg Jleft Jright diagonal u v r w center hV N e
  apply hactual.trans
  rw [Finset.sum_comm]
  exact hsum

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateLogFamilyPatterns.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingTemplateLogFamilyWeightedMatchedMean_patterns
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n r m : ℕ)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (t : Bool → FrequencyTree ℤ n) (active : MovingRegularSlot n r m → Bool)
    (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (μ : ℕ → P → ℝ) (ν : MovingRegularSlot n r m → P → ℝ)
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ)
    (f : ℤ → ℂ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v a b center cb : ℝ)
    (tlog : ℕ) (logSlots : Fin tlog → List (MovingRegularSlot n r m))
    (N : Setoid (Bool × MovingSampleIndex n) → ℕ)
    (e : ∀ s : Setoid (Bool × MovingSampleIndex n),
      Fin (N s + 1) ≃ MovingRegularSlot n r m ⊕ Quotient s) :
    let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
    let small := movingTemplateSmall n r m
    let slot := movingTemplateBulk n r m
    let wgt := fun (y : MovingRegularSlot n r m → P) =>
      ((∏ j, bulkLogCutoffWeight (fun i => ((y i : ℕ) : ℝ)) cb (logSlots j) : ℝ) : ℂ)
    let W := movingTemplateExternalMultiplier P hP n r m active outside greg sreg φ
      Jleft Jright diagonal
    movingWeightedMatchedMean p Subtype.val outside μ ν childBound pivotBound f g Dq Finset.univ
      ψ X lo hi φ G n t small (movingPatternBulkLeaves n m slot perm) (fun y x z => wgt y * W y x z) u v a b center =
    ∑ s : Setoid (Bool × MovingSampleIndex n), ∑ x : Fin (N s + 1) → P,
      movingOriginalPatternWeight (e s) μ ν Subtype.val n (fun i => Quotient.mk'' i)
        (fun x => ((∏ j, bulkLogCutoffWeight (fun i => ((x i : ℕ) : ℝ)) cb
          ((logSlots j).map (fun i => (e s).symm (.inl i))) : ℝ) : ℂ) *
        movingOriginalPatternMatchedObservable (e s) t small slot perm (fun i => Quotient.mk'' i)
          P hP p g Dq (movingPatternRegularSlots (e s) n m small slot).get
          (fun i => active (movingPatternTemplateEquiv n r m (e s) i)) sreg
          (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
            (movingPatternRegularSlots (e s) n m small slot))
          greg f outside childBound pivotBound ψ X lo hi φ G
          Jleft Jright diagonal u v a b center x) x := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  dsimp only
  let small := movingTemplateSmall n r m
  let slot := movingTemplateBulk n r m
  let wgt := fun (y : MovingRegularSlot n r m → P) =>
    ((∏ j, bulkLogCutoffWeight (fun i => ((y i : ℕ) : ℝ)) cb (logSlots j) : ℝ) : ℂ)
  let W := movingTemplateExternalMultiplier P hP n r m active outside greg sreg φ
    Jleft Jright diagonal
  refine (movingWeightedMatchedMean_patterns p Subtype.val outside μ ν childBound pivotBound
    f g Dq Finset.univ ψ X lo hi φ G n t small (movingPatternBulkLeaves n m slot perm)
    (fun y x z => wgt y * W y x z) u v a b center N e).trans ?_
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro x _
  have hw (y : Fin (N s + 1) → P) :
      wgt (fun i => y ((e s).symm (.inl i))) =
        ((∏ j, bulkLogCutoffWeight (fun i => ((y i : ℕ) : ℝ)) cb
          ((logSlots j).map (fun i => (e s).symm (.inl i))) : ℝ) : ℂ) := by
    simp only [wgt, bulkLogCutoffWeight_map, Function.comp_def]
  have hkernel (y : Fin (N s + 1) → P) :=
    movingWeightedMatchedKernel_fin (e s) t small slot perm (fun i => Quotient.mk'' i) P hP p g Dq
      (movingPatternRegularSlots (e s) n m small slot).get
      (fun i => active (movingPatternTemplateEquiv n r m (e s) i))
      (fun y => movingRegularOther (fun i => (y i : ℕ)) outside
        (movingPatternRegularSlots (e s) n m small slot))
      greg sreg f outside childBound pivotBound ψ X lo hi φ G Jleft Jright diagonal u v a b center
      W y
      (movingTemplateExternalMultiplier_pattern P hP n r m (e s) active outside greg sreg φ
        Jleft Jright diagonal y)
  refine congrArg
    (fun K => movingOriginalPatternWeight (e s) μ ν Subtype.val n (fun i => Quotient.mk'' i) K x)
    (funext fun y => ?_)
  exact (movingWeightedMatchedKernel_mul p Subtype.val outside childBound pivotBound f g Dq
    Finset.univ ψ X lo hi φ G t small (movingPatternBulkLeaves n m slot perm) wgt W u v a b center
    (fun i => y ((e s).symm (.inl i))) ((movingSamplePairCoordinates P n).symm
      (fun i => y ((e s).symm (.inr (Quotient.mk'' i)))))).trans
    (congrArg₂ (fun (a b : ℂ) => a * b) (hw y) (hkernel y))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateLogFamilyBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingTemplateLogFamilyMatchedCorrelation_pattern_bound
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (outside : List ℕ)
    (n r m : ℕ) (perm : Equiv.Perm (TreeLeafIndex n × Fin m)) (active : MovingRegularSlot n r m → Bool)
    (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (μ : ℕ → P → ℝ) (ν : MovingRegularSlot n r m → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ) (hf : f 0 = 0)
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v a b center cb : ℝ) (hV : Monotone V)
    (tlog : ℕ) (logSlots : Fin tlog → List (MovingRegularSlot n r m))
    (N : Setoid (Bool × MovingSampleIndex n) → ℕ)
    (e : ∀ s : Setoid (Bool × MovingSampleIndex n),
      Fin (N s + 1) ≃ MovingRegularSlot n r m ⊕ Quotient s) :
    let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
    let Sfreq := (transferFrequencyRange (V n)).erase 0
    let trees := fun (t : FrequencyTree (Sfreq × Sfreq) n) side =>
      frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n side t)
    let small := movingTemplateSmall n r m
    let slot := movingTemplateBulk n r m
    let wgt := fun (y : MovingRegularSlot n r m → P) =>
      ((∏ j, bulkLogCutoffWeight (fun i => ((y i : ℕ) : ℝ)) cb (logSlots j) : ℝ) : ℂ)
    let W := fun s => movingTemplateExternalMultiplier P hP n r m active outside greg s φ
      Jleft Jright diagonal
    let term := fun (t : FrequencyTree (Sfreq × Sfreq) n) (s : Setoid (Bool × MovingSampleIndex n)) =>
      ∑ x : Fin (N s + 1) → P,
        movingOriginalPatternWeight (e s) μ ν Subtype.val n (fun i => Quotient.mk'' i)
          (fun x => ((∏ j, bulkLogCutoffWeight (fun i => ((x i : ℕ) : ℝ)) cb
            ((logSlots j).map (fun i => (e s).symm (.inl i))) : ℝ) : ℂ) *
          movingOriginalPatternMatchedObservable (e s) (trees t) small slot perm (fun i => Quotient.mk'' i)
            P hP p g Dq (movingPatternRegularSlots (e s) n m small slot).get
            (fun i => active (movingPatternTemplateEquiv n r m (e s) i))
            (frequencyRoot n (trees t false))
            (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
              (movingPatternRegularSlots (e s) n m small slot))
            greg f outside childBound pivotBound ψ X lo hi φ G
            Jleft Jright diagonal u v a b center x) x
    ‖movingWeightedMatchedCorrelation p Subtype.val outside μ ν childBound pivotBound V f g Dq
      Finset.univ ψ X lo hi φ G n small (movingPatternBulkLeaves n m slot perm) (fun s y x z => wgt y * W s y x z) u v a b center‖ ≤
      ∑ t : FrequencyTree (Sfreq × Sfreq) n, ∑ s : Setoid (Bool × MovingSampleIndex n), ‖term t s‖ := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  dsimp only
  apply (movingWeightedMatchedCorrelation_history_bound P outside n m p μ ν childBound pivotBound V
    f hf g Dq ψ X lo hi φ G (movingTemplateSmall n r m)
    (movingPatternBulkLeaves n m (movingTemplateBulk n r m) perm)
    (fun s y x z =>
      ((∏ j, bulkLogCutoffWeight (fun i => ((y i : ℕ) : ℝ)) cb
        (logSlots j) : ℝ) : ℂ) *
      movingTemplateExternalMultiplier P hP n r m active outside greg s φ Jleft Jright diagonal y x z) u v a b center hV).trans
  apply Finset.sum_le_sum
  intro t _
  rw [movingTemplateLogFamilyWeightedMatchedMean_patterns P hP n r m perm _ active p μ ν g Dq greg _
    f outside childBound pivotBound ψ X lo hi φ G Jleft Jright diagonal u v a b center cb tlog logSlots N e]
  exact norm_sum_le _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/WholeShellArithmeticCells.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem whole_shell_arithmetic_cells (C Cmass : ℝ) (hM : MertensEstimate C)
    (hCmass : 1 ≤ Cmass) :
    ∀ᶠ L : ℝ in atTop, ∀ (M : ℕ) [NeZero M], M ≤ bulkProgressionCutoff L →
      let a := (4 / 1000 : ℝ) * L
      let b := (6 / 1000 : ℝ) * L
      (Fintype.card (Fin (wholePrimeGridCount b)) : ℝ) ≤
        Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) ∧
      (∀ c, 1 ≤ wholeShellLower a b c) ∧
      (∀ c, Real.exp ((39 / 10000 : ℝ) * L) ≤ wholeShellLower a b c) ∧
      (∀ c, wholeShellLower a b c ≤ wholeShellUpper a b c) ∧
      (∀ c, wholeShellUpper a b c ≤ wholeShellLower a b c + 1) ∧
      (∀ c d, c ≠ d → wholeShellUpper a b c ≤ wholeShellLower a b d ∨
        wholeShellUpper a b d ≤ wholeShellLower a b c) ∧
      (∀ c, (M : ℝ) ≤ Real.exp (wholeShellLower a b c)) ∧
      primeCellSupport M (fun c : Fin (wholePrimeGridCount b) × (ZMod M)ˣ => c.2.val.val)
        (fun c => wholeShellLower a b c.1) (fun c => wholeShellUpper a b c.1) =
        primeLogCellSet 1 0 (Real.exp a) (Real.exp b) ∧
      Real.exp (-Cmass * L) ≤ ∑ q ∈ primeLogCellSet 1 0 (Real.exp a) (Real.exp b), (q : ℝ)⁻¹ := by
  have hlarge := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 1000))).eventually
      (eventually_ge_atTop (2 * (Real.log 2 + 2 * C)))
  filter_upwards [wholePrimeGridCount_eventual (6 / 1000) (by norm_num), hlarge,
    eventually_ge_atTop (max 0 (max (Real.log 4) (500 * Real.log 2)))]
    with L hgrid hlarge hL
  intro M _ hMQ
  dsimp only
  let a : ℝ := (4 / 1000) * L
  let b : ℝ := (6 / 1000) * L
  have hL0 : 0 ≤ L := (le_max_left _ _).trans hL
  have hL4 : Real.log 4 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL2 : 500 * Real.log 2 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hab : a ≤ b := by dsimp only [a, b]; linarith only [hL0]
  have hgeometry := whole_shell_geometry a b hab
  have ha0 : 0 ≤ a := mul_nonneg (by norm_num) hL0
  have hMbase : (M : ℝ) ≤ Real.exp (Real.exp a) :=
    modulus_le_exp_bulk_endpoint hMQ hL0
      (Real.exp_le_exp.mpr (by dsimp only [a]; linarith only [hL0]))
  refine ⟨?_, ?_, ?_, hgeometry.2.1, hgeometry.2.2.1, hgeometry.2.2.2, ?_,
    whole_shell_support M a b hab hMbase, ?_⟩
  · simpa only [Fintype.card_fin] using hgrid b (le_refl _)
  · intro c
    exact (Real.one_le_exp_iff.mpr ha0).trans (hgeometry.1 c)
  · intro c
    exact (Real.exp_le_exp.mpr (by dsimp only [a]; linarith only [hL0])).trans (hgeometry.1 c)
  · intro c
    exact hMbase.trans (Real.exp_le_exp.mpr (hgeometry.1 c))
  · have htwo : 2 * Real.exp a ≤ Real.exp b := by
      have he : Real.log 2 + a ≤ b := by dsimp only [a, b]; linarith only [hL2]
      have hh := Real.exp_le_exp.mpr he
      simpa only [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using hh
    have he : Real.exp (-Cmass * L) ≤ (1 / 4 : ℝ) := by
      have hprod := mul_le_mul_of_nonneg_right hCmass hL0
      calc
        _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by nlinarith only [hprod, hL4])
        _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
    exact he.trans (whole_shell_mass_lower hM (Real.exp a) (Real.exp b)
      (Real.one_le_exp_iff.mpr ha0) hlarge htwo)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternDiagonalMaskedShell.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.movingPattern_diagonal_whole_shell_masked_rate
    (P : PublishedProgressionInput) (C : ℝ) (hM : MertensEstimate C) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A Wwin Bφ Dφ Cmass : ℝ)
    (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (hCmass : 1 ≤ Cmass)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (lo hi : ℝ) (_hlo : 1 ≤ lo) (_hhi : lo ≤ hi),
      hi - lo ≤ Real.exp (Wwin * m) →
      ∀ (Bidx Cidx : Type) [Fintype Bidx] [Fintype Cidx] (N : ℕ)
        (e : Fin (N + 1) ≃ Bidx ⊕ Cidx) (tierB : Bidx → ℕ) (tierC : Cidx → ℕ)
        (t : Bool → FrequencyTree ℤ n)
        (Sfreq : Finset ℤ) (ft : FrequencyTree (Sfreq × Sfreq) n) (Nfreq Vleaf : ℕ) (D : ℝ)
        (small : TreeLeafTuple (List Bidx) n)
        (slot : (TreeLeafIndex n × Fin m) ↪ Bidx)
        (pattern : Bool × MovingSampleIndex n → Cidx)
        (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
        (primes : Finset ℕ) (_hprimes : ∀ p ∈ primes, p.Prime) [Nonempty primes]
        (childBound pivotBound : ℕ → ℕ)
        (f : ℤ → ℂ)
        (outside : List ℕ) [NeZero ((frequencyModelBase Sfreq n ft) ^ (n - 1 + 2))]
        (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
        (_hc : Pairwise (fun i j => (bulkResidueModuli ((frequencyModelBase Sfreq n ft) ^ (n - 1 + 2)) p i).Coprime (bulkResidueModuli ((frequencyModelBase Sfreq n ft) ^ (n - 1 + 2)) p j)))
        [NeZero (∏ i, bulkResidueModuli ((frequencyModelBase Sfreq n ft) ^ (n - 1 + 2)) p i)]
        (Dq : ∀ i, (ZMod (p i))ˣ) (sets : ∀ i, Finset (ZMod (p i)))
        (primeLo cutoff : ℕ) (tier : primes → ℕ) (X : ℝ) (_j₀ : TreeLeafIndex n × Fin m)
        (φ : ℝ → ℝ) (G : ℕ → ℝ)
        (global : Finset ℕ)
        (μ : ℕ → primes → ℝ) (ν : Bidx → primes → ℝ)
        (active : Fin (movingPatternRegularSlots e n m small slot).length → Bool)
        (Eprior αall βint Vint Uall : ℝ)
        (sreg : ℤ) (setsReg : ∀ q : ℕ, Finset (ZMod q))
        (Jleft Jright : ℝ) (diagonal : Bool) (uG vG rG sG center : ℝ),
      let Fw : Bool → {d : ℕ} → MovingSlotData (Fin (N + 1)) d → ℤ → ℂ := fun _ {_} _ => f
      let A₀ := ((2 : ℝ) ^ (2 ^ n * m) * 2 * 3 ^ (2 ^ n * m)) *
        (frequencyLeafWeight (pairedFrequencyLeaf Sfreq Vleaf) n ft *
          ((frequencySplitList Sfreq n ft).map (pairFrequencySupportBound D)).prod)
      let M := ∏ i, bulkResidueModuli ((frequencyModelBase Sfreq n ft) ^ (n - 1 + 2)) p i
      let S := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
        (Real.exp ((6 / 1000 : ℝ) * L))
      1 ≤ uG → 1 ≤ rG → uG ≤ vG → rG ≤ sG → vG ≤ uG + 1 → sG ≤ rG + 1 → vG ≤ center + 1 →
      (∀ b : Bool, ∀ i ∈ flattenMovingSlots n ((fun _ => small) b), i ∉ Set.range slot) →
      (∀ i, n ≤ tierB i) → (∀ i, tierC (pattern i) = movingSampleTier i.2) →
      (∀ b : Bool, MovingLeafLengthLE n ((fun _ => small) b) r₀) →
      t = (fun b => frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n b ft)) →
      (∀ s ∈ Sfreq, s ≠ 0) → (∀ s ∈ Sfreq, s.natAbs ≤ Nfreq) →
      (∀ b s regular, ‖Fw b (.leaf s regular) s‖ ≤ if s.natAbs ≤ Vleaf then 1 else 0) →
      0 ≤ D → (∀ q : ℕ, q ≠ 0 → q ≤ Nfreq ^ 2 → (q.divisors.card : ℝ) ≤ D) →
      0 < m → (∀ i, 3 ≤ p i) →
      (∀ i, (sets i).Nonempty) → (∀ i, (sets i).card < p i) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      M ≤ bulkProgressionCutoff L →
      (∀ x, |φ x| ≤ Bφ) → (∀ x y, |φ x - φ y| ≤ Dφ * |x - y|) →
      (∀ x, 1 ≤ |x| → φ x = 0) →
      S ⊆ primes →
      ((global.card + (N + 1) + outside.length : ℕ) : ℝ) ≤ Real.exp (Cmass * L) →
      (∀ q ∈ outside, q.Prime) →
      (∀ j, ν (slot j) = primeSubsetPrior primes (S \ global)) →
      (∀ j q, 0 ≤ μ j q) → (∀ j q, 0 ≤ ν j q) →
      (∀ j, ∑ q, μ j q = 1) → (∀ j, ∑ q, ν j q = 1) →
      1 ≤ Eprior → 0 ≤ αall → 0 ≤ βint → 0 < Vint → 1 ≤ Uall →
      (∀ j (q : primes), (q : ℝ) * μ j q ≤ Eprior) →
      (∀ j q, μ j q ≤ αall) → (∀ j q, ν j q ≤ αall) →
      (∀ c q, μ (movingSampleTier (rep c).val.2) q ≤ βint) →
      (∀ c q, μ (movingSampleTier (rep c).val.2) q ≠ 0 → Real.exp Vint ≤ (q : ℝ)) →
      (∀ q : primes, (q : ℝ) ≤ Uall) →
      (∀ j, active j = false →
        (movingPatternRegularSlots e n m small slot).get j ∉
          Set.range (movingPatternBulkEmbedding e slot)) →
      (∀ q ∈ outside, ∃ i, p i = q) →
      Function.Injective p →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ center →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ rG →
      (Nfreq : ℝ) ≤ Real.exp (A * m) →
      Eprior ≤ Real.exp (Cmass * L) →
      αall ≤ Real.exp (Cmass * L - Real.exp ((39 / 10000 : ℝ) * L)) →
      βint ≤ Real.exp (Cmass * L - Real.exp ((1 / 100 : ℝ) * L)) →
      Vint = Real.exp ((1 / 100 : ℝ) * L) →
      Real.log Uall ≤ Real.exp ((12 / 1000 : ℝ) * L) →
      Uall ≤ Real.exp (Real.exp ((12 / 1000 : ℝ) * L)) →
      (∀ j, j < n → ∀ a, μ j a ≠ 0 → tier a = j) →
      (∀ j a, ν j a ≠ 0 → tier a = tierB j) →
      Nfreq ≤ primeLo → Nfreq < cutoff → cutoff ≤ primeLo →
      (∀ j a, μ j a ≠ 0 → primeLo < (a : ℕ)) →
      (∀ j a, ν j a ≠ 0 → primeLo < (a : ℕ)) →
      (∀ a : primes, (a : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      (∀ i, cutoff ≤ p i ∧ p i ≤ primeLo) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q →
        ∀ j a, μ j a ≠ 0 → (a : ℕ) ≠ q) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ i, p i ≠ q) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q →
        ∀ j a, ν j a ≠ 0 → (a : ℕ) ≠ q) →
      sreg ≠ 0 → sreg.natAbs ≤ Nfreq →
      (∀ q, q.Prime → (setsReg q).Nonempty ∧ (setsReg q).card < q) →
      ‖∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern
        (movingOriginalPatternDiagonalObservable e t small slot pattern primes _hprimes
          p (fun i => normalizedResidueTransform (sets i)) Dq
          (movingPatternRegularSlots e n m small slot).get active sreg
          (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
            (movingPatternRegularSlots e n m small slot))
          (normalizedResidueFamily setsReg) f outside childBound pivotBound ψ X lo hi φ G
          Jleft Jright diagonal uG vG rG sG center) x‖ ≤
        ((2 : ℝ) ^ Fintype.card Cidx *
          (Real.exp (Cmass * L)) ^ (4 * n * 2 ^ n - Fintype.card Cidx)) *
          (((((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) *
              Bφ ^ (2 ^ n - 1)) ^ 2) * A₀) *
                2 ^ Fintype.card (TreeLeafIndex n × Fin m) +
            Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
            4 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))) := by
  filter_upwards [P.movingPattern_original_diagonal_sharp ψ n r₀ k
    A Wwin Bφ Dφ Cmass Cmass hA hWwin hCmass hBφ hDφ hCmass,
    whole_shell_arithmetic_cells C Cmass hM hCmass] with L hrate hcells
  dsimp only
  intro lo hi hlo hhi hwindow Bidx Cidx _ _ N e tierB tierC t Sfreq ft Nfreq Vleaf D small slot pattern rep
    primes hprimes _ childBound pivotBound f outside _ p _ hc _ Dq sets
    primeLo cutoff tier X j₀ φ G global μ ν active Eprior αall βint Vint Uall sreg setsReg Jleft Jright diagonal uG vG rG sG center
    huG hrG huvG hrsG hvG hsG hvcenter hsmall hB htier hsmallLen ht hS hN hleaf hD hdiv hm hp
    hsets hsetsp hpupper hMQ hφ hlip hφout hShell hdel hout hν
    hμ0 hν0 hμmass hνmass hEprior hαall hβint hVint hUall
    hμbound hμall hνall hμmax hμmin hvalues hactive houtcover hinjp huBig hrBig
    hNfreq hEup hαup hβup hVeq hUlog _hUup hμtier hνtier hNlo hNcut hcutlo hμlo hνlo
    hupper hpband hdeleteμ hdeletep hdeleteν hsreg hsregN hsetsReg
  let m := spectatorBulkCount k L
  let a : ℝ := (4 / 1000) * L
  let b : ℝ := (6 / 1000) * L
  let u := fun (_ : TreeLeafIndex n × Fin m) => wholeShellLower a b
  let v := fun (_ : TreeLeafIndex n × Fin m) => wholeShellUpper a b
  let M := ∏ i, bulkResidueModuli ((frequencyModelBase Sfreq n ft) ^ (n - 1 + 2)) p i
  let S := primeLogCellSet 1 0 (Real.exp a) (Real.exp b)
  let deleted := fun x : Fin (N + 1) → primes => global ∪
    frozenPrimeDeletions (fun i => (x i : ℕ)) (movingPatternBulkEmbedding e slot) outside
  obtain ⟨hcard, hunit, hlow, huv, hshort, hsep, hMcell, hsupport, hmass⟩ :=
    hcells M hMQ
  have hDcard (x) : ((deleted x).card : ℝ) ≤ Real.exp (Cmass * L) := by
    have hh : (deleted x).card ≤ global.card + (N + 1) + outside.length := by
      have ht := (Finset.card_union_le global _).trans
        (Nat.add_le_add_left (frozenPrimeDeletions_card_le
          (fun i => (x i : ℕ)) (movingPatternBulkEmbedding e slot) outside) global.card)
      simpa only [Fintype.card_fin, Nat.add_assoc] using ht
    exact (Nat.cast_le.mpr hh).trans hdel
  have hsub (j) : S \ global ⊆ primeCellSupport M
      (fun c : Fin (wholePrimeGridCount b) × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) := by
    rw [hsupport]; exact Finset.sdiff_subset
  have hretain (x) (j) :
      primeCellSupport M (fun c : Fin (wholePrimeGridCount b) × (ZMod M)ˣ => c.2.val.val)
        (fun c => u j c.1) (fun c => v j c.1) \ deleted x ⊆ S \ global := by
    rw [hsupport]
    intro q hq
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1,
      fun hg => (Finset.mem_sdiff.mp hq).2 (Finset.mem_union_left _ hg)⟩
  have hmem (b : Bool) (s : ℤ) (hs : s ∈ allFrequencyList n (t b)) : s ∈ Sfreq := by
    rw [ht] at hs
    exact allFrequencyList_subtype_mem Sfreq n (frequencyPairProjection Sfreq n b ft) s hs
  have hfreq (b : Bool) (s : ℤ) (hs : s ∈ allFrequencyList n (t b)) : s ≠ 0 :=
    hS s (hmem b s hs)
  have hV (b : Bool) (s : ℤ) (hs : s ∈ allFrequencyList n (t b)) :
      |(s : ℝ)| ≤ Real.exp (A * m) := by
    have hn : (s.natAbs : ℝ) ≤ Nfreq := by exact_mod_cast hN s (hmem b s hs)
    exact (show |(s : ℝ)| ≤ Nfreq by simpa only [Nat.cast_natAbs, Int.cast_abs] using hn).trans hNfreq
  exact hrate lo hi hlo hhi hwindow Bidx Cidx (Fin (wholePrimeGridCount b)) N e tierB tierC
    t Sfreq ft Nfreq Vleaf D small slot pattern rep primes hprimes childBound pivotBound hfreq f
    outside p hc Dq sets X j₀ φ G u v (fun x _ => deleted x) (fun _ => S \ global)
    μ ν active sreg setsReg Jleft Jright diagonal
    Eprior αall βint Vint Uall uG vG rG sG center
    huG hrG huvG hrsG hvG hsG hvcenter (hsmall false) hB htier (hsmallLen false)
    ht hS hN (fun s => hleaf false s []) hD hdiv hm hp hV
    hsets hsetsp hpupper hMQ hφ hlip hφout hcard (fun _ => hunit) (fun _ => hlow)
    (fun _ => huv) (fun _ => hshort) (fun _ => hsep) (fun _ => hMcell)
    (fun j => by dsimp only [u, v]; rw [hsupport]; exact hShell) (fun x _ _ => hDcard x)
    (fun j => by dsimp only [u, v]; rw [hsupport]; exact hmass)
    (fun x _ _ i hi => Finset.mem_union_right _
      (mem_frozenPrimeDeletions_base (fun i => (x i : ℕ)) _ outside i hi)) hout
    (fun x _ _ q hq => Finset.mem_union_right _
      (mem_frozenPrimeDeletions_outside (fun i => (x i : ℕ)) _ outside q hq))
    (⟨0, wholePrimeGridCount_pos b⟩, 1) hsub (fun x _ => hretain x) hν
    hμ0 hν0 hμmass hνmass (le_trans (by norm_num) hEprior) hαall hβint hVint hUall
    hμbound hμall hνall hμmax hμmin hvalues hactive
    hinjp houtcover hNfreq huBig hrBig tier primeLo cutoff hNlo hNcut hcutlo
    hμtier hνtier hμlo hνlo hupper hpband hdeleteμ hdeletep hdeleteν
    hsreg hsregN hsetsReg hEup hUlog hαup hβup hVeq

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticGoodPatternRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators


def goodPatternGain (n : ℕ) (Cprior Cfreq gain : ℝ) : ℝ :=
  2 * (((4 * n * 2 ^ n) ^ 2 + 4 * n * 2 ^ n : ℕ) : ℝ) * Cprior +
    (2 * (2 ^ (n + 1) - 1 : ℕ) : ℝ) * Cfreq + gain

theorem arithmetic_good_pattern_rate (n k : ℕ) (hk : 0 < k)
    (Cprior Cfreq gain : ℝ) (hCprior : 1 ≤ Cprior) (hCfreq : 0 ≤ Cfreq) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ S : Finset ℤ, (S.card : ℝ) ≤ Real.exp (Cfreq * m) →
      let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
      ∀ R : Setoid (Bool × MovingSampleIndex n) → FrequencyTree (S × S) n → ℂ,
      (∀ s t, ‖R s t‖ ≤
        ((2 : ℝ) ^ Fintype.card (Quotient s) *
          (Real.exp (Cprior * L)) ^ (4 * n * 2 ^ n - Fintype.card (Quotient s))) *
        (Real.exp (-goodPatternGain n Cprior Cfreq gain * m) +
          Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
          4 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)))) →
      ‖∑ s, ∑ t, R s t‖ ≤ Real.exp (-gain * m) +
        5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)) := by
  filter_upwards [movingPattern_five_errors_rate n k hk Cprior Cfreq hCprior hCfreq,
    eventually_ge_atTop (4 : ℝ)] with L herrors hL
  dsimp only
  intro S hS R hR
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  let m := spectatorBulkCount k L
  let A : ℝ := (((4 * n * 2 ^ n) ^ 2 + 4 * n * 2 ^ n : ℕ) : ℝ) * Cprior
  let B : ℝ := (2 * (2 ^ (n + 1) - 1 : ℕ) : ℝ) * Cfreq
  let cost := (2 : ℝ) ^ ((4 * n * 2 ^ n) ^ 2) *
    (max 2 (Real.exp (Cprior * L))) ^ (4 * n * 2 ^ n)
  let err := Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
    4 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hL0 : 0 ≤ L := by linarith
  have hkpow : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hk)
  have hLL : L ≤ (k : ℝ) ^ 4 * L := by nlinarith only [hkpow, hL0]
  have hhalf := spectatorBulkCount_half k L (show 4 ≤ (k : ℝ) ^ 4 * L by linarith)
  have hLm : L ≤ 2 * (m : ℝ) := by dsimp only [m]; linarith
  have hcost : cost ≤ Real.exp (2 * A * m) := by
    apply (movingPattern_total_cost_le_exp n Cprior L hCprior (by linarith)).trans
    apply Real.exp_le_exp.mpr
    change A * L ≤ 2 * A * m
    nlinarith only [hLm, hA]
  have hcard : (Fintype.card (FrequencyTree (S × S) n) : ℝ) ≤ Real.exp (B * m) := by
    rw [pairedFrequencyTree_card, Nat.cast_pow]
    exact frequency_history_pair_card_bound S n Cfreq m hS
  have hgain : cost * (Fintype.card (FrequencyTree (S × S) n) : ℝ) *
      Real.exp (-goodPatternGain n Cprior Cfreq gain * m) ≤ Real.exp (-gain * m) := by
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul hcost hcard (Nat.cast_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [goodPatternGain, A, B]
    ring
  have hsum : ‖∑ s, ∑ t, R s t‖ ≤
      cost * (Fintype.card (FrequencyTree (S × S) n) : ℝ) *
        (Real.exp (-goodPatternGain n Cprior Cfreq gain * m) + err) := by
    have hs (s : Setoid (Bool × MovingSampleIndex n)) :
        ‖∑ t, R s t‖ ≤
          ((Fintype.card (FrequencyTree (S × S) n) : ℝ) *
            (Real.exp (-goodPatternGain n Cprior Cfreq gain * m) + err)) *
          ((2 : ℝ) ^ Fintype.card (Quotient s) *
            (Real.exp (Cprior * L)) ^ (4 * n * 2 ^ n - Fintype.card (Quotient s))) := by
      apply (norm_sum_le_of_le _ (fun t _ => hR s t)).trans_eq
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [err]
      ring
    have hh := movingPattern_error_sum_le n (Real.exp (Cprior * L))
      ((Fintype.card (FrequencyTree (S × S) n) : ℝ) *
        (Real.exp (-goodPatternGain n Cprior Cfreq gain * m) + err))
      (Real.exp_nonneg _) (by dsimp only [err]; positivity) (fun s => ∑ t, R s t) hs
    exact hh.trans_eq (by dsimp only [cost]; ring)
  have he : cost * (Fintype.card (FrequencyTree (S × S) n) : ℝ) * err ≤
      5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)) := herrors S hS
  calc
    _ ≤ _ := hsum
    _ = cost * (Fintype.card (FrequencyTree (S × S) n) : ℝ) *
          Real.exp (-goodPatternGain n Cprior Cfreq gain * m) +
        cost * (Fintype.card (FrequencyTree (S × S) n) : ℝ) * err := by ring
    _ ≤ _ := add_le_add hgain he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateLogFamilyRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap

theorem movingTemplateLogFamilyMatchedCorrelation_pattern_rate
    (ψ : 𝓢(ℝ, ℂ)) (n k : ℕ) (hk : 0 < k)
    (Cfreq Cprior gain : ℝ) (hCfreq : 0 ≤ Cfreq) (hCprior : 1 ≤ Cprior) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
        ∀ (r₀ : ℕ)
          (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
          (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
          (μ : ℕ → primes → ℝ) (ν : MovingRegularSlot n r₀ m → primes → ℝ)
          (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
          (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
          (X Δ hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
          (active : MovingRegularSlot n r₀ m → Bool)
          (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
          (greg : ∀ q : ℕ, ZMod q → ℂ) (outside : List ℕ)
          (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center cb : ℝ)
          (tlog : ℕ) (logSlots : Fin tlog → List (MovingRegularSlot n r₀ m))
          (N : Setoid (Bool × MovingSampleIndex n) → ℕ)
          (e : ∀ s : Setoid (Bool × MovingSampleIndex n), Fin (N s + 1) ≃ MovingRegularSlot n r₀ m ⊕ Quotient s),
        let small := movingTemplateSmall n r₀ m
        let slot := movingTemplateBulk n r₀ m
        let wgt := fun (y : MovingRegularSlot n r₀ m → primes) =>
          ((∏ j, bulkLogCutoffWeight (fun i => ((y i : ℕ) : ℝ)) cb (logSlots j) : ℝ) : ℂ)
        let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
        let Sfreq := (transferFrequencyRange (V n)).erase 0
        let trees := fun (t : FrequencyTree (Sfreq × Sfreq) n) side =>
          frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n side t)
        let err := Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
          4 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))
        let term := fun (t : FrequencyTree (Sfreq × Sfreq) n) (s : Setoid (Bool × MovingSampleIndex n)) =>
          ∑ x : Fin (N s + 1) → primes,
            movingOriginalPatternWeight (e s) μ ν (fun q : primes => (q : ℕ)) n
              (fun i => Quotient.mk'' i)
              (fun x => ((∏ j, bulkLogCutoffWeight (fun i => ((x i : ℕ) : ℝ)) cb
                ((logSlots j).map (fun i => (e s).symm (.inl i))) : ℝ) : ℂ) *
              movingOriginalPatternMatchedObservable (e s) (trees t) small slot perm
                (fun i => Quotient.mk'' i) primes hprimes p g Dq
                (movingPatternRegularSlots (e s) n m small slot).get (fun i => active (movingPatternTemplateEquiv n r₀ m (e s) i))
                (frequencyRoot n (trees t false))
                (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
                  (movingPatternRegularSlots (e s) n m small slot)) greg f outside
                childBound pivotBound ψ X (Real.exp Δ) hi φ G Jleft Jright diagonal u v r w center x) x
        Monotone V → f 0 = 0 →
        (Sfreq.card : ℝ) ≤ Real.exp (Cfreq * m) →
        (∀ s t, ‖term t s‖ ≤
          ((2 : ℝ) ^ Fintype.card (Quotient s) *
            (Real.exp (Cprior * L)) ^ (4 * n * 2 ^ n - Fintype.card (Quotient s))) *
          (Real.exp (-goodPatternGain n Cprior Cfreq gain * m) + err)) →
        ‖movingWeightedMatchedCorrelation p (fun q : primes => (q : ℕ)) outside μ ν
          childBound pivotBound V f g Dq Finset.univ ψ X (Real.exp Δ) hi φ G n small
          (movingPatternBulkLeaves n m slot perm)
          (fun s y x z => wgt y * movingTemplateExternalMultiplier primes hprimes n r₀ m active outside greg s
            φ Jleft Jright diagonal y x z) u v r w center‖ ≤
          Real.exp (-gain * m) + 5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)) := by
  filter_upwards [arithmetic_good_pattern_rate n k hk Cprior Cfreq gain hCprior hCfreq] with L hrate
  dsimp only at hrate ⊢
  intro r₀ primes hprimes p _ μ ν childBound pivotBound V f g Dq X Δ hi φ G
    active perm greg outside Jleft Jright diagonal u v r w center cb tlog logSlots N e
  let m := spectatorBulkCount k L
  let small := movingTemplateSmall n r₀ m
  let slot := movingTemplateBulk n r₀ m
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  let Sfreq := (transferFrequencyRange (V n)).erase 0
  let trees := fun (t : FrequencyTree (Sfreq × Sfreq) n) side =>
    frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n side t)
  let term := fun (t : FrequencyTree (Sfreq × Sfreq) n) (s : Setoid (Bool × MovingSampleIndex n)) =>
    ∑ x : Fin (N s + 1) → primes,
      movingOriginalPatternWeight (e s) μ ν (fun q : primes => (q : ℕ)) n (fun i => Quotient.mk'' i)
        (fun x => ((∏ j, bulkLogCutoffWeight (fun i => ((x i : ℕ) : ℝ)) cb
                ((logSlots j).map (fun i => (e s).symm (.inl i))) : ℝ) : ℂ) *
              movingOriginalPatternMatchedObservable (e s) (trees t) small slot perm (fun i => Quotient.mk'' i)
          primes hprimes p g Dq (movingPatternRegularSlots (e s) n m small slot).get (fun i => active (movingPatternTemplateEquiv n r₀ m (e s) i))
          (frequencyRoot n (trees t false))
          (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
            (movingPatternRegularSlots (e s) n m small slot)) greg f outside childBound pivotBound
          ψ X (Real.exp Δ) hi φ G Jleft Jright diagonal u v r w center x) x
  intro hV hf hcard hterm
  have hsum := hrate Sfreq hcard (fun s t => (‖term t s‖ : ℂ)) (by
    intro s t
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    simpa only [add_assoc] using hterm s t)
  have hnonneg : 0 ≤ ∑ s : Setoid (Bool × MovingSampleIndex n),
      ∑ t : FrequencyTree (Sfreq × Sfreq) n, ‖term t s‖ := by positivity
  simp only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg hnonneg] at hsum
  have hactual := movingTemplateLogFamilyMatchedCorrelation_pattern_bound primes hprimes outside n r₀
    (spectatorBulkCount k L) perm active p μ ν childBound pivotBound V f hf g Dq ψ X (Real.exp Δ)
    hi φ G greg Jleft Jright diagonal u v r w center cb hV tlog logSlots N e
  apply hactual.trans
  rw [Finset.sum_comm]
  exact hsum

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFrequencyModelPage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem frequencyModel_bulk_page_projection {I : Type*} [Fintype I]
    (S : Finset ℤ) (n V cutoff : ℕ) (t : FrequencyTree (S × S) n)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ V) (hcut : V < cutoff)
    (p : I → ℕ) (z : Option PrimitiveRealZero)
    (hp : ∀ i, (p i).Prime ∧ cutoff ≤ p i)
    (hdelete : ∀ e, z = some e → ∀ q,
      deletedConductorPrime e.modulus cutoff = some q → ∀ i, q ≠ p i) :
    pageAtModulus (∏ i, bulkResidueModuli (frequencyModelBase S n t ^ (n - 1 + 2)) p i) z =
      pageAtModulus (frequencyModelBase S n t ^ (n - 1 + 2)) z := by
  have h := frequencyModel_page_projection S n V cutoff t hS hcut ∅ p z
    (by simp) hp (by simp) hdelete
  rw [movingArithmeticModuli_product] at h
  simpa only [Fintype.prod_sum_type, bulkResidueModuli, Fintype.prod_unique,
    Finset.prod_empty, one_pow, one_mul, mul_one] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFrequencyModelRange.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem movingFrequencyModel_bulk_range (n k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (S : Finset ℤ) (N : ℕ) (t : FrequencyTree (S × S) n) (p : Fin m → ℕ),
      (∀ s ∈ S, s ≠ 0) → (∀ s ∈ S, s.natAbs ≤ N) →
      (N : ℝ) ≤ Real.exp (A * m) →
      (∀ i, (p i).Prime) → Function.Injective p → (∀ i, N < p i) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      let r := frequencyModelBase S n t ^ (n - 1 + 2)
      let M := ∏ i, bulkResidueModuli r p i
      0 < r ∧ 0 < M ∧
      Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)) ∧
      M ≤ bulkProgressionCutoff L := by
  let d : ℕ := 2 * (2 ^ (n + 1) - 1) * (n - 1 + 2)
  filter_upwards [bulkResidueModulus_progression_range ((d : ℝ) * A) ((k : ℝ) ^ 4)
    (by positivity) (by positivity), eventually_ge_atTop (0 : ℝ)] with L hL hL0
  dsimp only
  intro S N t p hS hN hbound hp hinj hNp hupper
  let r := frequencyModelBase S n t ^ (n - 1 + 2)
  have hr : 0 < r := pow_pos (frequencyModelBase_pos S n t hS) _
  have hrbound : (r : ℝ) ≤ Real.exp (((d : ℝ) * A) * spectatorBulkCount k L) := by
    simpa only [d, r, mul_assoc] using frequencyModelModulus_exp_bound S N n t
      (A * spectatorBulkCount k L) hN hbound
  refine ⟨hr, bulkResidueModulus_positive r hr p (fun i => (hp i).pos), ?_,
    hL _ r p (spectatorBulkCount_upper k L hL0) hrbound hupper⟩
  apply bulkResidueModuli_pairwise r p hp hinj
  intro i
  exact ((prime_coprime_frequencyModelBase S N (p i) n (hp i) (hNp i)
    (fun s hs => ⟨hS s hs, hN s hs⟩) t).pow_right _).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternDiagonalMaskedPriors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.movingPattern_diagonal_selected_masked_priors_rate
    (P : PublishedProgressionInput) (C : ℝ) (hM : MertensEstimate C) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A Wwin Bφ Dφ c K : ℝ)
    (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (hc : 0 < c) (hK : 0 ≤ K)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      let Cmass := K + 1
      ∀ (lo hi : ℝ) (_hlo : 1 ≤ lo) (_hhi : lo ≤ hi),
      hi - lo ≤ Real.exp (Wwin * m) →
      ∀ (Bidx Cidx : Type) [Fintype Bidx] [Fintype Cidx] (N : ℕ)
        (e : Fin (N + 1) ≃ Bidx ⊕ Cidx) (tierB : Bidx → ℕ)
        (t : Bool → FrequencyTree ℤ n)
        (Sfreq : Finset ℤ) (ft : FrequencyTree (Sfreq × Sfreq) n) (Nfreq Vleaf : ℕ) (D : ℝ)
        (small : TreeLeafTuple (List Bidx) n)
        (slot : (TreeLeafIndex n × Fin m) ↪ Bidx)
        (pattern : Bool × MovingSampleIndex n → Cidx)
        (_rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
        (primes : Finset ℕ) (_hprimes : ∀ p ∈ primes, p.Prime) [Nonempty primes]
        (childBound pivotBound : ℕ → ℕ)
        (f : ℤ → ℂ)
        (outside : List ℕ)
        (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
        (Dq : ∀ i, (ZMod (p i))ˣ) (sets : ∀ i, Finset (ZMod (p i)))
        (primeLo cutoff : ℕ) (tier : primes → ℕ) (X : ℝ) (_j₀ : TreeLeafIndex n × Fin m)
        (φ : ℝ → ℝ) (G : ℕ → ℝ)
        (global : Finset ℕ)
        (Qμ : ℕ → Finset ℕ) (Qν : Bidx → Finset ℕ)
        (active : Fin (movingPatternRegularSlots e n m small slot).length → Bool)
        (sreg : ℤ) (setsReg : ∀ q : ℕ, Finset (ZMod q))
        (Jleft Jright : ℝ) (diagonal : Bool) (uG vG rG sG center : ℝ),
      let μ := fun j => primeSubsetPrior primes (Qμ j)
      let ν := fun j => primeSubsetPrior primes (Qν j)
      let Eprior := Real.exp (Cmass * L)
      let Fw : Bool → {d : ℕ} → MovingSlotData (Fin (N + 1)) d → ℤ → ℂ := fun _ {_} _ => f
      let A₀ := ((2 : ℝ) ^ (2 ^ n * m) * 2 * 3 ^ (2 ^ n * m)) *
        (frequencyLeafWeight (pairedFrequencyLeaf Sfreq Vleaf) n ft *
          ((frequencySplitList Sfreq n ft).map (pairFrequencySupportBound D)).prod)
      let S := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
        (Real.exp ((6 / 1000 : ℝ) * L))
      1 ≤ uG → 1 ≤ rG → uG ≤ vG → rG ≤ sG → vG ≤ uG + 1 → sG ≤ rG + 1 → vG ≤ center + 1 →
      (∀ b : Bool, ∀ i ∈ flattenMovingSlots n ((fun _ => small) b), i ∉ Set.range slot) →
      (∀ i, n ≤ tierB i) →
      (∀ b : Bool, MovingLeafLengthLE n ((fun _ => small) b) r₀) →
      t = (fun b => frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n b ft)) →
      (∀ s ∈ Sfreq, s ≠ 0) → (∀ s ∈ Sfreq, s.natAbs ≤ Nfreq) →
      (∀ b s regular, ‖Fw b (.leaf s regular) s‖ ≤ if s.natAbs ≤ Vleaf then 1 else 0) →
      0 ≤ D → (∀ q : ℕ, q ≠ 0 → q ≤ Nfreq ^ 2 → (q.divisors.card : ℝ) ≤ D) →
      0 < m → (∀ i, 3 ≤ p i) →
      (∀ i, (sets i).Nonempty) → (∀ i, (sets i).card < p i) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      (∀ x, |φ x| ≤ Bφ) → (∀ x y, |φ x - φ y| ≤ Dφ * |x - y|) →
      (∀ x, 1 ≤ |x| → φ x = 0) →
      S ⊆ primes →
      ((global.card + (N + 1) + outside.length : ℕ) : ℝ) ≤ Real.exp (Cmass * L) →
      (∀ q ∈ outside, q.Prime) →
      (∀ j, Qν (slot j) = S \ global) →
      (∀ j, Qμ j ⊆ primes) → (∀ j, Qν j ⊆ primes) →
      (∀ j, c / Real.exp (K * L) ≤ ∑ q ∈ Qμ j, (q : ℝ)⁻¹) →
      (∀ j, c / Real.exp (K * L) ≤ ∑ q ∈ Qν j, (q : ℝ)⁻¹) →
      (∀ j q, q ∈ Qμ j → Real.exp (Real.exp ((1 / 100 : ℝ) * L)) ≤ (q : ℝ)) →
      (∀ j q, q ∈ Qν j → Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (q : ℝ)) →
      (∀ j, active j = false →
        (movingPatternRegularSlots e n m small slot).get j ∉
          Set.range (movingPatternBulkEmbedding e slot)) →
      (∀ q ∈ outside, ∃ i, p i = q) →
      Function.Injective p →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ center →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ rG →
      (Nfreq : ℝ) ≤ Real.exp (A * m) →
      (∀ j, j < n → ∀ q : primes, (q : ℕ) ∈ Qμ j → tier q = j) →
      (∀ j (q : primes), (q : ℕ) ∈ Qν j → tier q = tierB j) →
      Nfreq ≤ primeLo → Nfreq < cutoff → cutoff ≤ primeLo →
      (primeLo : ℝ) < Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) →
      (∀ a : primes, (a : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      (∀ i, cutoff ≤ p i ∧ p i ≤ primeLo) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q →
        ∀ j, q ∉ Qμ j) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ i, p i ≠ q) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ j, q ∉ Qν j) →
      sreg ≠ 0 → sreg.natAbs ≤ Nfreq →
      (∀ q, q.Prime → (setsReg q).Nonempty ∧ (setsReg q).card < q) →
      ‖∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern
        (movingOriginalPatternDiagonalObservable e t small slot pattern primes _hprimes
          p (fun i => normalizedResidueTransform (sets i)) Dq
          (movingPatternRegularSlots e n m small slot).get active sreg
          (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
            (movingPatternRegularSlots e n m small slot))
          (normalizedResidueFamily setsReg) f outside childBound pivotBound ψ X lo hi φ G
          Jleft Jright diagonal uG vG rG sG center) x‖ ≤
        ((2 : ℝ) ^ Fintype.card Cidx *
          Eprior ^ (4 * n * 2 ^ n - Fintype.card Cidx)) *
          (((((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) *
              Bφ ^ (2 ^ n - 1)) ^ 2) * A₀) *
                2 ^ Fintype.card (TreeLeafIndex n × Fin m) +
            Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
            4 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))) := by
  have hfamily := selected_harmonic_family_bounds c K hc hK
  let Cmass := K + 1
  have hCmass : 1 ≤ Cmass := hfamily.1
  filter_upwards [P.movingPattern_diagonal_whole_shell_masked_rate C hM ψ n r₀ k
    A Wwin Bφ Dφ Cmass hA hWwin hCmass hBφ hDφ,
    movingFrequencyModel_bulk_range n k A hA,
    eventually_ge_atTop (max 1 (-Real.log c))] with L hrate hmod hL
  dsimp only
  intro lo hi hlo hhi hwindow Bidx Cidx _ _ N e tierB t Sfreq ft Nfreq Vleaf D small slot pattern rep
    primes hprimes _ childBound pivotBound f outside p _ Dq sets
    primeLo cutoff tier X j₀ φ G global Qμ Qν active sreg setsReg Jleft Jright diagonal uG vG rG sG center
    huG hrG huvG hrsG hvG hsG hvcenter hsmall hB hsmallLen ht hS hN hleaf hD hdiv hm hp
    hsets hsetsp hpupper hφ hlip hφout hShell hdel hout hν
    hμP hνP hμmass hνmass hμrange hνrange hactive houtcover hinjp huBig hrBig
    hNfreq hμtier hνtier hNlo hNcut hcutlo hloReal hupper hpband hdeleteμ hdeletep hdeleteν hsreg hsregN hsetsReg
  let μ := fun j => primeSubsetPrior primes (Qμ j)
  let ν := fun j => primeSubsetPrior primes (Qν j)
  let α := Real.exp (Cmass * L - Real.exp ((39 / 10000 : ℝ) * L))
  let β := Real.exp (Cmass * L - Real.exp ((1 / 100 : ℝ) * L))
  let Vint := Real.exp ((1 / 100 : ℝ) * L)
  let Uall := Real.exp (Real.exp ((11 / 1000 : ℝ) * L))
  obtain ⟨hμ0, hν0, hμsum, hνsum, hμbound, hμα, hνα, hμβ, hμmin⟩ :=
    hfamily.2 L hL primes Bidx Qμ Qν hμP hνP hμmass hνmass hμrange hνrange
  have htiers := selected_harmonic_family_tiers primes Bidx n Qμ Qν tier tierB hμtier hνtier
  have hL0 : 0 ≤ L := le_trans (by norm_num) ((le_max_left _ _).trans hL)
  have hμlo (j) (q : primes) (hq : μ j q ≠ 0) : primeLo < (q : ℕ) := by
    have hr := hμmin j q hq
    have hh : Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤
        Real.exp (Real.exp ((1 / 100 : ℝ) * L)) :=
      Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by linarith only [hL0]))
    exact_mod_cast (hloReal.trans_le (hh.trans hr))
  have hνlo (j) (q : primes) (hq : ν j q ≠ 0) : primeLo < (q : ℕ) := by
    exact_mod_cast (hloReal.trans_le (hνrange j q (primeSubsetPrior_support primes (Qν j) q hq)))
  have hUlog : Real.log Uall ≤ Real.exp ((12 / 1000 : ℝ) * L) := by
    dsimp only [Uall]
    rw [Real.log_exp]
    exact Real.exp_le_exp.mpr (by linarith only [hL0])
  have hUup : Uall ≤ Real.exp (Real.exp ((12 / 1000 : ℝ) * L)) := by
    exact Real.exp_le_exp.mpr (by simpa only [Uall, Real.log_exp] using hUlog)
  obtain ⟨hrpos, hMpos, hcop, hMQ⟩ := hmod Sfreq Nfreq ft p hS hN hNfreq
    (fun i => Fact.out) hinjp (fun i => hNcut.trans_le (hpband i).1) hpupper
  let : NeZero (frequencyModelBase Sfreq n ft ^ (n - 1 + 2)) := ⟨Nat.ne_of_gt hrpos⟩
  let : NeZero (∏ i, bulkResidueModuli (frequencyModelBase Sfreq n ft ^ (n - 1 + 2)) p i) :=
    ⟨Nat.ne_of_gt hMpos⟩
  by_cases htier : ∀ i, movingSampleTier (rep (pattern i)).val.2 = movingSampleTier i.2
  ·
    exact hrate lo hi hlo hhi hwindow Bidx Cidx N e tierB (fun c => movingSampleTier (rep c).val.2) t Sfreq ft Nfreq Vleaf D
      small slot pattern rep primes hprimes childBound pivotBound f outside p hcop Dq sets
      primeLo cutoff tier X j₀ φ G global μ ν active (Real.exp (Cmass * L)) α β Vint Uall sreg setsReg Jleft Jright diagonal uG vG rG sG center
      huG hrG huvG hrsG hvG hsG hvcenter hsmall hB htier hsmallLen ht hS hN hleaf hD hdiv hm hp
      hsets hsetsp hpupper hMQ hφ hlip hφout hShell hdel hout
      (fun j => congrArg (primeSubsetPrior primes) (hν j))
      hμ0 hν0 hμsum hνsum (Real.one_le_exp_iff.mpr (mul_nonneg (by linarith only [hCmass]) hL0))
      (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _) (Real.one_le_exp_iff.mpr (Real.exp_pos _).le)
      hμbound hμα hνα (fun c => hμβ _) (fun c => hμmin _) hupper hactive houtcover hinjp huBig hrBig
      hNfreq le_rfl le_rfl le_rfl rfl hUlog hUup htiers.1 htiers.2 hNlo hNcut hcutlo hμlo hνlo
      hupper hpband
      (fun z hz q hq j a ha heq => hdeleteμ z hz q hq j
        (heq ▸ primeSubsetPrior_support primes (Qμ j) a ha)) hdeletep
      (fun z hz q hq j a ha heq => hdeleteν z hz q hq j
        (heq ▸ primeSubsetPrior_support primes (Qν j) a ha)) hsreg hsregN hsetsReg
  · have hz (H : (Fin (N + 1) → primes) → ℂ) (x) :
        movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern H x = 0 :=
      movingPattern_zero_of_inconsistent_tiers e μ ν (fun q : primes => (q : ℕ))
        pattern rep tier htiers.1 htier H x
    dsimp only [μ, ν] at hz
    simp only [hz, Finset.sum_const_zero, norm_zero]
    have hleaf0 := frequencyLeafWeight_nonneg (pairedFrequencyLeaf Sfreq Vleaf)
      (fun _ => by unfold pairedFrequencyLeaf; split_ifs <;> norm_num) n ft
    have hprod : 0 ≤ ((frequencySplitList Sfreq n ft).map (pairFrequencySupportBound D)).prod := by
      apply List.prod_nonneg
      intro z hz
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hz
      exact pairFrequencySupportBound_nonneg D f
    positivity

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingHarmonicMassBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingRegular_inverse_mass_bound (n s m : ℕ)
    (mass : MovingRegularSlot n s m → ℝ) (L C : ℝ) (hL : 0 < L)
    (hsmall : ∀ j : TreeLeafIndex n × Fin s, Real.exp (-C * L) ≤ mass (j.1, .inl j.2))
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, L ≤ mass (j.1, .inr j.2)) :
    (∏ i, (mass i)⁻¹) ≤
      (L⁻¹) ^ (2 ^ n * m) * Real.exp (C * L * (2 ^ n * s : ℕ)) := by
  have hpoint (j : TreeLeafIndex n) (i : Fin s ⊕ Fin m) :
      (mass (j, i))⁻¹ ≤ Sum.elim (fun _ => Real.exp (C * L)) (fun _ => L⁻¹) i := by
    cases i with
    | inl i =>
      have h := one_div_le_one_div_of_le (Real.exp_pos (-C * L)) (hsmall (j, i))
      simpa only [Sum.elim_inl, one_div, show -C * L = -(C * L) by ring, Real.exp_neg, inv_inv] using h
    | inr i => simpa only [Sum.elim_inr, one_div] using one_div_le_one_div_of_le hL (hbulk (j, i))
  have hnonneg (i : MovingRegularSlot n s m) : 0 ≤ (mass i)⁻¹ := by
    rcases i with ⟨j, i | i⟩
    · exact inv_nonneg.mpr ((Real.exp_pos _).le.trans (hsmall (j, i)))
    · exact inv_nonneg.mpr (hL.le.trans (hbulk (j, i)))
  apply (Finset.prod_le_prod₀ (fun i _ => hnonneg i) (fun i _ => hpoint i.1 i.2)).trans_eq
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, card_treeLeafIndex]
  rw [mul_pow, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul]
  push_cast
  rw [show (s : ℝ) * 2 ^ n * (C * L) = C * L * (2 ^ n * s) by ring]
  ring

theorem factorial_split_upper (N S : ℕ) :
    ((N + S).factorial : ℝ) ≤ 2 ^ (N + S) * (N.factorial : ℝ) * (S.factorial : ℝ) := by
  have h := Nat.mul_le_mul_right (S.factorial)
    (Nat.mul_le_mul_right (N.factorial) (Nat.choose_le_two_pow (N + S) N))
  have hf : (N + S).choose N * N.factorial * S.factorial = (N + S).factorial := by
    simpa only [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right N S)
  rw [hf] at h
  exact_mod_cast h

theorem movingRegular_factorial_harmonic_bound (n s m : ℕ)
    (mass : MovingRegularSlot n s m → ℝ) (L z C : ℝ) (hL : 0 < L) (hz : 0 < z)
    (hm : (m : ℝ) ≤ z * L)
    (hsmall : ∀ j : TreeLeafIndex n × Fin s, Real.exp (-C * L) ≤ mass (j.1, .inl j.2))
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, L ≤ mass (j.1, .inr j.2)) :
    ((Fintype.card (MovingRegularSlot n s m)).factorial : ℝ) * (∏ i, (mass i)⁻¹) ≤
      (2 : ℝ) ^ (2 ^ n * s) * ((2 ^ n * s).factorial : ℝ) *
        Real.exp (C * L * (2 ^ n * s : ℕ)) *
        Real.exp ((Real.log 2 + Real.log z + Real.log (2 ^ n : ℕ)) * (2 ^ n * m : ℕ)) := by
  have hf := factorial_split_upper (2 ^ n * m) (2 ^ n * s)
  have hp := movingRegular_inverse_mass_bound n s m mass L C hL hsmall hbulk
  have hnorm := factorial_harmonic_entropy 1 (2 ^ n * m) L ((2 ^ n : ℕ) * z) hL
    (mul_pos (by positivity) hz) (by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 2 ^ n by positivity)])
  simp only [pow_one, one_mul] at hnorm
  have hp0 : 0 ≤ ∏ i, (mass i)⁻¹ := by
    apply Finset.prod_nonneg
    rintro ⟨j, i | i⟩ _
    · exact inv_nonneg.mpr ((Real.exp_pos _).le.trans (hsmall (j, i)))
    · exact inv_nonneg.mpr (hL.le.trans (hbulk (j, i)))
  rw [movingRegularSlot_card, Nat.mul_add, Nat.add_comm (2 ^ n * s)]
  calc
    _ ≤ (2 ^ (2 ^ n * m + 2 ^ n * s) * ((2 ^ n * m).factorial : ℝ) *
        ((2 ^ n * s).factorial : ℝ)) *
        ((L⁻¹) ^ (2 ^ n * m) * Real.exp (C * L * (2 ^ n * s : ℕ))) :=
      mul_le_mul hf hp hp0 (by positivity)
    _ = (2 ^ (2 ^ n * s) * ((2 ^ n * s).factorial : ℝ) *
        Real.exp (C * L * (2 ^ n * s : ℕ))) *
        (2 ^ (2 ^ n * m) * (((2 ^ n * m).factorial : ℝ) * (L⁻¹) ^ (2 ^ n * m))) := by
      rw [pow_add]
      ring
    _ ≤ (2 ^ (2 ^ n * s) * ((2 ^ n * s).factorial : ℝ) *
        Real.exp (C * L * (2 ^ n * s : ℕ))) *
        (2 ^ (2 ^ n * m) * Real.exp (Real.log ((2 ^ n : ℕ) * z) * (2 ^ n * m : ℕ))) := by
      gcongr
    _ = _ := by
      rw [Real.log_mul (by positivity : ((2 ^ n : ℕ) : ℝ) ≠ 0) hz.ne']
      have ht : (2 : ℝ) ^ (2 ^ n * m) = Real.exp ((2 ^ n * m : ℕ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [ht, ← Real.exp_add]
      congr 2
      ring

end Ostmann

end OAI

end
