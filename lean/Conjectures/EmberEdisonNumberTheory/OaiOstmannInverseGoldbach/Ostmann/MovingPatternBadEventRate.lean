import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkIdentity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalPairDecay
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternNormKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkWeightedErrorRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterResidueComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkMajorant
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RegularMultiplierNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogPrimeBulk
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkDeletionRate

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternKernelNormBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap


theorem PublishedProgressionInput.movingPattern_norm_kernel_bound
    (P : PublishedProgressionInput) {B C Cell : Type*} [Fintype Cell]
    {N n m r₀ : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (hsmall : ∀ b, MovingLeafLengthLE n (small b) r₀)
    (base : Fin (N + 1) → ℕ) (childBound pivotBound : ℕ → ℕ)
    (j₀ : TreeLeafIndex n × Fin m)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ V)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Bφ Dφ : ℝ) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
    (hφ : ∀ x, |φ x| ≤ Bφ) (hlip : ∀ x y, |φ x - φ y| ≤ Dφ * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (L U : ℝ)
    (r : ℕ) [NeZero r]
    (p : Fin m → ℕ) [∀ i, NeZero (p i)]
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (freq : ((TreeLeafIndex n × Fin m) → (ZMod r)ˣ) → ℂ)
    (spec : ∀ i, ((TreeLeafIndex n × Fin m) → (ZMod (p i))ˣ) → ℂ)
    (A : ℝ) (hA : 0 ≤ A) (hf : ∀ a, ‖freq a‖ ≤ A)
    (Q : ℕ) (hQ : 2 ≤ Q) (hMQ : (∏ i, bulkResidueModuli r p i) ≤ Q)
    (primes : Finset ℕ) (u v : (TreeLeafIndex n × Fin m) → Cell → ℝ)
    (hu : ∀ j c, 1 ≤ u j c) (huv : ∀ j c, u j c ≤ v j c)
    (hshort : ∀ j c, v j c ≤ u j c + 1)
    (hmassCell : ∀ j c (a : (ZMod (∏ i, bulkResidueModuli r p i))ˣ),
      ∑ q ∈ primeLogCellSet (∏ i, bulkResidueModuli r p i) a.val.val (u j c) (v j c),
        (q : ℝ)⁻¹ ≤ 2)
    (c₀ : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ)
    (hP : ∀ j, primeCellSupport (∏ i, bulkResidueModuli r p i)
      (fun c : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) ⊆ primes)
    (hsep : ∀ j (c d : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ), c ≠ d →
      ¬Nat.ModEq (∏ i, bulkResidueModuli r p i) c.2.val.val d.2.val.val ∨
        v j c.1 ≤ u j d.1 ∨ v j d.1 ≤ u j c.1)
    (deleted : (TreeLeafIndex n × Fin m) → Finset ℕ)
    (hdeleted : ∀ j, (∑ q ∈ primeCellSupport (∏ i, bulkResidueModuli r p i)
      (fun c : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) \ deleted j, (q : ℝ)⁻¹) ≠ 0)
    (A₀ : ℝ) (hA₀ : 0 ≤ A₀) (H T : ℝ) (Bspec : Fin m → ℝ)
    (hBspec : ∀ i, 0 ≤ Bspec i) :
    let K := movingPatternBulkIntegrand e tierB tierC t small slot perm pattern hB htier
      (fun i => (base i : ℝ)) childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq
      φ G Bφ Dφ hBφ hDφ hφ hlip hout L U
    let W := (movingFourierVariationBudget ψ V lo hi n *
      (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
    let W₀ := ((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) * Bφ ^ (2 ^ n - 1)) ^ 2
    let M := ∏ i, bulkResidueModuli r p i
    let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1)
    let Z := fun j => (∑ q ∈ S j \ deleted j, (q : ℝ)⁻¹)⁻¹
    let label := fun (x : (TreeLeafIndex n × Fin m) → primes) j => primeCellLabel M
      (fun c : Cell × (ZMod M)ˣ => c.2.val.val) (fun c => u j c.1) (fun c => v j c.1) c₀ (x j)
    let a := fun z => freq (bulkResidueEquiv r p hc z).1 *
      ∏ i, spec i ((bulkResidueEquiv r p hc z).2 i)
    let err := fun c : (TreeLeafIndex n × Fin m) → Cell =>
      2 ^ Fintype.card (TreeLeafIndex n × Fin m) * ∑ j,
        bulkKernelPairComparisonBudget ψ V lo hi n
          (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 Bφ Dφ *
          bulkPrimeErrorFactor P Q (u j (c j))
    (∀ y : (TreeLeafIndex n × Fin m) → ℝ, (∀ j, 0 ≤ y j) →
      (Fintype.card ((TreeLeafIndex n × Fin m) → (ZMod M)ˣ) : ℝ)⁻¹ *
        ∑ z, ‖a z * ∏ j, pageGiantWeight P Q M (z j).val.val (y j)‖ ≤ A₀) →
    (∀ i z, ‖spec i z‖ ≤ Bspec i) →
    (∀ j, Z j * ∑ c, ∫ x in Set.Ioc (u j c) (v j c), (x : ℝ)⁻¹ ≤ 2) →
    (∀ j, Z j ≤ Real.exp H) →
    (∀ j q, q ∈ S j \ deleted j → Real.exp T ≤ (q : ℝ)) →
    ‖∑ x : (TreeLeafIndex n × Fin m) → primes,
      ((∏ j, primeSubsetPrior primes (S j \ deleted j) (x j) : ℝ) : ℂ) *
        (if Function.Injective x then a (fun j => (label x j).2) *
          K (fun j => Real.log (x j : ℕ)) else 0)‖ ≤
      (W₀ * A₀) * 2 ^ Fintype.card (TreeLeafIndex n × Fin m) +
        (∏ j, Z j) * ∑ c : (TreeLeafIndex n × Fin m) → Cell, ∑ z, ‖a z‖ * err c +
        (A * (∏ i, Bspec i) * W) * (Fintype.card (TreeLeafIndex n × Fin m) : ℝ) ^ 2 *
          Real.exp (H - T) +
        (A * (∏ i, Bspec i) * W) * ((∏ j, (1 + Z j * ∑ q ∈ S j ∩ deleted j, (q : ℝ)⁻¹)) - 1) := by
  intro K W W₀ M S Z label a err hlocal hspec hmass hZ hlow
  have hW : 0 ≤ W := sq_nonneg _
  have hk : ∀ z, ‖K z‖ ≤ W := movingPatternBulkIntegrand_norm e tierB tierC t small slot perm pattern hB htier
    (fun i => (base i : ℝ)) childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq
    φ G Bφ Dφ hBφ hDφ hφ hlip hout L U
  have hk₀ : ∀ z, ‖K z‖ ≤ W₀ := movingPatternBulkIntegrand_norm_window e tierB tierC t small slot perm pattern hB htier
    (fun i => (base i : ℝ)) childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq
    φ G Bφ Dφ hBφ hDφ hφ hlip hout L U
  have herr (c : (TreeLeafIndex n × Fin m) → Cell)
      (z : (TreeLeafIndex n × Fin m) → (ZMod M)ˣ) :
      ‖(∫ y, K y ∂Measure.pi (fun j => primeLogCellMeasure M (z j).val.val (u j (c j)) (v j (c j)))) -
        ∫ y, K y ∂Measure.pi (fun j => primeGiantMeasure P Q M (z j).val.val (u j (c j)) (v j (c j)))‖ ≤
        err c :=
    P.movingPatternBulkIntegrand_comparison e tierB tierC t small slot perm pattern hB htier
      (fun i => (base i : ℝ)) childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq φ G Bφ Dφ
      hBφ hDφ hφ hlip hout L U hsmall hQ (fun _ => ∏ i, bulkResidueModuli r p i)
      (fun j => (z j).val.val) (fun j => u j (c j)) (fun j => v j (c j))
      (fun _ => Nat.pos_of_ne_zero (NeZero.ne _)) (fun _ => hMQ)
      (fun j => ZMod.val_coe_unit_coprime (z j)) (fun j => hu j (c j))
      (fun j => huv j (c j)) (fun j => hshort j (c j)) (fun j => hmassCell j (c j) (z j))
  have hn (x : (TreeLeafIndex n × Fin m) → primes) :
      ‖a (fun j => (label x j).2) * K (fun j => Real.log (x j : ℕ))‖ ≤ A * (∏ i, Bspec i) * W := by
    rw [norm_mul]
    apply mul_le_mul _ (hk _) (norm_nonneg _) (mul_nonneg hA (Finset.prod_nonneg fun i _ => hBspec i))
    change ‖freq _ * ∏ i, spec i _‖ ≤ _
    rw [norm_mul, norm_prod]
    exact mul_le_mul (hf _) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => hspec i _)) (Finset.prod_nonneg fun _ _ => norm_nonneg _) hA
  have hb := original_absolute_bulk_bound primes M u v
    (fun j c => lt_of_lt_of_le zero_lt_one (hu j c)) c₀ hP hsep deleted hdeleted
    K a P Q W₀ A₀ (sq_nonneg _) hA₀ hk₀
    (by
      intro y hy
      have hy' := hlocal y hy
      simp only [finite_univ_canonical, Fintype.card_eq_nat_card] at hy' ⊢
      exact hy') (fun c _ => err c) herr H T
    (A * (∏ i, Bspec i) * W)
    (mul_nonneg (mul_nonneg hA (Finset.prod_nonneg fun i _ => hBspec i)) hW)
  have hh := hb hmass hZ hlow hn
  simp only [finite_univ_canonical, Fintype.card_eq_nat_card] at hh ⊢
  exact hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternMixedPrimeNormBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap

section
variable {B C Cell : Type*} [Fintype Cell] {N n m : ℕ}
  (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
  (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
  (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
  (pattern : Bool × MovingSampleIndex n → C)
  (hsmall : ∀ b, ∀ i ∈ flattenMovingSlots n (small b), i ∉ Set.range slot)
  (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
  (base : Fin (N + 1) → ℕ) (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
  (hbase : ∀ i ∉ Set.range (movingPatternBulkEmbedding e slot), (base i).Prime)
  (childBound pivotBound : ℕ → ℕ)
  (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
  (F : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℂ)
  (E : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℤ → ℤ → ℝ)
  (outside : List ℕ) (R : ℤ) (r : ℕ) [NeZero r]
  (hR : ∀ b, (movingPatternFinBulkData e n m t small slot perm pattern b).frequencyProduct ∣ R)
  (hr : R ^ (n + 1) ∣ (r : ℤ))
  (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
  (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
  (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
  (twist : ∀ i, Bool → (ZMod (p i))ˣ)
  (P : PublishedProgressionInput) (Q Qfreq : ℕ) (y : ℝ)
  (j₀ : TreeLeafIndex n × Fin m) (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ)
  (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
  (hV : ∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ V)
  (φ : ℝ → ℝ) (G : ℕ → ℝ) (Bφ Dφ : ℝ) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
  (hφ : ∀ x, |φ x| ≤ Bφ) (hlip : ∀ x y, |φ x - φ y| ≤ Dφ * |x - y|)
  (hφout : ∀ x, 1 ≤ |x| → φ x = 0) (L U : ℝ)

include hsmall hB htier hR hr hg hV hBφ hDφ hφ hlip hφout j₀ in

theorem PublishedProgressionInput.movingPattern_original_mixed_prime_norm_bound
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (r₀ : ℕ) (hsmallLen : ∀ b, MovingLeafLengthLE n (small b) r₀)
    (hy : 0 ≤ y) (hQ : 2 ≤ Q) (hMQ : (∏ i, bulkResidueModuli r p i) ≤ Q)
    (u v : (TreeLeafIndex n × Fin m) → Cell → ℝ)
    (hu : ∀ j c, 1 ≤ u j c) (huv : ∀ j c, u j c ≤ v j c)
    (hshort : ∀ j c, v j c ≤ u j c + 1)
    (hmassCell : ∀ j c (a : (ZMod (∏ i, bulkResidueModuli r p i))ˣ),
      ∑ q ∈ primeLogCellSet (∏ i, bulkResidueModuli r p i) a.val.val (u j c) (v j c),
        (q : ℝ)⁻¹ ≤ 2)
    (c₀ : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ)
    (hP : ∀ j, primeCellSupport (∏ i, bulkResidueModuli r p i)
      (fun c : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) ⊆ primes)
    (hsep : ∀ j (c d : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ), c ≠ d →
      ¬Nat.ModEq (∏ i, bulkResidueModuli r p i) c.2.val.val d.2.val.val ∨
        v j c.1 ≤ u j d.1 ∨ v j d.1 ≤ u j c.1)
    (deleted : (TreeLeafIndex n × Fin m) → Finset ℕ)
    (hdeleted : ∀ j, (∑ q ∈ primeCellSupport (∏ i, bulkResidueModuli r p i)
      (fun c : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) \ deleted j, (q : ℝ)⁻¹) ≠ 0)
    (hdeletedBase : ∀ j i, i ∉ Set.range (movingPatternBulkEmbedding e slot) → base i ∈ deleted j)
    (hout : ∀ q ∈ outside, q.Prime) (hdeletedOut : ∀ j q, q ∈ outside → q ∈ deleted j)
    (Kspec : Fin m → ℝ) (hKspec : ∀ i, 0 ≤ Kspec i)
    (hgnorm : ∀ i z, ‖g i z‖ ≤ Kspec i)
    (A₀ : ℝ) (hA₀ : 0 ≤ A₀) (H T : ℝ) :
    let data := movingPatternFinBulkData e n m t small slot perm pattern
    let freq := frozenBulkFrequencyFactor base (movingPatternBulkEmbedding e slot) outside
      F E data childBound R r P Qfreq y
    let spec := fun i => frozenBulkSpectatorHaar base n m t
      (fun b => movingPatternFiniteSmall e n (small b)) (movingPatternFiniteSamples e n pattern)
      (twist i) perm (g i)
    let A := 2 * (‖movingDataWeight (F false) (E false) (data false)‖ *
      ‖movingDataWeight (F true) (E true) (data true)‖)
    let W := (movingFourierVariationBudget ψ V lo hi n *
      (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
    let W₀ := ((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) * Bφ ^ (2 ^ n - 1)) ^ 2
    let M := ∏ i, bulkResidueModuli r p i
    let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1)
    let Z := fun j => (∑ q ∈ S j \ deleted j, (q : ℝ)⁻¹)⁻¹
    let a := fun z => freq (bulkResidueEquiv r p hc z).1 *
      ∏ i, spec i ((bulkResidueEquiv r p hc z).2 i)
    let err := fun c : (TreeLeafIndex n × Fin m) → Cell =>
      2 ^ Fintype.card (TreeLeafIndex n × Fin m) * ∑ j,
        bulkKernelPairComparisonBudget ψ V lo hi n
          (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 Bφ Dφ *
          bulkPrimeErrorFactor P Q (u j (c j))
    (∀ z : (TreeLeafIndex n × Fin m) → ℝ, (∀ j, 0 ≤ z j) →
      (Fintype.card ((TreeLeafIndex n × Fin m) → (ZMod M)ˣ) : ℝ)⁻¹ *
        ∑ w, ‖a w * ∏ j, pageGiantWeight P Q M (w j).val.val (z j)‖ ≤ A₀) →
    (∀ j, Z j * ∑ c, ∫ x in Set.Ioc (u j c) (v j c), (x : ℝ)⁻¹ ≤ 2) →
    (∀ j, Z j ≤ Real.exp H) →
    (∀ j q, q ∈ S j \ deleted j → Real.exp T ≤ (q : ℝ)) →
    ‖∑ x : (TreeLeafIndex n × Fin m) → primes,
      ((∏ j, primeSubsetPrior primes (S j \ deleted j) (x j) : ℝ) : ℂ) *
        movingPatternPrimeBulkHaar e t small slot perm pattern base primes hprimes hbase
          childBound pivotBound hfreq F E outside R r p g twist P Qfreq y ψ X lo hi hlo hhi φ G L U x‖ ≤
      (W₀ * A₀) * 2 ^ Fintype.card (TreeLeafIndex n × Fin m) +
        (∏ j, Z j) * ∑ c : (TreeLeafIndex n × Fin m) → Cell, ∑ z, ‖a z‖ * err c +
        (A * (∏ i, Kspec i ^ (2 ^ (n + 1))) * W) *
          (Fintype.card (TreeLeafIndex n × Fin m) : ℝ) ^ 2 * Real.exp (H - T) +
        (A * (∏ i, Kspec i ^ (2 ^ (n + 1))) * W) *
          ((∏ j, (1 + Z j * ∑ q ∈ S j ∩ deleted j, (q : ℝ)⁻¹)) - 1) := by
  intro data freq spec A W W₀ M S Z a err hlocal hmass hZ hlow
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hf (z) : ‖freq z‖ ≤ A :=
    frozenBulkFrequencyFactor_norm_le base (movingPatternBulkEmbedding e slot) outside
      F E data childBound R r P Qfreq y hy z
  have hspec (i) (z) : ‖spec i z‖ ≤ Kspec i ^ (2 ^ (n + 1)) :=
    frozenBulkSpectatorHaar_norm_le base n m t _ _ (twist i) perm (g i) (Kspec i)
      (hKspec i) (hgnorm i) z
  have heq := movingPatternPrimeBulkHaar_mean e tierB tierC t small slot perm pattern hsmall hB htier
    base primes hprimes hbase childBound pivotBound hfreq F E outside R r hR hr p hc g hg twist
    P Qfreq y j₀ ψ X lo hi V hlo hhi hV φ G Bφ Dφ hBφ hDφ hφ hlip hφout L U
    u v c₀ S deleted (fun _ => Finset.Subset.refl _) hdeletedBase hout hdeletedOut
  dsimp only at heq
  rw [heq]
  have hb := P.movingPattern_norm_kernel_bound e tierB tierC t small slot perm pattern hB htier
    hsmallLen base childBound pivotBound j₀ ψ X lo hi V hlo hhi hV φ G Bφ Dφ hBφ hDφ
    hφ hlip hφout L U r p hc freq spec A hA hf Q hQ hMQ primes u v hu huv hshort
    hmassCell c₀ hP hsep deleted hdeleted A₀ hA₀ H T (fun i => Kspec i ^ (2 ^ (n + 1)))
    (fun i => pow_nonneg (hKspec i) _)
  exact hb hlocal hspec hmass hZ hlow

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSymmetrizedProductLower.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingSymmetrizedTemplateCoefficient {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (u : TreeLeafIndex n × Fin 4 → σ) (y : MovingRegularSlot n r m → σ)
    (XL XR : ℕ) : ℂ :=
  mixedBulkSymmetrize n m (movingTemplateBulk n r m)
    (fun _ z _ _ => movingTemplateCoefficient value outside μ childBound pivotBound V F φ G
      n (4 + r) m s (movingRestoreSample n r m u z) XL XR) 0 y 0 0

theorem selectedBulkSample_prod {B J A M : Type*} [Fintype B] [CommMonoid M]
    (slot : J ↪ B) (e : Equiv.Perm J) (value : A → M) (y : B → A) :
    (∏ i, value (selectedBulkSample slot e y i)) = ∏ i, value (y i) := by
  exact (selectedBulkPerm slot e).symm.prod_comp (fun i => value (y i))

theorem movingSymmetrizedTemplateCoefficient_full_product_lower {σ : Type} [Fintype σ]
    (value tier : σ → ℕ) (hvalue : ∀ a, 0 < value a) (k : ℕ)
    (outside : List ℕ) (cb cd : ℝ) (μ : ℕ → σ → ℝ)
    (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (u : TreeLeafIndex n × Fin 4 → σ) (hu : (∏ i, μ n (u i)) ≠ 0)
    (y : MovingRegularSlot n r m → σ) (hn : n < k)
    (hsmall : ∀ j : TreeLeafIndex n × Fin r, tier (y (j.1, .inl j.2)) ≠ k)
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, tier (y (j.1, .inr j.2)) = k)
    (lower : TreeLeafIndex n × Fin r → ℝ)
    (hlower : ∀ j, Real.exp (lower j) ≤ (value (y (j.1, .inl j.2)) : ℝ))
    (XL XR : ℕ)
    (h : movingSymmetrizedTemplateCoefficient value outside μ childBound pivotBound V
      (fun x s => (movingBulkLeafLogWeight value tier k outside cb cd x.data : ℂ) * F x s)
      φ G n r m s u y XL XR ≠ 0) :
    Real.exp ((∑ j, lower j) + (2 ^ n : ℕ) * (cb - 1)) ≤
      ((∏ i, value (y i) : ℕ) : ℝ) := by
  obtain ⟨e, he⟩ := mixedBulkSymmetrize_ne_zero n m (movingTemplateBulk n r m) _ 0 y 0 0 h
  have hs (j : TreeLeafIndex n × Fin r) :
      tier (selectedBulkSample (movingTemplateBulk n r m) e y (j.1, .inl j.2)) ≠ k := by
    rw [selectedBulkSample_template_small]
    exact hsmall j
  have hb (j : TreeLeafIndex n × Fin m) :
      tier (selectedBulkSample (movingTemplateBulk n r m) e y (j.1, .inr j.2)) = k := by
    change tier (selectedBulkSample (movingTemplateBulk n r m) e y
      (movingTemplateBulk n r m j)) = k
    rw [selectedBulkSample_bulk]
    exact hbulk (e.symm j)
  have hl (j : TreeLeafIndex n × Fin r) :
      Real.exp (lower j) ≤
        (value (selectedBulkSample (movingTemplateBulk n r m) e y (j.1, .inl j.2)) : ℝ) := by
    rw [selectedBulkSample_template_small]
    exact hlower j
  have hp := movingTemplateCoefficient_restored_full_product_lower value tier hvalue k outside cb cd
    μ hμ childBound pivotBound V F φ G n r m s u hu
    (selectedBulkSample (movingTemplateBulk n r m) e y) hn hs hb lower hl XL XR he
  rwa [selectedBulkSample_prod] at hp

theorem movingSymmetrizedTemplateCoefficient_full_harmonic_cost_le {σ : Type} [Fintype σ]
    (value tier : σ → ℕ) (hvalue : ∀ a, 0 < value a) (k : ℕ)
    (outside : List ℕ) (cb cd : ℝ) (μ : ℕ → σ → ℝ)
    (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (u : TreeLeafIndex n × Fin 4 → σ) (hu : (∏ i, μ n (u i)) ≠ 0)
    (y : MovingRegularSlot n r m → σ) (hn : n < k)
    (hsmall : ∀ j : TreeLeafIndex n × Fin r, tier (y (j.1, .inl j.2)) ≠ k)
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, tier (y (j.1, .inr j.2)) = k)
    (lower : TreeLeafIndex n × Fin r → ℝ)
    (hlower : ∀ j, Real.exp (lower j) ≤ (value (y (j.1, .inl j.2)) : ℝ))
    (XL XR : ℕ) (Q : MovingRegularSlot n r m → Finset ℕ) (cg Gmin : ℝ)
    (hX : Real.exp Gmin ≤ (XR : ℝ))
    (h : movingSymmetrizedTemplateCoefficient value outside μ childBound pivotBound V
      (fun x s => (movingBulkLeafLogWeight value tier k outside cb cd x.data : ℂ) * F x s)
      φ G n r m s u y XL XR ≠ 0) :
    (Real.exp cg / XR) * ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹) * ((∏ i, value (y i) : ℕ) : ℝ)⁻¹ ≤
      Real.exp (cg - Gmin - ((∑ j, lower j) + (2 ^ n : ℕ) * (cb - 1))) *
        ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
          (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹) := by
  exact moving_harmonic_full_counterpart_le n r m Q cg Gmin
    ((∑ j, lower j) + (2 ^ n : ℕ) * (cb - 1)) XR (value ∘ y) hX
    (movingSymmetrizedTemplateCoefficient_full_product_lower value tier hvalue k outside cb cd μ hμ
      childBound pivotBound V F φ G n r m s u hu y hn hsmall hbulk lower hlower XL XR h)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSymmetrizedMaskedKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingBulkAveragedTemplateCoefficient {A : Type} [Fintype A]
    (value : A → ℕ) (outside : List ℕ) (μ : ℕ → A → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState A → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (x : MovingRegularSlot n r m → A) (XL XR : ℕ) : ℂ :=
  mixedBulkSymmetrize n m (movingTemplateBulk n r m)
    (fun _ y _ _ => movingTemplateCoefficient value outside μ childBound pivotBound V F φ G
      n r m s y XL XR) 0 x 0 0

theorem movingBulkAveragedTemplateCoefficient_restore {A : Type} [Fintype A]
    (value : A → ℕ) (outside : List ℕ) (μ : ℕ → A → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState A → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (u : TreeLeafIndex n × Fin 4 → A) (y : MovingRegularSlot n r m → A) (XL XR : ℕ) :
    movingBulkAveragedTemplateCoefficient value outside μ childBound pivotBound V F φ G
      n (4 + r) m s (movingRestoreSample n r m u y) XL XR =
    movingSymmetrizedTemplateCoefficient value outside μ childBound pivotBound V F φ G
      n r m s u y XL XR := by
  simp only [movingBulkAveragedTemplateCoefficient, movingSymmetrizedTemplateCoefficient,
    mixedBulkSymmetrize, finiteFamilyAverage, movingRestoreSample_bulk_action]

theorem movingBulkAveragedTemplateCoefficient_nonzero_injective {A : Type} [Fintype A]
    (value : A → ℕ) (hprime : ∀ a, (value a).Prime)
    (outside : List ℕ) (μ : ℕ → A → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState A → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (x : MovingRegularSlot n r m → A) (XL XR : ℕ)
    (h : movingBulkAveragedTemplateCoefficient value outside μ childBound pivotBound V F φ G
      n r m s x XL XR ≠ 0) : Function.Injective (value ∘ x) := by
  obtain ⟨e, he⟩ := mixedBulkSymmetrize_ne_zero n m (movingTemplateBulk n r m) _ 0 x 0 0 h
  have hi := movingTemplateCoefficient_nonzero_injective value outside μ childBound pivotBound V
    F φ G n r m s (selectedBulkSample (movingTemplateBulk n r m) e x) XL XR
    (fun i => hprime _) he
  exact (selectedBulkSample_injective_iff (movingTemplateBulk n r m) e value x).mp hi

noncomputable def movingSymmetrizedMaskedTemplateKernel
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (x : MovingRegularSlot n (4 + r) m → P) (p X : ℕ) (s : ℤ) : ℝ :=
  let q := fun i => (x i : ℕ)
  let _ : ∀ i, Fact (q i).Prime := fun i => ⟨hP _ (x i).property⟩
  ‖movingBulkAveragedTemplateCoefficient Subtype.val outside μ childBound pivotBound V F φ G
      n (4 + r) m s x p X‖ ^ 2 *
    naturalRegularMultiplier q (movingRestoredActive n r m) s
      (fun i => ((outside.prod * tupleCofactor q i : ℕ) : ZMod (q i)))
      (fun i => greg (q i)) p X

theorem movingSymmetrizedMaskedTemplateKernel_restore
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (u : TreeLeafIndex n × Fin 4 → P) (y : MovingRegularSlot n r m → P)
    (p X : ℕ) (s : ℤ) :
    movingSymmetrizedMaskedTemplateKernel P hP outside μ childBound pivotBound V F φ G n r m greg
      (movingRestoreSample n r m u y) p X s =
    ‖movingSymmetrizedTemplateCoefficient Subtype.val outside μ childBound pivotBound V F φ G
        n r m s u y p X *
      primeProductTransform greg (p * (∏ i, (u i : ℕ)) * outside.prod * X)
        (∏ i, (y i : ℕ)) s‖ ^ 2 := by
  unfold movingSymmetrizedMaskedTemplateKernel
  dsimp only
  rw [movingBulkAveragedTemplateCoefficient_restore]
  by_cases hC : movingSymmetrizedTemplateCoefficient Subtype.val outside μ childBound pivotBound V
      F φ G n r m s u y p X = 0
  · simp only [hC, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
  have hfull : Function.Injective (Subtype.val ∘ movingRestoreSample n r m u y) :=
    movingBulkAveragedTemplateCoefficient_nonzero_injective Subtype.val
      (fun a => hP _ a.property) outside μ childBound pivotBound V F φ G n (4 + r) m s
      (movingRestoreSample n r m u y) p X (by rwa [movingBulkAveragedTemplateCoefficient_restore])
  have hy : Function.Injective (Subtype.val ∘ y) := by
    intro i j hij
    apply Sum.inr.inj
    apply (movingReverseTemplate n r m).injective
    apply hfull
    simpa only [Function.comp_apply, movingRestoreSample, Equiv.symm_apply_apply,
      Sum.elim_inr] using hij
  have he := naturalRegularMultiplier_restored_primeProduct Subtype.val
    (fun a : P => hP _ a.property) n r m u y hy greg outside.prod p X s
  dsimp only at he
  simp only [Function.comp_def] at he
  rw [he, norm_mul, mul_pow]
  congr 3
  ac_rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSymmetrizedMaskedEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingSymmetrizedMaskedTemplateEnergy
    (P Pg I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (Q : MovingRegularSlot n r m → Finset ℕ) (greg : ∀ q : ℕ, ZMod q → ℂ)
    (weight : (MovingRegularSlot n (4 + r) m → P) → ℝ) : ℝ :=
  ∑ x : MovingRegularSlot n (4 + r) m → P,
    (∏ i, movingTemplateRestoredPrior n r m (μ n) (fun i => primeSubsetPrior P (Q i)) i (x i)) *
      (weight x * ∑ p ∈ I, φ (Real.log p - G (n + 1)) *
        ∑ X : Pg, smoothGiantPrior Pg φ (G (n + 1)) X *
          ∑ s : transferFrequencyRange (V n),
            movingSymmetrizedMaskedTemplateKernel P hP outside μ childBound pivotBound V F φ G n r m
              greg x p X s.val)

theorem movingSymmetrizedMaskedTemplateKernel_nonneg
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (x : MovingRegularSlot n (4 + r) m → P) (p X : ℕ) (s : ℤ) :
    0 ≤ movingSymmetrizedMaskedTemplateKernel P hP outside μ childBound pivotBound V F φ G n r m greg x p X s := by
  unfold movingSymmetrizedMaskedTemplateKernel
  dsimp only
  apply mul_nonneg (sq_nonneg _)
  unfold naturalRegularMultiplier
  apply Finset.prod_nonneg
  intro i _
  split <;> positivity


theorem movingSymmetrizedMaskedTemplateEnergy_weight_le
    (P Pg I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (hμ : ∀ j a, 0 ≤ μ j a)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (hφ : ∀ t, 0 ≤ φ t) (G : ℕ → ℝ) (n r m : ℕ)
    (Q : MovingRegularSlot n r m → Finset ℕ) (greg : ∀ q : ℕ, ZMod q → ℂ)
    (weight : (MovingRegularSlot n (4 + r) m → P) → ℝ) (B : ℝ)
    (hweight : ∀ x, (∏ i, movingTemplateRestoredPrior n r m (μ n)
      (fun i => primeSubsetPrior P (Q i)) i (x i)) ≠ 0 → weight x ≤ B) :
    movingSymmetrizedMaskedTemplateEnergy P Pg I hP outside μ childBound pivotBound V F φ G n r m Q greg weight ≤
      B * movingSymmetrizedMaskedTemplateEnergy P Pg I hP outside μ childBound pivotBound V F φ G n r m Q greg (fun _ => 1) := by
  unfold movingSymmetrizedMaskedTemplateEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  let mass := ∏ i, movingTemplateRestoredPrior n r m (μ n) (fun i => primeSubsetPrior P (Q i)) i (x i)
  have hm : 0 ≤ mass := by
    apply Finset.prod_nonneg
    intro i _
    unfold movingTemplateRestoredPrior
    cases he : (movingReverseTemplate n r m).symm i with
    | inl j => exact hμ n (x i)
    | inr j => exact primeSubsetPrior_nonneg P (Q j) (x i)
  by_cases hz : mass = 0
  · change mass * _ ≤ B * (mass * _)
    simp only [hz, zero_mul, mul_zero, le_refl]
  have hE : 0 ≤ ∑ p ∈ I, φ (Real.log p - G (n + 1)) *
      ∑ X : Pg, smoothGiantPrior Pg φ (G (n + 1)) X *
        ∑ s : transferFrequencyRange (V n),
          movingSymmetrizedMaskedTemplateKernel P hP outside μ childBound pivotBound V F φ G n r m greg x p X s.val := by
    apply Finset.sum_nonneg
    intro p _
    apply mul_nonneg (hφ _)
    apply Finset.sum_nonneg
    intro X _
    apply mul_nonneg (smoothGiantPrior_nonneg Pg φ (G (n + 1)) hφ X)
    exact Finset.sum_nonneg (fun s _ => movingSymmetrizedMaskedTemplateKernel_nonneg P hP outside μ
      childBound pivotBound V F φ G n r m greg x p X s.val)
  have ht := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hweight x hz) hE) hm
  convert ht using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOuterHaarComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
universe u
open Filter MeasureTheory
open scoped BigOperators Classical SchwartzMap

theorem PublishedProgressionInput.moving_outer_prime_haar_rate (P : PublishedProgressionInput)
    (n : ℕ) (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (σ : Type u) (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
      (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
      (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright B D : ℝ) (_hB : 0 ≤ B) (_hD : 0 ≤ D)
      (_hφ : ∀ x, |φ x| ≤ B) (_hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
      (_hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool) (V : ℝ), (∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V)) →
      ∀ Q q : ℕ, 2 ≤ Q → ∀ hq : 1 ≤ q, q ≤ Q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ u v r s : ℝ,
      Real.exp ((49 / 1000 : ℝ) * L) ≤ u → u ≤ v → v ≤ u + 1 →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ r → r ≤ s → s ≤ r + 1 →
      Real.log (q : ℝ) ≤ Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ c : ℕ → ℕ → ℂ,
      (∀ a ∈ reducedResidues q, ∀ b ∈ reducedResidues q,
      2 * (‖c a b‖ * giantOuterScalar diagonal) * movingOuterVariationBudget ψ V lo hi n B D diagonal ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L))) →
      letI : NeZero q := ⟨by omega⟩
      let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
      ‖(∑ b ∈ reducedResidues q, ∑ a ∈ reducedResidues q,
          complexPrimeInterval q b r s (fun y => complexPrimeInterval q a u v (fun x =>
            c a b * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y)))) -
        (∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
          movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y) *
            correctedPrimePairAverage P Q q c x y / ((x : ℂ) * (y : ℂ)))‖ ≤
        Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L)) := by
  filter_upwards [P.moving_outer_prime_residue_sum_rate n C d,
    eventually_ge_atTop (0 : ℝ)] with L hL hL0
  intro σ value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout
    diagonal V hV Q q hQ hq hqQ hlog u v r s hu huv hshort hr hrs hrshort hqlog c hbudget
  have hL := hL σ
  have : NeZero q := ⟨by omega⟩
  let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
  let H := fun x y => movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y)
  have h := hL value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D
    hB hD hφ hlip hout diagonal V hV Q q hQ hq hqQ hlog u v r s hu huv hshort hr hrs hrshort hqlog c hbudget
  dsimp only at h ⊢
  have hmeas : Measurable (Function.uncurry H) := by
    have hh := measurable_exp_pair_mul
      (movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal)
      (measurable_movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout diagonal) (1 : ℂ)
    simpa only [one_mul] using hh
  have hnorm (x y : ℝ) : ‖H x y‖ ≤
      (((SchwartzMap.seminorm ℝ 0 0 ψ) ^ (2 ^ n) * B ^ (2 ^ n - 1)) ^ 2 *
        (giantOuterScalar diagonal * (2 * B + D * (Real.exp 2 - 1)) ^ 2 * (if diagonal then 1 + Real.exp 2 else 2))) := by
    dsimp only [H, movingOuterKernel]
    rw [norm_mul]
    exact mul_le_mul (movingRealKernelPair_norm value T nodes ψ X lo hi hlo hhi φ G B hB hφ _ _)
      (giantOuterWeight_norm φ Jleft Jright B D hB hD hφ hlip hout diagonal _ _) (norm_nonneg _) (by positivity)
  have hu1 : 1 ≤ u := (Real.one_le_exp (by positivity)).trans hu
  have hr1 : 1 ≤ r := (Real.one_le_exp (by positivity)).trans hr
  rw [primeGiantMeasure_pair_haar_integral P Q q u v r s hu1 hr1 H hmeas _ hnorm c] at h
  exact h

theorem PublishedProgressionInput.moving_outer_mixed_haar_rate (P : PublishedProgressionInput)
    (n : ℕ) (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (σ : Type u) (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
      (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
      (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright B D : ℝ) (_hB : 0 ≤ B) (_hD : 0 ≤ D)
      (_hφ : ∀ x, |φ x| ≤ B) (_hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
      (_hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool) (V : ℝ), (∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V)) →
      ∀ Q q : ℕ, 2 ≤ Q → ∀ hq : 1 ≤ q, q ≤ Q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ u v r s J : ℝ,
      Real.exp ((49 / 1000 : ℝ) * L) ≤ J → u ≤ v → v ≤ u + 1 → v ≤ J + 1 →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ r → r ≤ s → s ≤ r + 1 →
      Real.log (q : ℝ) ≤ Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ c : ℕ → ℕ → ℂ,
      (∀ a ∈ Finset.range q, ∀ b ∈ reducedResidues q,
      2 * (‖c a b‖ * giantOuterScalar diagonal) * movingOuterVariationBudget ψ V lo hi n B D diagonal ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L))) →
      letI : NeZero q := ⟨by omega⟩
      let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
      ‖(∑ b ∈ reducedResidues q, ∑ a ∈ Finset.range q,
          complexPrimeInterval q b r s (fun y => complexIntegerInterval q a u v J (fun x =>
            c a b * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y)))) -
        (∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
          movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y) *
            (Real.exp (x - J) : ℂ) * correctedMixedPairAverage P Q q c y / (y : ℂ))‖ ≤
        Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L)) := by
  filter_upwards [P.moving_outer_mixed_residue_sum_rate n C d,
    eventually_ge_atTop (0 : ℝ)] with L hL hL0
  intro σ value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout
    diagonal V hV Q q hQ hq hqQ hlog u v r s J hJ huv hshort hvJ hr hrs hrshort hqlog c hbudget
  have hL := hL σ
  have : NeZero q := ⟨by omega⟩
  let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
  let H := fun x y => movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y)
  have h := hL value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D
    hB hD hφ hlip hout diagonal V hV Q q hQ hq hqQ hlog u v r s J hJ huv hshort hvJ hr hrs hrshort hqlog c hbudget
  dsimp only at h ⊢
  have hmeas : Measurable (Function.uncurry H) := by
    have hh := measurable_exp_pair_mul
      (movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal)
      (measurable_movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout diagonal) (1 : ℂ)
    simpa only [one_mul] using hh
  have hnorm (x y : ℝ) : ‖H x y‖ ≤
      (((SchwartzMap.seminorm ℝ 0 0 ψ) ^ (2 ^ n) * B ^ (2 ^ n - 1)) ^ 2 *
        (giantOuterScalar diagonal * (2 * B + D * (Real.exp 2 - 1)) ^ 2 * (if diagonal then 1 + Real.exp 2 else 2))) := by
    dsimp only [H, movingOuterKernel]
    rw [norm_mul]
    exact mul_le_mul (movingRealKernelPair_norm value T nodes ψ X lo hi hlo hhi φ G B hB hφ _ _)
      (giantOuterWeight_norm φ Jleft Jright B D hB hD hφ hlip hout diagonal _ _) (norm_nonneg _) (by positivity)
  have hr1 : 1 ≤ r := (Real.one_le_exp (by positivity)).trans hr
  rw [mixedGiantMeasure_pair_haar_integral P Q q u v r s J hr1 H hmeas _ hnorm c] at h
  exact h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOuterCoprimeComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
universe u
open Filter MeasureTheory
open scoped BigOperators Classical SchwartzMap

theorem PublishedProgressionInput.moving_outer_coprime_prime_haar_rate (P : PublishedProgressionInput)
    (n : ℕ) (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (σ : Type u) (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
      (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
      (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright B D : ℝ) (_hB : 0 ≤ B) (_hD : 0 ≤ D)
      (_hφ : ∀ x, |φ x| ≤ B) (_hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
      (_hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool) (V : ℝ), (∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V)) →
      ∀ Q q : ℕ, 2 ≤ Q → ∀ hq : 1 ≤ q, q ≤ Q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ u v r s : ℝ,
      Real.exp ((49 / 1000 : ℝ) * L) ≤ u → u ≤ v → v ≤ u + 1 →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ r → r ≤ s → s ≤ r + 1 →
      Real.log (q : ℝ) ≤ Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ c : ℕ → ℕ → ℂ,
      ∀ A : ℝ, 0 ≤ A → (∀ a < q, ∀ b < q, ‖c a b‖ ≤ A) →
      2 * (A * giantOuterScalar diagonal) * movingOuterVariationBudget ψ V lo hi n B D diagonal ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      letI : NeZero q := ⟨by omega⟩
      let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
      ‖complexPrimeInterval 1 0 r s (fun y => complexPrimeInterval 1 0 u v (fun x =>
          if (⌊Real.exp x⌋₊).Coprime ⌊Real.exp y⌋₊ then
            c (⌊Real.exp x⌋₊ % q) (⌊Real.exp y⌋₊ % q) *
              movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊
          else 0)) -
        (∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
          movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y) *
            correctedPrimePairAverage P Q q c x y / ((x : ℂ) * (y : ℂ)))‖ ≤
        Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) + Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L)) := by
  filter_upwards [P.moving_outer_prime_haar_rate n C d,
    prime_pair_coprime_removal_rate C d, eventually_gt_atTop (0 : ℝ)] with L hL hR hL0
  intro σ value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout
    diagonal V hV Q q hQ hq hqQ hlog u v r s hu huv hshort hr hrs hrshort hqlog c A hA0 hA hbudget
  have hL := hL σ
  have : NeZero q := ⟨by omega⟩
  dsimp only
  let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
  let H := fun x y => movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y)
  let F0 := fun x y : ℕ => c (x % q) (y % q) *
    movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal x y
  let K := A * (giantOuterScalar diagonal * movingOuterVariationBudget ψ V lo hi n B D diagonal)
  have hs : 0 ≤ giantOuterScalar diagonal := by cases diagonal <;> simp [giantOuterScalar, (Real.exp_pos _).le]
  have hv : 0 ≤ movingOuterVariationBudget ψ V lo hi n B D diagonal := by
    cases diagonal <;> unfold movingOuterVariationBudget <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> positivity
  have hK0 : 0 ≤ K := mul_nonneg hA0 (mul_nonneg hs hv)
  have hK : K ≤ Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) := by
    calc
      K ≤ 2 * K := by linarith
      _ = 2 * (A * giantOuterScalar diagonal) * movingOuterVariationBudget ψ V lo hi n B D diagonal := by ring
      _ ≤ _ := hbudget
  have hnorm (x y : ℕ) : ‖F0 x y‖ ≤ K := by
    dsimp only [F0]
    rw [norm_mul]
    exact mul_le_mul (hA _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)))
      (movingOuterKernel_norm_variation value T nodes ψ X lo hi V hlo hhi hV φ G Jleft Jright B D
        hB hD hφ hlip hout diagonal x y) (norm_nonneg _) hA0
  have hremove := hR u v r s K hu hrshort hK0 hK F0 (fun x _ y _ => hnorm x y)
  have h := hL value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D
    hB hD hφ hlip hout diagonal V hV Q q hQ hq hqQ hlog u v r s hu huv hshort hr hrs hrshort hqlog c (by
      intro a ha b hb
      have ha0 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb0 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA a ha0 b hb0) hs) (by norm_num)) hv).trans hbudget)
  have hfactor := prime_pair_residue_factorization q (by omega) u v r s
    (fun z hz _ => giant_interval_gt_modulus L hL0 q (by omega) hqlog u v hu z hz)
    (fun z hz _ => giant_interval_gt_modulus L hL0 q (by omega) hqlog r s hr z hz)
    F0 c H (by
      intro x _ hx y _ hy a ha b hb hxa hyb
      have hx0 : (0 : ℝ) < x := by exact_mod_cast hx.pos
      have hy0 : (0 : ℝ) < y := by exact_mod_cast hy.pos
      have ha0 : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb0 : b < q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hxa' : x % q = a := by simpa only [Nat.ModEq, Nat.mod_eq_of_lt ha0] using hxa
      have hyb' : y % q = b := by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb0] using hyb
      dsimp only [F0, H]
      rw [hxa', hyb', Real.exp_log hx0, Real.exp_log hy0])
  dsimp only at h
  rw [← hfactor] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hremove h)

theorem PublishedProgressionInput.moving_outer_coprime_mixed_haar_rate (P : PublishedProgressionInput)
    (n : ℕ) (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (σ : Type u) (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
      (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
      (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright B D : ℝ) (_hB : 0 ≤ B) (_hD : 0 ≤ D)
      (_hφ : ∀ x, |φ x| ≤ B) (_hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
      (_hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool) (V : ℝ), (∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V)) →
      ∀ Q q : ℕ, 2 ≤ Q → ∀ hq : 1 ≤ q, q ≤ Q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ u v r s J : ℝ,
      Real.exp ((49 / 1000 : ℝ) * L) ≤ J → u ≤ v → v ≤ u + 1 → v ≤ J + 1 →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ r → r ≤ s → s ≤ r + 1 →
      Real.log (q : ℝ) ≤ Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ c : ℕ → ℕ → ℂ,
      ∀ A : ℝ, 0 ≤ A → (∀ a < q, ∀ b < q, ‖c a b‖ ≤ A) →
      2 * (A * giantOuterScalar diagonal) * movingOuterVariationBudget ψ V lo hi n B D diagonal ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      letI : NeZero q := ⟨by omega⟩
      let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
      ‖complexPrimeInterval 1 0 r s (fun y => complexIntegerInterval 1 0 u v J (fun x =>
          if (⌊Real.exp x⌋₊).Coprime ⌊Real.exp y⌋₊ then
            c (⌊Real.exp x⌋₊ % q) (⌊Real.exp y⌋₊ % q) *
              movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊
          else 0)) -
        (∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
          movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y) *
            (Real.exp (x - J) : ℂ) * correctedMixedPairAverage P Q q c y / (y : ℂ))‖ ≤
        Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) + Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L)) := by
  filter_upwards [P.moving_outer_mixed_haar_rate n C d,
    mixed_pair_coprime_removal_rate C d, eventually_gt_atTop (0 : ℝ)] with L hL hR hL0
  intro σ value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout
    diagonal V hV Q q hQ hq hqQ hlog u v r s J hJ huv hshort hvJ hr hrs hrshort hqlog c A hA0 hA hbudget
  have hL := hL σ
  have : NeZero q := ⟨by omega⟩
  dsimp only
  let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
  let H := fun x y => movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y)
  let F0 := fun x y : ℕ => c (x % q) (y % q) *
    movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal x y
  let K := A * (giantOuterScalar diagonal * movingOuterVariationBudget ψ V lo hi n B D diagonal)
  have hs : 0 ≤ giantOuterScalar diagonal := by cases diagonal <;> simp [giantOuterScalar, (Real.exp_pos _).le]
  have hv : 0 ≤ movingOuterVariationBudget ψ V lo hi n B D diagonal := by
    cases diagonal <;> unfold movingOuterVariationBudget <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> positivity
  have hK0 : 0 ≤ K := mul_nonneg hA0 (mul_nonneg hs hv)
  have hK : K ≤ Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) := by
    calc
      K ≤ 2 * K := by linarith
      _ = 2 * (A * giantOuterScalar diagonal) * movingOuterVariationBudget ψ V lo hi n B D diagonal := by ring
      _ ≤ _ := hbudget
  have hnorm (x y : ℕ) : ‖F0 x y‖ ≤ K := by
    dsimp only [F0]
    rw [norm_mul]
    exact mul_le_mul (hA _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)))
      (movingOuterKernel_norm_variation value T nodes ψ X lo hi V hlo hhi hV φ G Jleft Jright B D
        hB hD hφ hlip hout diagonal x y) (norm_nonneg _) hA0
  have hremove := hR u v r s J K hr hvJ hrshort hK0 hK F0 (fun x _ y _ => hnorm x y)
  have h := hL value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D
    hB hD hφ hlip hout diagonal V hV Q q hQ hq hqQ hlog u v r s J hJ huv hshort hvJ hr hrs hrshort hqlog c (by
      intro a ha b hb
      have ha0 := Finset.mem_range.mp ha
      have hb0 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA a ha0 b hb0) hs) (by norm_num)) hv).trans hbudget)
  have hfactor := mixed_pair_residue_factorization q (by omega) u v r s J
    (fun z hz _ => giant_interval_gt_modulus L hL0 q (by omega) hqlog r s hr z hz)
    F0 c H (by
      intro x hx y _ hy a ha b hb hxa hyb
      have hx0 : (0 : ℝ) < x := (Real.exp_pos u).trans (Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hx).1)
      have hy0 : (0 : ℝ) < y := by exact_mod_cast hy.pos
      have ha0 : a < q := Finset.mem_range.mp ha
      have hb0 : b < q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hxa' : x % q = a := by simpa only [Nat.ModEq, Nat.mod_eq_of_lt ha0] using hxa
      have hyb' : y % q = b := by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb0] using hyb
      dsimp only [F0, H]
      rw [hxa', hyb', Real.exp_log hx0, Real.exp_log hy0])
  dsimp only at h
  rw [← hfactor] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hremove h)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternBadEventRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap

theorem movingPattern_bad_event_rate (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A lo hi B D F Cnorm : ℝ) (hA : 0 ≤ A) (hhi : lo ≤ hi) (hF : 0 ≤ F) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (p : Fin m → ℕ) (S deleted : (TreeLeafIndex n × Fin m) → Finset ℕ)
        (Z : (TreeLeafIndex n × Fin m) → ℝ) (amp H T : ℝ),
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      (∀ j, 0 ≤ Z j) → (∀ j, Z j ≤ Real.exp H) →
      (∀ j, ((deleted j).card : ℝ) ≤ Real.exp (Cnorm * L)) → H ≤ Cnorm * L →
      0 ≤ amp → amp ≤ Real.exp (F * m) →
      Real.exp ((39 / 10000 : ℝ) * L) ≤ T →
      (∀ j q, q ∈ S j → Real.exp T ≤ (q : ℝ)) →
      let W := (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
        (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
      let cost := amp * (∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) * W
      cost * (Fintype.card (TreeLeafIndex n × Fin m) : ℝ) ^ 2 * Real.exp (H - T) +
        cost * ((∏ j, (1 + Z j * ∑ q ∈ S j ∩ deleted j, (q : ℝ)⁻¹)) - 1) ≤
          Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)) := by
  obtain ⟨Cw, hCw, hkernel⟩ := movingPatternKernelBudget_spectatorScale ψ n r₀ k
    A lo hi B D hA hhi
  let K := (F + 1) * ((k : ℝ) ^ 4 + 1)
  let C := max (max Cnorm Cw)
    (max ((((2 ^ (n + 1) : ℕ) : ℝ) + 1) * K) (((2 ^ n : ℕ) : ℝ) * (k : ℝ) ^ 4))
  have hCwC : Cw ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC : 1 ≤ C := hCw.trans hCwC
  have hCn : Cnorm ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCs : (((2 ^ (n + 1) : ℕ) : ℝ) + 1) * K ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hCd : ((2 ^ n : ℕ) : ℝ) * (k : ℝ) ^ 4 ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  filter_upwards [bulk_collision_deletion_rate C hC, eventually_ge_atTop (1 : ℝ)] with L hrate hL
  dsimp only
  intro p S deleted Z amp H T hp hZ0 hZ hdel hH hamp0 hamp hT hlow
  let m := spectatorBulkCount k L
  let W := (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
    (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
  let cost := amp * (∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) * W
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
  have hcost0 : 0 ≤ cost := by dsimp only [cost, W]; positivity
  have hcost : cost ≤ Real.exp (C * L ^ 2 + C * L * Real.exp ((1 / 1000 : ℝ) * L)) := by
    apply (mul_le_mul hspec' hW (sq_nonneg _) (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add, add_comm]
  have hdim : (Fintype.card (TreeLeafIndex n × Fin m) : ℝ) ≤ C * L := by
    simp only [Fintype.card_prod, card_treeLeafIndex, Fintype.card_fin, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCd hL0)
  have hCnL := mul_le_mul_of_nonneg_right hCn hL0
  exact hrate (TreeLeafIndex n × Fin m) S deleted Z H T (Real.exp (Cnorm * L)) cost
    hZ0 hZ hdel (Real.exp_nonneg _) hcost0 hdim
    (Real.exp_le_exp.mpr hCnL) (hH.trans hCnL) hcost hT hlow

theorem movingPattern_bad_event_rate_window (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A H B D F Cnorm : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H) (hF : 0 ≤ F) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ lo hi : ℝ, lo ≤ hi → hi - lo ≤ Real.exp (H * m) →
      ∀ (p : Fin m → ℕ) (S deleted : (TreeLeafIndex n × Fin m) → Finset ℕ)
        (Z : (TreeLeafIndex n × Fin m) → ℝ) (amp H T : ℝ),
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      (∀ j, 0 ≤ Z j) → (∀ j, Z j ≤ Real.exp H) →
      (∀ j, ((deleted j).card : ℝ) ≤ Real.exp (Cnorm * L)) → H ≤ Cnorm * L →
      0 ≤ amp → amp ≤ Real.exp (F * m) →
      Real.exp ((39 / 10000 : ℝ) * L) ≤ T →
      (∀ j q, q ∈ S j → Real.exp T ≤ (q : ℝ)) →
      let W := (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
        (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
      let cost := amp * (∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) * W
      cost * (Fintype.card (TreeLeafIndex n × Fin m) : ℝ) ^ 2 * Real.exp (H - T) +
        cost * ((∏ j, (1 + Z j * ∑ q ∈ S j ∩ deleted j, (q : ℝ)⁻¹)) - 1) ≤
          Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)) := by
  obtain ⟨Cw, hCw, hkernel⟩ := movingPatternKernelBudget_spectatorScale_window ψ n r₀ k
    A H B D hA hH
  let K := (F + 1) * ((k : ℝ) ^ 4 + 1)
  let C := max (max Cnorm Cw)
    (max ((((2 ^ (n + 1) : ℕ) : ℝ) + 1) * K) (((2 ^ n : ℕ) : ℝ) * (k : ℝ) ^ 4))
  have hCwC : Cw ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC : 1 ≤ C := hCw.trans hCwC
  have hCn : Cnorm ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCs : (((2 ^ (n + 1) : ℕ) : ℝ) + 1) * K ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hCd : ((2 ^ n : ℕ) : ℝ) * (k : ℝ) ^ 4 ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  filter_upwards [bulk_collision_deletion_rate C hC, eventually_ge_atTop (1 : ℝ)] with L hrate hL
  dsimp only
  intro lo hi hhi hwidth p S deleted Z amp H T hp hZ0 hZ hdel hH hamp0 hamp hT hlow
  let m := spectatorBulkCount k L
  let W := (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
    (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
  let cost := amp * (∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) * W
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
    exact (hkernel L hL lo hi hhi hwidth).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hCwC (sq_nonneg L)))
  have hcost0 : 0 ≤ cost := by dsimp only [cost, W]; positivity
  have hcost : cost ≤ Real.exp (C * L ^ 2 + C * L * Real.exp ((1 / 1000 : ℝ) * L)) := by
    apply (mul_le_mul hspec' hW (sq_nonneg _) (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add, add_comm]
  have hdim : (Fintype.card (TreeLeafIndex n × Fin m) : ℝ) ≤ C * L := by
    simp only [Fintype.card_prod, card_treeLeafIndex, Fintype.card_fin, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCd hL0)
  have hCnL := mul_le_mul_of_nonneg_right hCn hL0
  exact hrate (TreeLeafIndex n × Fin m) S deleted Z H T (Real.exp (Cnorm * L)) cost
    hZ0 hZ hdel (Real.exp_nonneg _) hcost0 hdim
    (Real.exp_le_exp.mpr hCnL) (hH.trans hCnL) hcost hT hlow

end Ostmann

end OAI

end
