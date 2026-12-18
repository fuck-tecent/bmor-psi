import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquarefreeFrequencyRectangle
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SignedQuadraticSieve
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopConditions
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedPageDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkLogContinuity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentInvariantCharacter
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOccurrenceRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkBoxReassembly
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholeShellGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityKernelPacking
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticQuadraticCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

noncomputable def quadraticInverseResidue (M : ℕ) (U : Finset ℕ) : ZMod U.toList.prod :=
  -(M : ZMod U.toList.prod)⁻¹

noncomputable def quadraticSymbolCoefficient (M : ℕ) (U : Finset ℕ) : ℂ :=
  ((1 / 16 : ℝ) ^ U.card : ℂ) * (realJacobi U.toList.prod M : ℂ)

noncomputable def quadraticDivisorSymbol (M : ℕ) (V : Finset ℕ) : ℂ :=
  (realJacobi V.toList.prod M : ℂ)

noncomputable def arithmeticQuadraticCoefficient (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (D : ∀ p : ℕ, Finset (ZMod p))
    (Φ : 𝓢(ℝ, ℂ)) (R : ℝ) (P M h₀ : ℕ) (θ : ℝ) (s : ℕ) : ℂ :=
  fullQuadraticCoefficient Q hQ D (quadraticInverseResidue M)
    (fun _ => (h₀ : ℝ) + θ) Φ R P (quadraticSymbolCoefficient M) (quadraticDivisorSymbol M) s

theorem quadraticSymbolCoefficient_norm_le (M : ℕ) (U : Finset ℕ) :
    ‖quadraticSymbolCoefficient M U‖ ≤ (1 / 16 : ℝ) ^ U.card := by
  have hn : ‖((1 / 16 : ℝ) : ℂ)‖ = (1 / 16 : ℝ) := by norm_num
  rw [quadraticSymbolCoefficient, norm_mul, norm_pow, hn,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (realJacobi_abs_le _ _)

theorem quadraticDivisorSymbol_norm_le (M : ℕ) (V : Finset ℕ) :
    ‖quadraticDivisorSymbol M V‖ ≤ 1 := by
  simpa only [quadraticDivisorSymbol, Complex.norm_real, Real.norm_eq_abs] using
    realJacobi_abs_le V.toList.prod M

theorem realJacobi_mod_multiple (L d M : ℕ) (hd : d ∣ L) (hM : Odd M) :
    realJacobi d M = realJacobi d (M % (4 * L)) := by
  have hr : Odd (M % (4 * L)) := hM.mod_even (Even.mul_right (by decide) L)
  unfold realJacobi
  rw [jacobiSym.mod_right' d hM, jacobiSym.mod_right' d hr,
    Nat.mod_mod_of_dvd M (Nat.mul_dvd_mul_left 4 hd)]

theorem quadraticInverseResidue_mod_multiple (L M : ℕ) (U : Finset ℕ)
    (hU : U.toList.prod ∣ L) :
    quadraticInverseResidue M U = quadraticInverseResidue (M % (4 * L)) U := by
  have hd : U.toList.prod ∣ 4 * L := dvd_mul_of_dvd_right hU 4
  have he : ((M % (4 * L) : ℕ) : ZMod U.toList.prod) = (M : ZMod U.toList.prod) := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact Nat.mod_mod_of_dvd M hd
  simp only [quadraticInverseResidue, he]

theorem primeDivisorPositive_congr_point (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (D : ∀ p : ℕ, Finset (ZMod p))
    (a b : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
    (Φ : 𝓢(ℝ, ℂ)) (R v : ℝ) (U : Finset ℕ) (s : ℕ)
    (ha : a U = b U) :
    primeDivisorPositive Q hQ D a θ Φ R v U s =
      primeDivisorPositive Q hQ D b θ Φ R v U s := by
  unfold primeDivisorPositive
  split_ifs
  · rw [ha]
  · rfl

theorem fullQuadraticCoefficient_congr_on (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (D : ∀ p : ℕ, Finset (ZMod p))
    (a b : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
    (Φ : 𝓢(ℝ, ℂ)) (R : ℝ) (P : ℕ) (c c' ξ ξ' : Finset ℕ → ℂ) (s : ℕ)
    (ha : ∀ U ∈ Q.powerset, a U = b U)
    (hc : ∀ U ∈ Q.powerset, c U = c' U)
    (hξ : ∀ V ∈ Q.powerset, ξ V = ξ' V) :
    fullQuadraticCoefficient Q hQ D a θ Φ R P c ξ s =
      fullQuadraticCoefficient Q hQ D b θ Φ R P c' ξ' s := by
  unfold fullQuadraticCoefficient divisorWeightedCoefficient
  apply Finset.sum_congr rfl
  intro V hV
  rw [hξ V hV]
  apply congrArg (fun z : ℂ => (ξ' V * (Real.sqrt (V.toList.prod : ℝ) : ℂ)⁻¹) * z)
  apply Finset.sum_congr rfl
  intro U hU
  rw [hc U hU]
  apply congrArg (fun z : ℂ => c' U * z)
  unfold primeDivisorMultiples
  rw [primeDivisorPositive_congr_point Q hQ D (divisorQuadraticScalar a V)
    (divisorQuadraticScalar b V) θ Φ R V.toList.prod U
    (s * P ^ 2) (divisorQuadraticScalar_congr_point a b V U (ha U hU))]

theorem arithmeticQuadraticCoefficient_mod (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (D : ∀ p : ℕ, Finset (ZMod p))
    (Φ : 𝓢(ℝ, ℂ)) (R : ℝ) (P M h₀ : ℕ) (θ : ℝ) (s : ℕ) (hM : Odd M) :
    arithmeticQuadraticCoefficient Q hQ D Φ R P M h₀ θ s =
      arithmeticQuadraticCoefficient Q hQ D Φ R P (M % (4 * Q.toList.prod)) h₀ θ s := by
  apply fullQuadraticCoefficient_congr_on
  · intro U hU
    exact quadraticInverseResidue_mod_multiple Q.toList.prod M U
      (primeSet_prod_dvd_of_subset Q U (Finset.mem_powerset.mp hU))
  · intro U hU
    unfold quadraticSymbolCoefficient
    rw [realJacobi_mod_multiple Q.toList.prod U.toList.prod M
      (primeSet_prod_dvd_of_subset Q U (Finset.mem_powerset.mp hU)) hM]
  · intro V hV
    unfold quadraticDivisorSymbol
    rw [realJacobi_mod_multiple Q.toList.prod V.toList.prod M
      (primeSet_prod_dvd_of_subset Q V (Finset.mem_powerset.mp hV)) hM]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternPrimeBulk.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

section
variable {B C Cell I : Type*} [Fintype Cell] [Fintype I] {N n m : ℕ}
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
  (p : I → ℕ) [∀ i, Fact (p i).Prime]
  (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
  (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
  (twist : ∀ i, Bool → (ZMod (p i))ˣ)
  (P : PublishedProgressionInput) (Q : ℕ) (y : ℝ)
  (j₀ : TreeLeafIndex n × Fin m) (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ)
  (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
  (hV : ∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ V)
  (φ : ℝ → ℝ) (G : ℕ → ℝ) (Bφ Dφ : ℝ) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
  (hφ : ∀ x, |φ x| ≤ Bφ) (hlip : ∀ x y, |φ x - φ y| ≤ Dφ * |x - y|)
  (hφout : ∀ x, 1 ≤ |x| → φ x = 0) (L U : ℝ)


noncomputable def movingPatternPrimeBulkHaar (x : (TreeLeafIndex n × Fin m) → primes) : ℂ :=
  let value := primeBulkValues base (movingPatternBulkEmbedding e slot) x
  let hp := primeBulkValues_prime base (movingPatternBulkEmbedding e slot) x hprimes hbase
  let data := movingPatternFinBulkData e n m t small slot perm pattern
  let nodes := fun b => (data b).formulaNodes value (fun i => (hp i).ne_zero)
    childBound pivotBound
    (movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hfreq b)
    (.prime false) (.prime true)
  movingRealKernelPair value data nodes ψ X lo hi hlo hhi φ G L U *
    (movingFrequencyPageAverage value outside F E data nodes R r P Q y *
      ∏ i, movingSpectatorHaarAverage value (p i) (g i) (twist i) data)

include hsmall hR hr hg in

theorem movingPatternPrimeBulkHaar_mean
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (u v : (TreeLeafIndex n × Fin m) → Cell → ℝ)
    (c₀ : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ)
    (S deleted : (TreeLeafIndex n × Fin m) → Finset ℕ)
    (hS : ∀ j, S j ⊆ primeCellSupport (∏ i, bulkResidueModuli r p i)
      (fun c : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1))
    (hdeleted : ∀ j i, i ∉ Set.range (movingPatternBulkEmbedding e slot) → base i ∈ deleted j)
    (hout : ∀ q ∈ outside, q.Prime)
    (hdeletedOut : ∀ j q, q ∈ outside → q ∈ deleted j) :
    let M := ∏ i, bulkResidueModuli r p i
    let label := fun (x : (TreeLeafIndex n × Fin m) → primes) j => primeCellLabel M
      (fun c : Cell × (ZMod M)ˣ => c.2.val.val) (fun c => u j c.1) (fun c => v j c.1) c₀ (x j)
    let K := movingPatternBulkIntegrand e tierB tierC t small slot perm pattern hB htier
      (fun i => (base i : ℝ)) childBound pivotBound j₀ ψ X lo hi V hlo hhi hV
      φ G Bφ Dφ hBφ hDφ hφ hlip hφout L U
    let a := fun z => frozenBulkFrequencyFactor base (movingPatternBulkEmbedding e slot) outside
      F E (movingPatternFinBulkData e n m t small slot perm pattern) childBound R r P Q y
        (bulkResidueEquiv r p hc z).1 *
      ∏ i, frozenBulkSpectatorHaar base n m t (fun b => movingPatternFiniteSmall e n (small b))
        (movingPatternFiniteSamples e n pattern) (twist i) perm (g i) ((bulkResidueEquiv r p hc z).2 i)
    (∑ x : (TreeLeafIndex n × Fin m) → primes,
      ((∏ j, primeSubsetPrior primes (S j \ deleted j) (x j) : ℝ) : ℂ) *
        movingPatternPrimeBulkHaar e t small slot perm pattern base primes hprimes hbase
          childBound pivotBound hfreq F E outside R r p g twist P Q y ψ X lo hi hlo hhi φ G L U x) =
    ∑ x : (TreeLeafIndex n × Fin m) → primes,
      ((∏ j, primeSubsetPrior primes (S j \ deleted j) (x j) : ℝ) : ℂ) *
        (if Function.Injective x then a (fun j => (label x j).2) *
          K (fun j => Real.log (x j : ℕ)) else 0) := by
  intro M label K a
  apply Finset.sum_congr rfl
  intro x _
  by_cases hw : (∏ j, primeSubsetPrior primes (S j \ deleted j) (x j)) = 0
  · simp only [hw, Complex.ofReal_zero, zero_mul]
  · have hx (j) : (x j : ℕ) ∈ S j \ deleted j :=
      primeSubsetPrior_support primes _ _ (Finset.prod_ne_zero_iff.mp hw j (Finset.mem_univ j))
    have hxcell (j) : (x j : ℕ) ∈ primeCellSupport M
        (fun c : Cell × (ZMod M)ˣ => c.2.val.val) (fun c => u j c.1) (fun c => v j c.1) \ deleted j :=
      Finset.mem_sdiff.mpr ⟨hS j (Finset.mem_sdiff.mp (hx j)).1, (Finset.mem_sdiff.mp (hx j)).2⟩
    let value := primeBulkValues base (movingPatternBulkEmbedding e slot) x
    have hp := primeBulkValues_prime base (movingPatternBulkEmbedding e slot) x hprimes hbase
    have hv (i) (hi : i ∉ Set.range (movingPatternBulkEmbedding e slot)) : value i = base i :=
      primeBulkValues_off base (movingPatternBulkEmbedding e slot) x i hi
    have hz (j) : (value (movingPatternBulkEmbedding e slot j) : ZMod M) =
        ((label x j).2 : ZMod M) :=
      primeBulkValues_cell_label base (movingPatternBulkEmbedding e slot) x M u v c₀ deleted hxcell j
    have hid := movingPattern_bulk_supported_identity e tierB tierC t small slot perm pattern
      hsmall hB htier base value hv hp childBound pivotBound hfreq F E outside
      (primeBulkValues_cross_of_deleted base (movingPatternBulkEmbedding e slot) x S deleted hx hdeleted)
      (primeBulkValues_outside_coprime base (movingPatternBulkEmbedding e slot) x S deleted
        hprimes hx outside hout hdeletedOut)
      R r hR hr p hc g hg twist (fun j => (label x j).2) hz P Q y
      j₀ ψ X lo hi V hlo hhi hV φ G Bφ Dφ hBφ hDφ hφ hlip hφout L U
    dsimp only at hid
    have hinj : Function.Injective (value ∘ movingPatternBulkEmbedding e slot) ↔
        Function.Injective x := primeBulkValues_injective_iff base (movingPatternBulkEmbedding e slot) x
    simp only [hinj] at hid
    apply congrArg (fun z : ℂ => ((∏ j, primeSubsetPrior primes (S j \ deleted j) (x j) : ℝ) : ℂ) * z)
    unfold movingPatternPrimeBulkHaar
    rw [hid]
    split_ifs <;> simp only [primeBulkValues_at, K, a, value, mul_comm]

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternRegularSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingPatternRegularSlots {B C : Type*} {N : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (n m : ℕ) (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B) :
    List (Fin (N + 1)) :=
  flattenMovingSlots n (movingPatternFiniteSmall e n small) ++
    flattenMovingSlots n (bulkSlotLeaves n m (movingPatternBulkEmbedding e slot))

theorem movingPatternRegularSlots_external {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (small : TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (i : Fin (N + 1))
    (hi : i ∈ movingPatternRegularSlots e n m small slot) :
    ∃ b, e.symm (.inl b) = i := by
  rcases List.mem_append.mp hi with hi | hi
  · rw [movingPatternFiniteSmall, flattenMovingSlots_map] at hi
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hi
    exact ⟨b, hb⟩
  · obtain ⟨j, hj⟩ := (mem_flatten_bulkSlotLeaves n m (movingPatternBulkEmbedding e slot) i).mp hi
    exact ⟨slot j, hj⟩

theorem naturalProduct_eq_finprod {σ : Type*} (value : σ → ℕ) (slots : List σ) :
    MovingSlotReversal.naturalProduct value slots = ∏ i : Fin slots.length, value (slots.get i) := by
  have h : List.ofFn (value ∘ slots.get) = slots.map value := by
    rw [← List.map_ofFn, List.ofFn_get]
  rw [MovingSlotReversal.naturalProduct, ← h, List.prod_ofFn]
  rfl

theorem movingPatternFinBulkData_regular_perm {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (pattern : Bool × MovingSampleIndex n → C) (b : Bool) :
    (movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern b).regularSlots.Perm
      (movingPatternRegularSlots e n m small slot) := by
  rw [movingPatternFinBulkData_build]
  have h := buildMovingSlotData_regular_perm n (t b)
    (movingPatternFiniteSmall e n small)
    (bulkSlotLeaves n m (movingPatternBulkEmbedding e slot))
    (movingPatternFiniteSamples e n pattern b)
  cases b <;> exact h


theorem movingPattern_regular_pairwise {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (pattern : Bool × MovingSampleIndex n → C) (value : Fin (N + 1) → ℕ)
    (outside : List ℕ) (b : Bool)
    (h : movingRegularOutsidePairwise value outside
      (movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern b)) :
    Pairwise (fun i j : Fin (movingPatternRegularSlots e n m small slot).length =>
      (value ((movingPatternRegularSlots e n m small slot).get i)).Coprime
        (value ((movingPatternRegularSlots e n m small slot).get j))) := by
  let slots := movingPatternRegularSlots e n m small slot
  have hp := movingRegularOutsidePairwise_root value outside _ h
  have hperm := (movingPatternFinBulkData_regular_perm e t small slot pattern b).map value
  have hs : (slots.map value).Pairwise Nat.Coprime :=
    (hperm.pairwise_iff (R := Nat.Coprime) (fun h => h.symm)).mp hp
  have hlist : List.ofFn (value ∘ slots.get) = slots.map value := by
    rw [← List.map_ofFn, List.ofFn_get]
  rw [← hlist, List.pairwise_ofFn] at hs
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hs hlt
  · exact (hs hgt).symm


theorem movingPattern_regular_arithmetic_coprime {A B C I : Type*}
    [Fintype C] [Fintype I] {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (x : Fin (N + 1) → A) (r : ℕ) (p : I → ℕ) (hp : ∀ i, (p i).Prime)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (hr : ∀ i, r.Coprime (prime (x i)))
    (hcross : ∀ b c, prime (x (e.symm (.inl b))) ≠ prime (x (e.symm (.inr c))))
    (hspect : ∀ i j, prime (x j) ≠ p i) :
    (MovingSlotReversal.naturalProduct (fun i => prime (x i))
      (movingPatternRegularSlots e n m small slot)).Coprime
      (∏ b, movingArithmeticModuli r p (movingPatternInternalPrimes e prime x) Finset.univ b) := by
  let slots := movingPatternRegularSlots e n m small slot
  rw [naturalProduct_eq_finprod]
  apply movingArithmeticModuli_coprime_product r p (movingPatternInternalPrimes e prime x)
    (fun j : Fin slots.length => prime (x (slots.get j))) hp
    (movingPatternInternalPrimes_prime e prime hprime x) (fun _ => hprime _)
    (fun j => (hr _).symm)
  · intro j q hq
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨b, hb⟩ := movingPatternRegularSlots_external e small slot _ (List.get_mem slots j)
    exact hb ▸ hcross b c
  · exact fun j i => hspect i _


theorem movingPattern_regular_page_projection {A B C I : Type*}
    [Fintype C] [Fintype I] {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (x : Fin (N + 1) → A) (p : I → ℕ) (hp : ∀ i, (p i).Prime)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (S : Finset ℤ) (V cutoff : ℕ) (t : FrequencyTree (S × S) n)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ V) (hcut : V < cutoff)
    (hlarge : ∀ i, cutoff ≤ prime (x i)) (z : Option PrimitiveRealZero)
    (hdelete : ∀ a, z = some a → ∀ q,
      deletedConductorPrime a.modulus cutoff = some q → ∀ i, prime (x i) ≠ q)
    (hdeletep : ∀ a, z = some a → ∀ q,
      deletedConductorPrime a.modulus cutoff = some q → ∀ i, p i ≠ q) :
    let M := ∏ b, movingArithmeticModuli (frequencyModelBase S n t ^ (n - 1 + 2))
      p (movingPatternInternalPrimes e prime x) Finset.univ b
    pageAtModulus (MovingSlotReversal.naturalProduct (fun i => prime (x i))
      (movingPatternRegularSlots e n m small slot) * M) z = pageAtModulus M z := by
  dsimp only
  let slots := movingPatternRegularSlots e n m small slot
  rw [naturalProduct_eq_finprod]
  apply frequencyModel_regular_page_projection S n V cutoff t hS hcut
    (movingPatternInternalPrimes e prime x) p (fun j : Fin slots.length => prime (x (slots.get j))) z
    (movingPatternInternalPrimes_prime e prime hprime x) hp (fun j => ⟨hprime _, hlarge _⟩)
  · intro a ha q hq hmem
    obtain ⟨c, _, heq⟩ := Finset.mem_image.mp hmem
    exact hdelete a ha q hq _ heq
  · exact fun a ha q hq i => (hdeletep a ha q hq i).symm
  · exact fun a ha q hq j => (hdelete a ha q hq _).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternRegularUnits.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingRegularOther {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) (slots : List σ) (j : Fin slots.length) : ℤ :=
  (outside.prod * ∏ i ∈ Finset.univ.erase j, value (slots.get i) : ℕ)

theorem movingPattern_regular_other_unit {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (pattern : Bool × MovingSampleIndex n → C) (value : Fin (N + 1) → ℕ)
    (hprime : ∀ i, (value i).Prime) (outside : List ℕ) (b : Bool)
    (h : movingRegularOutsidePairwise value outside
      (movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern b))
    (j : Fin (movingPatternRegularSlots e n m small slot).length) :
    (movingRegularOther value outside (movingPatternRegularSlots e n m small slot) j :
      ZMod (value ((movingPatternRegularSlots e n m small slot).get j))) ≠ 0 := by
  let slots := movingPatternRegularSlots e n m small slot
  let : Fact (value (slots.get j)).Prime := ⟨hprime _⟩
  have hp : (((movingPatternFinBulkData e n m t (fun _ => small) slot
      (Equiv.refl _) pattern b).regularSlots.map value) ++ outside).Pairwise Nat.Coprime := by
    cases ht : movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern b with
    | leaf => exact ht ▸ h
    | node => exact (ht ▸ h).1
  have hperm := ((movingPatternFinBulkData_regular_perm e t small slot pattern b).map value).append_right outside
  have hc : (slots.map value ++ outside).Pairwise Nat.Coprime :=
    (hperm.pairwise_iff (R := Nat.Coprime) (fun h => h.symm)).mp hp
  have ho : (value (slots.get j)).Coprime outside.prod := by
    apply Nat.coprime_list_prod_right_iff.mpr
    intro q hq
    exact (List.pairwise_append.mp hc).2.2 _
      (List.mem_map.mpr ⟨slots.get j, List.get_mem slots j, rfl⟩) q hq
  have hr := movingPattern_regular_pairwise e t small slot pattern value outside b h
  have hrest : (value (slots.get j)).Coprime
      (∏ i ∈ Finset.univ.erase j, value (slots.get i)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    exact hr (Finset.ne_of_mem_erase hi).symm
  have hu := (ZMod.isUnit_iff_coprime _ (value (slots.get j))).mpr (ho.mul_right hrest).symm
  simpa only [movingRegularOther, Int.cast_natCast] using hu.ne_zero

theorem movingPattern_regular_frequency_unit {σ : Type*}
    (value : σ → ℕ) (hprime : ∀ i, (value i).Prime) (slots : List σ)
    (V : ℕ) (hlarge : ∀ i, V < value i) (s : ℤ) (hs : s ≠ 0) (hV : s.natAbs ≤ V)
    (j : Fin slots.length) : (s : ZMod (value (slots.get j))) ≠ 0 := by
  let : Fact (value (slots.get j)).Prime := ⟨hprime _⟩
  have hc := small_prime_frequency_unit (value (slots.get j)) (hprime (slots.get j)) s hs
    (hV.trans_lt (hlarge (slots.get j)))
  have hu : IsUnit (s : ZMod (value (slots.get j))) := by
    apply isCoprime_zero_right.mp
    simpa only [Int.cast_natCast, ZMod.natCast_self] using
      hc.intCast (R := ZMod (value (slots.get j)))
  exact hu.ne_zero

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/PairedScheduledSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem paired_scheduled_history_sum_le (V : ℕ → ℕ) (hV : Monotone V) (n : ℕ)
    (F : FrequencyTree ℤ n → FrequencyTree ℤ n → ℝ)
    (hF : ∀ a b, 0 ≤ F a b)
    (hzeroL : ∀ a : ScheduledFrequencyIndex V n, ∀ t,
      ¬(∀ s ∈ allFrequencyList n (scheduledFrequencyHistory V n a), s ≠ 0) →
        F (scheduledFrequencyHistory V n a) t = 0)
    (hzeroR : ∀ t, ∀ a : ScheduledFrequencyIndex V n,
      ¬(∀ s ∈ allFrequencyList n (scheduledFrequencyHistory V n a), s ≠ 0) →
        F t (scheduledFrequencyHistory V n a) = 0) :
    (∑ a : ScheduledFrequencyIndex V n, ∑ b : ScheduledFrequencyIndex V n,
      F (scheduledFrequencyHistory V n a) (scheduledFrequencyHistory V n b)) ≤
    ∑ t : FrequencyTree (((transferFrequencyRange (V n)).erase 0) ×
      ((transferFrequencyRange (V n)).erase 0)) n,
      if frequencyLeafWeight (pairedFrequencyLeaf ((transferFrequencyRange (V n)).erase 0)
        (V 0)) n t = 1 then
        F (frequencyTreeMap Subtype.val n
            (frequencyPairProjection ((transferFrequencyRange (V n)).erase 0) n false t))
          (frequencyTreeMap Subtype.val n
            (frequencyPairProjection ((transferFrequencyRange (V n)).erase 0) n true t))
      else 0 := by
  let p := fun a : ScheduledFrequencyIndex V n =>
    ∀ s ∈ allFrequencyList n (scheduledFrequencyHistory V n a), s ≠ 0
  have hr (t : FrequencyTree ℤ n) :
      (∑ b : ScheduledFrequencyIndex V n, F t (scheduledFrequencyHistory V n b)) =
        ∑ b : NonzeroScheduledHistory V n, F t (scheduledFrequencyHistory V n b.val) := by
    have h := Fintype.sum_subtype_add_sum_subtype p (fun b => F t (scheduledFrequencyHistory V n b))
    have hz : (∑ b : {b // ¬p b}, F t (scheduledFrequencyHistory V n b.val)) = 0 :=
      Finset.sum_eq_zero (fun b _ => hzeroR t b.val b.property)
    rw [hz, add_zero] at h
    exact h.symm
  have hl :
      (∑ a : ScheduledFrequencyIndex V n, ∑ b : NonzeroScheduledHistory V n,
        F (scheduledFrequencyHistory V n a) (scheduledFrequencyHistory V n b.val)) =
      ∑ a : NonzeroScheduledHistory V n, ∑ b : NonzeroScheduledHistory V n,
        F (scheduledFrequencyHistory V n a.val) (scheduledFrequencyHistory V n b.val) := by
    have h := Fintype.sum_subtype_add_sum_subtype p (fun a =>
      ∑ b : NonzeroScheduledHistory V n,
        F (scheduledFrequencyHistory V n a) (scheduledFrequencyHistory V n b.val))
    have hz : (∑ a : {a // ¬p a}, ∑ b : NonzeroScheduledHistory V n,
        F (scheduledFrequencyHistory V n a.val) (scheduledFrequencyHistory V n b.val)) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact Finset.sum_eq_zero (fun b _ => hzeroL a.val _ a.property)
    rw [hz, add_zero] at h
    exact h.symm
  let e := pairedScheduledHistoryEmbedding V hV n
  let G := fun t : FrequencyTree (((transferFrequencyRange (V n)).erase 0) ×
      ((transferFrequencyRange (V n)).erase 0)) n =>
    if frequencyLeafWeight (pairedFrequencyLeaf ((transferFrequencyRange (V n)).erase 0)
      (V 0)) n t = 1 then
      F (frequencyTreeMap Subtype.val n
          (frequencyPairProjection ((transferFrequencyRange (V n)).erase 0) n false t))
        (frequencyTreeMap Subtype.val n
          (frequencyPairProjection ((transferFrequencyRange (V n)).erase 0) n true t))
    else 0
  have he (a : NonzeroScheduledHistory V n × NonzeroScheduledHistory V n) :
      G (e a) = F (scheduledFrequencyHistory V n a.1.val) (scheduledFrequencyHistory V n a.2.val) := by
    dsimp only [G, e]
    rw [pairedScheduledHistoryEmbedding_leaf, ite_eq_left rfl,
      pairedScheduledHistoryEmbedding_projection, pairedScheduledHistoryEmbedding_projection]
    rfl
  calc
    _ = ∑ a : NonzeroScheduledHistory V n × NonzeroScheduledHistory V n,
        F (scheduledFrequencyHistory V n a.1.val) (scheduledFrequencyHistory V n a.2.val) := by
      simp_rw [hr]
      rw [hl, Fintype.sum_prod_type]
    _ = ∑ a : NonzeroScheduledHistory V n × NonzeroScheduledHistory V n, G (e a) := by
      exact Finset.sum_congr rfl (fun a _ => (he a).symm)
    _ ≤ ∑ t, G t := by
      rw [← Finset.sum_map]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
        intro t _ _
        dsimp only [G]
        split_ifs
        · exact hF _ _
        · exact le_rfl)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/PatternFrequencyNormSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem paired_frequency_norm_sum_le (S : Finset ℤ) (n N V : ℕ)
    (D K err : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D)
    (R : FrequencyTree (S × S) n → ℂ)
    (hR : ∀ t, ‖R t‖ ≤ err + K *
      (frequencyLeafWeight (pairedFrequencyLeaf S V) n t *
        ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod)) :
    ‖∑ t, R t‖ ≤ (Fintype.card (FrequencyTree (S × S) n) : ℝ) * err +
      K * ((8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (2 ^ n - 1) *
        (2 * (V : ℝ)) ^ (2 * 2 ^ n)) := by
  have hsum := arithmetic_frequency_tree_sum_le S N V D hD hS
    (gcd_frequency_divisor_bound S N D hS hdiv) n
  calc
    _ ≤ ∑ t, (err + K * frequencyTreeWeight
        (pairedFrequencyKernel S D) (pairedFrequencyLeaf S V) n t) := by
      apply norm_sum_le_of_le
      intro t _
      simpa only [frequencyTreeWeight_eq_splitList, mul_comm] using hR t
    _ = (Fintype.card (FrequencyTree (S × S) n) : ℝ) * err +
        K * ∑ t, frequencyTreeWeight (pairedFrequencyKernel S D) (pairedFrequencyLeaf S V) n t := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hK)


theorem pattern_frequency_norm_sum_le (S : Finset ℤ) (n N V : ℕ)
    (D E K err : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E) (hK : 0 ≤ K) (herr : 0 ≤ err)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D) :
    let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
    ∀ R : Setoid (Bool × MovingSampleIndex n) → FrequencyTree (S × S) n → ℂ,
    (∀ s t, ‖R s t‖ ≤
      ((2 : ℝ) ^ Fintype.card (Quotient s) * E ^ (4 * n * 2 ^ n - Fintype.card (Quotient s))) *
        (err + K * (frequencyLeafWeight (pairedFrequencyLeaf S V) n t *
          ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod))) →
    ‖∑ s, ∑ t, R s t‖ ≤
      ((2 : ℝ) ^ ((4 * n * 2 ^ n) ^ 2) * (max 2 E) ^ (4 * n * 2 ^ n)) *
        ((Fintype.card (FrequencyTree (S × S) n) : ℝ) * err +
          K * ((8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (2 ^ n - 1) *
            (2 * (V : ℝ)) ^ (2 * 2 ^ n))) := by
  dsimp only
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  intro R hR
  let T : ℝ := (Fintype.card (FrequencyTree (S × S) n) : ℝ) * err +
    K * ((8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (2 ^ n - 1) *
      (2 * (V : ℝ)) ^ (2 * 2 ^ n))
  have hlog := Real.log_natCast_nonneg N
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hs (s : Setoid (Bool × MovingSampleIndex n)) :
      ‖∑ t, R s t‖ ≤ T * ((2 : ℝ) ^ Fintype.card (Quotient s) *
        E ^ (4 * n * 2 ^ n - Fintype.card (Quotient s))) := by
    let κ : ℝ := (2 : ℝ) ^ Fintype.card (Quotient s) *
      E ^ (4 * n * 2 ^ n - Fintype.card (Quotient s))
    have hκ : 0 ≤ κ := mul_nonneg (by positivity) (pow_nonneg hE _)
    have h := paired_frequency_norm_sum_le S n N V D (κ * K) (κ * err) hD
      (mul_nonneg hκ hK) hS hdiv (R s) (fun t => by
        simpa only [κ, mul_add, mul_assoc] using hR s t)
    exact h.trans_eq (by dsimp only [T]; ring)
  have h := movingPattern_error_sum_le n E T hE hT (fun s => ∑ t, R s t) hs
  exact h.trans_eq (by ring)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/PairedScheduledNormBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem paired_scheduled_frequency_budget (V : ℕ → ℕ) (hV : Monotone V) (n : ℕ)
    (D K err : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ V n ^ 2 → (q.divisors.card : ℝ) ≤ D)
    (F : FrequencyTree ℤ n → FrequencyTree ℤ n → ℝ)
    (hF : ∀ a b, 0 ≤ F a b)
    (hzeroL : ∀ a : ScheduledFrequencyIndex V n, ∀ t,
      ¬(∀ s ∈ allFrequencyList n (scheduledFrequencyHistory V n a), s ≠ 0) →
        F (scheduledFrequencyHistory V n a) t = 0)
    (hzeroR : ∀ t, ∀ a : ScheduledFrequencyIndex V n,
      ¬(∀ s ∈ allFrequencyList n (scheduledFrequencyHistory V n a), s ≠ 0) →
        F t (scheduledFrequencyHistory V n a) = 0)
    (hpoint : ∀ t : FrequencyTree (((transferFrequencyRange (V n)).erase 0) ×
      ((transferFrequencyRange (V n)).erase 0)) n,
      F (frequencyTreeMap Subtype.val n
          (frequencyPairProjection ((transferFrequencyRange (V n)).erase 0) n false t))
        (frequencyTreeMap Subtype.val n
          (frequencyPairProjection ((transferFrequencyRange (V n)).erase 0) n true t)) ≤
      err + K * (frequencyLeafWeight (pairedFrequencyLeaf ((transferFrequencyRange (V n)).erase 0)
        (V 0)) n t * ((frequencySplitList ((transferFrequencyRange (V n)).erase 0) n t).map
          (pairFrequencySupportBound D)).prod)) :
    (∑ a : ScheduledFrequencyIndex V n, ∑ b : ScheduledFrequencyIndex V n,
      F (scheduledFrequencyHistory V n a) (scheduledFrequencyHistory V n b)) ≤
    (Fintype.card (FrequencyTree (((transferFrequencyRange (V n)).erase 0) ×
      ((transferFrequencyRange (V n)).erase 0)) n) : ℝ) * err +
      K * ((8 * D ^ 4 * (1 + Real.log (V n)) ^ 3) ^ (2 ^ n - 1) *
        (2 * (V 0 : ℝ)) ^ (2 * 2 ^ n)) := by
  let S := (transferFrequencyRange (V n)).erase 0
  let H := fun t : FrequencyTree (S × S) n =>
    F (frequencyTreeMap Subtype.val n (frequencyPairProjection S n false t))
      (frequencyTreeMap Subtype.val n (frequencyPairProjection S n true t))
  have hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ V n := by
    intro s hs
    exact ⟨(Finset.mem_erase.mp hs).1, (mem_transferFrequencyRange _ _).mp (Finset.mem_erase.mp hs).2⟩
  have hbudget := paired_frequency_norm_sum_le S n (V n) (V 0) D K err hD hK hS hdiv
    (fun t => (H t : ℂ)) (fun t => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hF _ _)]
      exact hpoint t)
  have hsum0 : 0 ≤ ∑ t : FrequencyTree (S × S) n, H t := Finset.sum_nonneg (fun _ _ => hF _ _)
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg hsum0] at hbudget
  apply (paired_scheduled_history_sum_le V hV n F hF hzeroL hzeroR).trans
  apply le_trans _ hbudget
  apply Finset.sum_le_sum
  intro t _
  split_ifs with hcut
  · exact le_rfl
  · exact hF _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RestoredHarmonicCells.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem primeSubsetLogMeasure_restored_mass (S D : Finset ℕ)
    (hS : (∑ p ∈ S \ D, (p : ℝ)⁻¹) ≠ 0) :
    (primeSubsetLogMeasure S (∑ p ∈ S \ D, (p : ℝ)⁻¹)⁻¹).real Set.univ =
      1 + (∑ p ∈ S \ D, (p : ℝ)⁻¹)⁻¹ * ∑ p ∈ S ∩ D, (p : ℝ)⁻¹ := by
  rw [primeSubsetLogMeasure_mass S _ (by positivity)]
  have hs := Finset.sum_inter_add_sum_sdiff S D (fun p : ℕ => (p : ℝ)⁻¹)
  rw [← hs, mul_add, inv_mul_cancel₀ hS, add_comm]


theorem PublishedProgressionInput.harmonic_cells_mass_error
    (P : PublishedProgressionInput) {C : Type*} [Fintype C]
    (Q : ℕ) (hQ : 2 ≤ Q) (u v : C → ℝ)
    (hu : ∀ c, 1 ≤ u c) (huv : ∀ c, u c ≤ v c) (hshort : ∀ c, v c ≤ u c + 1)
    (Z : ℝ) (hZ : 0 ≤ Z) :
    |(bulkCellMixture Z (fun c => primeLogCellMeasure 1 0 (u c) (v c))).real Set.univ -
      Z * ∑ c, ∫ x in Set.Ioc (u c) (v c), (x : ℝ)⁻¹| ≤
      Z * ∑ c, bulkPrimeErrorFactor P Q (u c) := by
  let μ := fun c => primeLogCellMeasure 1 0 (u c) (v c)
  let ν := fun c => primeGiantMeasure P Q 1 0 (u c) (v c)
  let _ : ∀ c, IsFiniteMeasure (ν c) := fun c =>
    finite_primeGiantMeasure P Q 1 0 (u c) (v c) (lt_of_lt_of_le zero_lt_one (hu c))
  have h := (bulkConstant (σ := Unit) 1).cellMixture_comparison Z hZ μ ν ()
    (fun c => bulkPrimeErrorFactor P Q (u c)) (fun c _ => by
      rw [bulkConstant_average_one, bulkConstant_average_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      exact primeLogCell_page_mass_error P hQ (by norm_num) (by omega) (by simp)
        (u c) (v c) (hu c) (huv c) (hshort c)) (fun _ => 0)
  rw [bulkConstant_average_one, bulkConstant_average_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  rw [bulkCellMixture_mass Z hZ ν] at h
  simpa only [ν, primeGiantMeasure_one_mass P Q 0 _ _ (lt_of_lt_of_le zero_lt_one (hu _))] using h


theorem PublishedProgressionInput.restored_harmonic_cells_le_two
    (P : PublishedProgressionInput) {C : Type*} [Fintype C]
    (Q : ℕ) (hQ : 2 ≤ Q) (u v : C → ℝ)
    (hu : ∀ c, 1 ≤ u c) (huv : ∀ c, u c ≤ v c) (hshort : ∀ c, v c ≤ u c + 1)
    (hsep : ∀ c d, c ≠ d → v c ≤ u d ∨ v d ≤ u c)
    (D : Finset ℕ)
    (hS : (∑ p ∈ primeCellSupport 1 (fun _ => 0) u v \ D, (p : ℝ)⁻¹) ≠ 0)
    (herror :
      (∑ p ∈ primeCellSupport 1 (fun _ => 0) u v \ D, (p : ℝ)⁻¹)⁻¹ *
        ((∑ p ∈ primeCellSupport 1 (fun _ => 0) u v ∩ D, (p : ℝ)⁻¹) +
          ∑ c, bulkPrimeErrorFactor P Q (u c)) ≤ 1) :
    (∑ p ∈ primeCellSupport 1 (fun _ => 0) u v \ D, (p : ℝ)⁻¹)⁻¹ *
      ∑ c, ∫ x in Set.Ioc (u c) (v c), (x : ℝ)⁻¹ ≤ 2 := by
  let S := primeCellSupport 1 (fun _ : C => 0) u v
  let Z := (∑ p ∈ S \ D, (p : ℝ)⁻¹)⁻¹
  have hz : 0 ≤ Z := by positivity
  have he := P.harmonic_cells_mass_error Q hQ u v hu huv hshort Z hz
  have hm := primeSubsetLogMeasure_restored_mass S D hS
  have hsep' : ∀ c d, c ≠ d → ¬Nat.ModEq 1 (0 : ℕ) 0 ∨ v c ≤ u d ∨ v d ≤ u c :=
    fun c d hcd => Or.inr (hsep c d hcd)
  change (primeSubsetLogMeasure (primeCellSupport 1 (fun _ : C => 0) u v) Z).real Set.univ =
    1 + Z * ∑ p ∈ S ∩ D, (p : ℝ)⁻¹ at hm
  rw [primeSubsetLogMeasure_cells 1 (fun _ : C => 0) u v Z hsep'] at hm
  rw [hm] at he
  have hlow := (abs_le.mp he).1
  change Z * ((∑ p ∈ S ∩ D, (p : ℝ)⁻¹) + ∑ c, bulkPrimeErrorFactor P Q (u c)) ≤ 1 at herror
  change Z * ∑ c, ∫ x in Set.Ioc (u c) (v c), (x : ℝ)⁻¹ ≤ 2
  rw [mul_add] at herror
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RestoredPrimeCellExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem harmonic_mass_ne_zero_of_sdiff (S D : Finset ℕ)
    (h : (∑ p ∈ S \ D, (p : ℝ)⁻¹) ≠ 0) : (∑ p ∈ S, (p : ℝ)⁻¹) ≠ 0 := by
  have hp : 0 < ∑ p ∈ S \ D, (p : ℝ)⁻¹ :=
    lt_of_le_of_ne (Finset.sum_nonneg fun p _ => by positivity) (Ne.symm h)
  exact ne_of_gt (hp.trans_le (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    (fun p _ _ => by positivity)))


theorem restored_prime_prior_atom (P S D : Finset ℕ)
    (h : (∑ p ∈ S \ D, (p : ℝ)⁻¹) ≠ 0) (p : P) :
    ((∑ t ∈ S \ D, (t : ℝ)⁻¹)⁻¹ * ∑ t ∈ S, (t : ℝ)⁻¹) * primeSubsetPrior P S p =
      if (p : ℕ) ∈ S then (∑ t ∈ S \ D, (t : ℝ)⁻¹)⁻¹ * (p : ℝ)⁻¹ else 0 := by
  unfold primeSubsetPrior
  by_cases hp : (p : ℕ) ∈ S
  · rw [ite_eq_left hp, ite_eq_left hp, div_eq_mul_inv]
    have hs := harmonic_mass_ne_zero_of_sdiff S D h
    calc
      _ = (∑ t ∈ S \ D, (t : ℝ)⁻¹)⁻¹ * (p : ℝ)⁻¹ *
          ((∑ t ∈ S, (t : ℝ)⁻¹) * (∑ t ∈ S, (t : ℝ)⁻¹)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hs, mul_one]
  · simp [hp]

theorem restored_prime_cell_expansion {J C : Type*} [Fintype J] [Fintype C]
    (P : Finset ℕ) (q : J → ℕ) (a : J → C → ℕ) (u v : J → C → ℝ) (c₀ : C)
    (hP : ∀ j, primeCellSupport (q j) (a j) (u j) (v j) ⊆ P)
    (hsep : ∀ j c d, c ≠ d →
      ¬Nat.ModEq (q j) (a j c) (a j d) ∨ v j c ≤ u j d ∨ v j d ≤ u j c)
    (D : J → Finset ℕ)
    (hD : ∀ j, (∑ p ∈ primeCellSupport (q j) (a j) (u j) (v j) \ D j, (p : ℝ)⁻¹) ≠ 0)
    (f : (J → C) → BulkIntegrand J) :
    let S := fun j => primeCellSupport (q j) (a j) (u j) (v j)
    let Z := fun j => (∑ p ∈ S j \ D j, (p : ℝ)⁻¹)⁻¹
    ((∏ j, Z j : ℝ) : ℂ) * ∑ c : J → C,
      ∫ y, f c y ∂Measure.pi (fun j => primeLogCellMeasure (q j) (a j (c j)) (u j (c j)) (v j (c j))) =
    ∑ x : J → P,
      ((∏ j, (if (x j : ℕ) ∈ S j then Z j * (x j : ℝ)⁻¹ else 0) : ℝ) : ℂ) *
        f (fun j => primeCellLabel (q j) (a j) (u j) (v j) c₀ (x j)) (fun j => Real.log (x j : ℕ)) := by
  let S := fun j => primeCellSupport (q j) (a j) (u j) (v j)
  let T := fun j => ∑ p ∈ S j, (p : ℝ)⁻¹
  let Z := fun j => (∑ p ∈ S j \ D j, (p : ℝ)⁻¹)⁻¹
  let R := ∏ j, Z j * T j
  have ht (j : J) : T j ≠ 0 := harmonic_mass_ne_zero_of_sdiff (S j) (D j) (hD j)
  have hc : R * (∏ j, (T j)⁻¹) = ∏ j, Z j := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [mul_assoc, mul_inv_cancel₀ (ht j), mul_one]
  have h := congrArg ((R : ℂ) * ·) (original_prime_cell_expansion P q a u v c₀ hP hsep f)
  rw [← mul_assoc, ← Complex.ofReal_mul] at h
  change ((R * ∏ j, (T j)⁻¹ : ℝ) : ℂ) * _ = _ at h
  rw [hc] at h
  conv_rhs at h => rw [Finset.mul_sum]
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
  congr 2
  apply Finset.prod_congr rfl
  intro j _
  exact restored_prime_prior_atom P (S j) (D j) (hD j) (x j)


theorem restored_bulk_residue_expansion {J C : Type*} [Fintype J] [Fintype C]
    (P : Finset ℕ) (M : ℕ) [NeZero M] (u v : J → C → ℝ)
    (c₀ : C × (ZMod M)ˣ)
    (hP : ∀ j, primeCellSupport M (fun c : C × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) ⊆ P)
    (hsep : ∀ j (c d : C × (ZMod M)ˣ), c ≠ d →
      ¬Nat.ModEq M c.2.val.val d.2.val.val ∨ v j c.1 ≤ u j d.1 ∨ v j d.1 ≤ u j c.1)
    (D : J → Finset ℕ)
    (hD : ∀ j, (∑ p ∈ primeCellSupport M (fun c : C × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) \ D j, (p : ℝ)⁻¹) ≠ 0)
    (f : (J → C) → (J → (ZMod M)ˣ) → BulkIntegrand J) :
    let S := fun j => primeCellSupport M (fun c : C × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1)
    let Z := fun j => (∑ p ∈ S j \ D j, (p : ℝ)⁻¹)⁻¹
    let label := fun (x : J → P) j => primeCellLabel M
      (fun c : C × (ZMod M)ˣ => c.2.val.val) (fun c => u j c.1) (fun c => v j c.1) c₀ (x j)
    ((∏ j, Z j : ℝ) : ℂ) * ∑ c : J → C, ∑ z : J → (ZMod M)ˣ,
      ∫ y, f c z y ∂Measure.pi (fun j => primeLogCellMeasure M (z j).val.val (u j (c j)) (v j (c j))) =
    ∑ x : J → P,
      ((∏ j, (if (x j : ℕ) ∈ S j then Z j * (x j : ℝ)⁻¹ else 0) : ℝ) : ℂ) *
        f (fun j => (label x j).1) (fun j => (label x j).2) (fun j => Real.log (x j : ℕ)) := by
  have h := restored_prime_cell_expansion P (fun _ : J => M)
    (fun _ (c : C × (ZMod M)ˣ) => c.2.val.val)
    (fun j c => u j c.1) (fun j c => v j c.1) c₀ hP hsep D hD
    (fun a => f (fun j => (a j).1) (fun j => (a j).2))
  rw [sum_joint_cells_residues] at h
  exact h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkSignedBoxBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators


theorem bulk_signed_box_bound {I J C : Type*} [Fintype I] [Fintype J] [Fintype C]
    (r : ℕ) [NeZero r] (p : I → ℕ) [∀ i, NeZero (p i)]
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (P : PublishedProgressionInput) (Q : ℕ)
    (hpage : pageAtModulus (∏ i, bulkResidueModuli r p i) (selectedPageZero P Q) =
      pageAtModulus r (selectedPageZero P Q))
    (u v : J → C → ℝ) (hu : ∀ j c, 0 < u j c)
    (Z : J → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (hmass : ∀ j, Z j * ∑ c, ∫ x in Set.Ioc (u j c) (v j c), (x : ℝ)⁻¹ ≤ 2)
    (F : (J → C) → (J → ℝ) → (J → (ZMod r)ˣ) → ℂ)
    (G : ∀ i, (J → (ZMod (p i))ˣ) → ℂ) (A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hF : ∀ c y, (∀ j, y j ∈ Set.Ioc (u j (c j)) (v j (c j))) → ∀ a, ‖F c y a‖ ≤ A)
    (hlocal : ∀ i, ‖(Fintype.card (J → (ZMod (p i))ˣ) : ℂ)⁻¹ * ∑ z, G i z‖ ≤ δ)
    (f : (J → C) → (J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ) → BulkIntegrand J)
    (hf : ∀ c z y, f c z y = F c y (bulkResidueEquiv r p hc z).1 *
      ∏ i, G i ((bulkResidueEquiv r p hc z).2 i)) :
    ‖((∏ j, Z j : ℝ) : ℂ) * ∑ c : J → C, ∑ z, ∫ y, f c z y ∂Measure.pi (fun j =>
      primeGiantMeasure P Q (∏ i, bulkResidueModuli r p i) (z j).val.val (u j (c j)) (v j (c j)))‖ ≤
      A * 4 ^ Fintype.card J * δ ^ Fintype.card I := by
  let H := fun j c => ∫ x in Set.Ioc (u j c) (v j c), (x : ℝ)⁻¹
  have hH (j : J) (c : C) : 0 ≤ H j c := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact inv_nonneg.mpr ((hu j c).trans hx.1).le
  let E := fun c : J → C => ∑ z, ∫ y, f c z y ∂Measure.pi (fun j =>
    primeGiantMeasure P Q (∏ i, bulkResidueModuli r p i) (z j).val.val (u j (c j)) (v j (c j)))
  have hE (c : J → C) : ‖E c‖ ≤ ((A * 2 ^ Fintype.card J) * δ ^ Fintype.card I) *
      ∏ j, H j (c j) :=
    bulk_signed_integral_bound r p hc P Q hpage (fun j => u j (c j)) (fun j => v j (c j))
      (fun j => hu j (c j)) (F c) G A δ hA hδ (hF c) hlocal (f c) (hf c)
  have h := bulk_box_sum_bound Z hZ H hH hmass ((A * 2 ^ Fintype.card J) * δ ^ Fintype.card I)
    (mul_nonneg (mul_nonneg hA (by positivity)) (pow_nonneg hδ _)) E hE
  refine h.trans_eq ?_
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkSeparatedKernelBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

noncomputable def BulkIntegrand.constMul {J : Type*}
    (f : BulkIntegrand J) (a : ℂ) : BulkIntegrand J where
  toFun y := a * f y
  measurable := measurable_const.mul f.measurable
  bounded := by
    obtain ⟨C, hC, hf⟩ := f.bounded
    exact ⟨‖a‖ * C, mul_nonneg (norm_nonneg _) hC, fun y => by
      simpa only [norm_mul] using mul_le_mul_of_nonneg_left (hf y) (norm_nonneg a)⟩

theorem bulk_separated_kernel_bound {I J C : Type*} [Fintype I] [Fintype J] [Fintype C]
    (r : ℕ) [NeZero r] (p : I → ℕ) [∀ i, NeZero (p i)]
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (P : PublishedProgressionInput) (Q : ℕ)
    (hpage : pageAtModulus (∏ i, bulkResidueModuli r p i) (selectedPageZero P Q) =
      pageAtModulus r (selectedPageZero P Q))
    (u v : J → C → ℝ) (hu : ∀ j c, 0 < u j c)
    (Z : J → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (hmass : ∀ j, Z j * ∑ c, ∫ x in Set.Ioc (u j c) (v j c), (x : ℝ)⁻¹ ≤ 2)
    (K : BulkIntegrand J) (F : (J → (ZMod r)ˣ) → ℂ)
    (G : ∀ i, (J → (ZMod (p i))ˣ) → ℂ)
    (W A δ : ℝ) (hW : 0 ≤ W) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hK : ∀ y, ‖K y‖ ≤ W) (hF : ∀ a, ‖F a‖ ≤ A)
    (hlocal : ∀ i, ‖(Fintype.card (J → (ZMod (p i))ˣ) : ℂ)⁻¹ * ∑ z, G i z‖ ≤ δ) :
    let H := fun z => K.constMul (F (bulkResidueEquiv r p hc z).1 *
      ∏ i, G i ((bulkResidueEquiv r p hc z).2 i))
    ‖∑ z, ∫ y, H z y ∂Measure.pi (fun j => bulkCellMixture (Z j)
      (fun c => primeGiantMeasure P Q (∏ i, bulkResidueModuli r p i)
        (z j).val.val (u j c) (v j c)))‖ ≤
      (W * A) * 4 ^ Fintype.card J * δ ^ Fintype.card I := by
  let H := fun (z : J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ) =>
    K.constMul (F (bulkResidueEquiv r p hc z).1 * ∏ i, G i ((bulkResidueEquiv r p hc z).2 i))
  let μ := fun (z : J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ) j c =>
    primeGiantMeasure P Q (∏ i, bulkResidueModuli r p i) (z j).val.val (u j c) (v j c)
  let _ : ∀ z j c, IsFiniteMeasure (μ z j c) := fun z j c =>
    finite_primeGiantMeasure P Q _ _ _ _ (hu j c)
  change ‖∑ z, ∫ y, H z y ∂Measure.pi (fun j => bulkCellMixture (Z j) (μ z j))‖ ≤ _
  rw [bulk_residue_mixture_integral Z hZ μ H]
  apply bulk_signed_box_bound r p hc P Q hpage u v hu Z hZ hmass
    (fun _ y a => K y * F a) G (W * A) δ (mul_nonneg hW hA) hδ
  · intro _ y _ a
    rw [norm_mul]
    exact mul_le_mul (hK y) (hF a) (norm_nonneg _) hW
  · exact hlocal
  · intro _ z y
    change (F _ * ∏ i, G i _) * K y = (K y * F _) * ∏ i, G i _
    ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkWeightedCellComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators


theorem bulk_weighted_cell_comparison {J C R : Type*}
    [Fintype J] [Fintype C] [Fintype R]
    (K : BulkIntegrand J) (a : R → ℂ) (Z : J → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (μ ν : (J → C) → R → J → Measure ℝ)
    [∀ c z j, IsFiniteMeasure (μ c z j)] [∀ c z j, IsFiniteMeasure (ν c z j)]
    (E : (J → C) → R → ℝ)
    (hE : ∀ c z, ‖(∫ y, K y ∂Measure.pi (μ c z)) -
      ∫ y, K y ∂Measure.pi (ν c z)‖ ≤ E c z) :
    ‖((∏ j, Z j : ℝ) : ℂ) * ∑ c : J → C, ∑ z,
        ∫ y, (K.constMul (a z)) y ∂Measure.pi (μ c z) -
      ((∏ j, Z j : ℝ) : ℂ) * ∑ c : J → C, ∑ z,
        ∫ y, (K.constMul (a z)) y ∂Measure.pi (ν c z)‖ ≤
      (∏ j, Z j) * ∑ c : J → C, ∑ z, ‖a z‖ * E c z := by
  have hprod : 0 ≤ ∏ j, Z j := Finset.prod_nonneg fun j _ => hZ j
  simp only [BulkIntegrand.constMul, integral_const_mul]
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hprod]
  apply mul_le_mul_of_nonneg_left _ hprod
  rw [← Finset.sum_sub_distrib]
  apply norm_sum_le_of_le
  intro c _
  rw [← Finset.sum_sub_distrib]
  apply norm_sum_le_of_le
  intro z _
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (hE c z) (norm_nonneg _)

theorem bulk_weighted_cell_bound {J C R : Type*}
    [Fintype J] [Fintype C] [Fintype R]
    (K : BulkIntegrand J) (a : R → ℂ) (Z : J → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (μ ν : (J → C) → R → J → Measure ℝ)
    [∀ c z j, IsFiniteMeasure (μ c z j)] [∀ c z j, IsFiniteMeasure (ν c z j)]
    (E : (J → C) → R → ℝ)
    (hE : ∀ c z, ‖(∫ y, K y ∂Measure.pi (μ c z)) -
      ∫ y, K y ∂Measure.pi (ν c z)‖ ≤ E c z)
    (B : ℝ)
    (hmain : ‖((∏ j, Z j : ℝ) : ℂ) * ∑ c : J → C, ∑ z,
      ∫ y, (K.constMul (a z)) y ∂Measure.pi (ν c z)‖ ≤ B) :
    ‖((∏ j, Z j : ℝ) : ℂ) * ∑ c : J → C, ∑ z,
      ∫ y, (K.constMul (a z)) y ∂Measure.pi (μ c z)‖ ≤
      B + (∏ j, Z j) * ∑ c : J → C, ∑ z, ‖a z‖ * E c z := by
  have he := bulk_weighted_cell_comparison K a Z hZ μ ν E hE
  rw [norm_sub_rev] at he
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add hmain he)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/IndexedBulkCellError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.bulk_kernel_weighted_cells_comparison_indexed
    (P : PublishedProgressionInput) {σ J C : Type*} [Fintype σ] [Fintype J] [Fintype C] {n : ℕ}
    (base : σ → ℝ) (S : Finset σ) (e : J ↪ σ) (he : ∀ i, e i ∈ S)
    (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n)
    (hT : ∀ b i, (T b).CompensationAbsent (e i))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : ∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V))
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (d r : ℕ) (hsize : ∀ b, (T b).SizeLE d) (hregular : ∀ b, (T b).RegularLengthLE r)
    (L R : ℝ) (f : BulkIntegrand σ)
    (hf : ∀ x, f x = realValueKernelPair (bulkLogValues base S x)
      childBound pivotBound T ψ X lo hi hlo hhi φ G L R)
    (Q M : ℕ) [NeZero M] (hQ : 2 ≤ Q) (hM : M ≤ Q)
    (u v : J → C → ℝ) (hu : ∀ i c, 1 ≤ u i c)
    (huv : ∀ i c, u i c ≤ v i c) (hshort : ∀ i c, v i c ≤ u i c + 1)
    (hmass : ∀ i c (a : (ZMod M)ˣ),
      ∑ p ∈ primeLogCellSet M a.val.val (u i c) (v i c), (p : ℝ)⁻¹ ≤ 2)
    (Z : J → ℝ) (hZ : ∀ i, 0 ≤ Z i)
    (a : (J → (ZMod M)ˣ) → ℂ) :
    let K := f.pullBulk base e
    let E := fun c : J → C => 2 ^ Fintype.card J * ∑ i,
      bulkKernelPairComparisonBudget ψ V lo hi n d r 0 B D * bulkPrimeErrorFactor P Q (u i (c i))
    ‖((∏ i, Z i : ℝ) : ℂ) * ∑ c : J → C, ∑ z : J → (ZMod M)ˣ,
        ∫ y, (K.constMul (a z)) y ∂Measure.pi (fun i =>
          primeLogCellMeasure M (z i).val.val (u i (c i)) (v i (c i))) -
      ((∏ i, Z i : ℝ) : ℂ) * ∑ c : J → C, ∑ z : J → (ZMod M)ˣ,
        ∫ y, (K.constMul (a z)) y ∂Measure.pi (fun i =>
          primeGiantMeasure P Q M (z i).val.val (u i (c i)) (v i (c i)))‖ ≤
      (∏ i, Z i) * ∑ c : J → C, ∑ z, ‖a z‖ * E c := by
  let μ := fun (c : J → C) (z : J → (ZMod M)ˣ) i =>
    primeLogCellMeasure M (z i).val.val (u i (c i)) (v i (c i))
  let ν := fun (c : J → C) (z : J → (ZMod M)ˣ) i =>
    primeGiantMeasure P Q M (z i).val.val (u i (c i)) (v i (c i))
  let _ : ∀ c z i, IsFiniteMeasure (ν c z i) := fun c z i =>
    finite_primeGiantMeasure P Q _ _ _ _ (lt_of_lt_of_le zero_lt_one (hu i (c i)))
  let E := fun c : J → C => 2 ^ Fintype.card J * ∑ i,
    bulkKernelPairComparisonBudget ψ V lo hi n d r 0 B D * bulkPrimeErrorFactor P Q (u i (c i))
  have herr (c : J → C) (z : J → (ZMod M)ˣ) :
      ‖(∫ y, (f.pullBulk base e) y ∂Measure.pi (μ c z)) -
        ∫ y, (f.pullBulk base e) y ∂Measure.pi (ν c z)‖ ≤ E c := by
    exact P.bulk_kernel_integral_comparison_indexed base S e he childBound pivotBound T hT
      ψ X lo hi V hlo hhi hV φ G B D hB hD hφ hlip hout d r hsize hregular L R f hf
      hQ (fun _ => M) (fun i => (z i).val.val) (fun i => u i (c i)) (fun i => v i (c i))
      (fun _ => Nat.pos_of_ne_zero (NeZero.ne M)) (fun _ => hM)
      (fun i => ZMod.val_coe_unit_coprime (z i))
      (fun i => hu i (c i)) (fun i => huv i (c i)) (fun i => hshort i (c i))
      (fun i => hmass i (c i) (z i))

  have h := bulk_weighted_cell_comparison (f.pullBulk base e) a Z hZ μ ν
    (fun c _ => E c) herr
  dsimp only [μ, ν, E] at h ⊢
  simp only [finite_univ_canonical] at h ⊢
  exact h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkWeightedErrorBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem bulkPrimeErrorFactor_nonneg (P : PublishedProgressionInput) (Q : ℕ) (u : ℝ) :
    0 ≤ bulkPrimeErrorFactor P Q u := by
  unfold bulkPrimeErrorFactor
  have := P.errorConstant_nonneg
  positivity

theorem bulkPrimeErrorFactor_antitone (P : PublishedProgressionInput) {Q : ℕ} (hQ : 2 ≤ Q)
    {u v : ℝ} (huv : u ≤ v) : bulkPrimeErrorFactor P Q v ≤ bulkPrimeErrorFactor P Q u := by
  have hlog : 0 < Real.log (4 * (Q : ℝ)) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith
  have hroot : -P.decay * Real.sqrt v ≤ -P.decay * Real.sqrt u :=
    mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt huv) (neg_nonpos.mpr P.decay_pos.le)
  have hpage : -P.kappa * v / Real.log (4 * (Q : ℝ)) ≤
      -P.kappa * u / Real.log (4 * (Q : ℝ)) := by
    apply div_le_div_of_nonneg_right _ hlog.le
    exact mul_le_mul_of_nonpos_left huv (neg_nonpos.mpr P.kappa_pos.le)
  unfold bulkPrimeErrorFactor
  exact add_le_add
    (add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hroot)
        (mul_nonneg (by norm_num) P.errorConstant_nonneg))
      (Real.exp_le_exp.mpr hpage))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg huv)) (by norm_num))

theorem bulkKernelPairComparisonBudget_nonneg (ψ : 𝓢(ℝ, ℂ)) (V lo hi : ℝ)
    (n d r e : ℕ) (B D : ℝ) : 0 ≤ bulkKernelPairComparisonBudget ψ V lo hi n d r e B D := by
  unfold bulkKernelPairComparisonBudget
  positivity


theorem bulk_weighted_error_budget {J Cell : Type*} [Fintype J] [Fintype Cell]
    (P : PublishedProgressionInput) {Q M : ℕ} [NeZero M] (hQ : 2 ≤ Q)
    (Z : J → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (a : (J → (ZMod M)ˣ) → ℂ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ z, ‖a z‖ ≤ A)
    (u : J → Cell → ℝ) (T : ℝ) (hu : ∀ j c, T ≤ u j c)
    (B : ℝ) (hB : 0 ≤ B) :
    (∏ j, Z j) * ∑ c : J → Cell, ∑ z : J → (ZMod M)ˣ, ‖a z‖ *
      (2 ^ Fintype.card J * ∑ j, B * bulkPrimeErrorFactor P Q (u j (c j))) ≤
    ((∏ j, Z j) * (Fintype.card Cell : ℝ) ^ Fintype.card J *
      (Fintype.card (ZMod M)ˣ : ℝ) ^ Fintype.card J * A *
      2 ^ Fintype.card J * (Fintype.card J : ℝ) * B) * bulkPrimeErrorFactor P Q T := by
  have hpoint (c : J → Cell) :
      2 ^ Fintype.card J * ∑ j, B * bulkPrimeErrorFactor P Q (u j (c j)) ≤
      2 ^ Fintype.card J * (Fintype.card J : ℝ) * B * bulkPrimeErrorFactor P Q T := by
    apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (bulkPrimeErrorFactor_antitone P hQ (hu j (c j))) hB) (by positivity))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring_nf
    rfl
  calc
    _ ≤ (∏ j, Z j) * ∑ _c : J → Cell, ∑ _z : J → (ZMod M)ˣ,
        A * (2 ^ Fintype.card J * (Fintype.card J : ℝ) * B * bulkPrimeErrorFactor P Q T) := by
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun j _ => hZ j)
      apply Finset.sum_le_sum
      intro c _
      apply Finset.sum_le_sum
      intro z _
      exact mul_le_mul (ha z) (hpoint c)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
          mul_nonneg hB (bulkPrimeErrorFactor_nonneg P Q (u j (c j))))) hA
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow, nsmul_eq_mul]
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkWeightedCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem bulk_weighted_cost_le_exp {J Cell : Type*} [Fintype J] [Fintype Cell]
    (M : ℕ) [NeZero M] (Z : J → ℝ) (A B C L : ℝ)
    (hC : 1 ≤ C) (hL : 1 ≤ L) (hZ0 : ∀ j, 0 ≤ Z j) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hJ : (Fintype.card J : ℝ) ≤ C * L) (hZ : ∀ j, Z j ≤ Real.exp (C * L))
    (hcell : (Fintype.card Cell : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)))
    (hunit : (Fintype.card (ZMod M)ˣ : ℝ) ≤ Real.exp (Real.exp ((12 / 10000 : ℝ) * L)))
    (hA : A ≤ Real.exp (C * L * Real.exp ((1 / 1000 : ℝ) * L)))
    (hB : B ≤ Real.exp (C * L ^ 2)) :
    (∏ j, Z j) * (Fintype.card Cell : ℝ) ^ Fintype.card J *
        (Fintype.card (ZMod M)ˣ : ℝ) ^ Fintype.card J * A *
        2 ^ Fintype.card J * (Fintype.card J : ℝ) * B ≤
      Real.exp (8 * C ^ 2 * L ^ 2 + 8 * C ^ 2 * L * Real.exp ((14 / 10000 : ℝ) * L)) := by
  have hC0 : 0 ≤ C := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hCL : 0 ≤ C * L := mul_nonneg hC0 hL0
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hCeq : C ≤ C ^ 2 := by nlinarith
  have hbig : Real.exp ((12 / 10000 : ℝ) * L) ≤ Real.exp ((14 / 10000 : ℝ) * L) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hsmall : Real.exp ((1 / 1000 : ℝ) * L) ≤ Real.exp ((14 / 10000 : ℝ) * L) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hz : (∏ j, Z j) ≤ Real.exp (C ^ 2 * L ^ 2) := by
    calc
      _ ≤ ∏ _j : J, Real.exp (C * L) := Finset.prod_le_prod₀ (fun j _ => hZ0 j) (fun j _ => hZ j)
      _ = Real.exp ((Fintype.card J : ℝ) * (C * L)) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hJ hCL])
  have hp (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L))) :
      x ^ Fintype.card J ≤ Real.exp (C * L * Real.exp ((14 / 10000 : ℝ) * L)) := by
    apply (pow_le_pow_left₀ hx0 hx _).trans
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hJ (Real.exp_nonneg _))
  have hc := hp _ (Nat.cast_nonneg _) hcell
  have hu := hp _ (Nat.cast_nonneg _) (hunit.trans (Real.exp_le_exp.mpr hbig))
  have ha : A ≤ Real.exp (C * L * Real.exp ((14 / 10000 : ℝ) * L)) :=
    hA.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsmall hCL))
  have htwo : (2 : ℝ) ^ Fintype.card J ≤ Real.exp (C * L ^ 2) := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    apply (pow_le_pow_left₀ (by norm_num) he _).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hLsq hC0]
  have hj : (Fintype.card J : ℝ) ≤ Real.exp (C * L ^ 2) := by
    apply hJ.trans
    have he := Real.add_one_le_exp (C * L)
    exact (by linarith : C * L ≤ Real.exp (C * L)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLsq hC0))
  calc
    _ ≤ Real.exp (C ^ 2 * L ^ 2) *
        Real.exp (C * L * Real.exp ((14 / 10000 : ℝ) * L)) *
        Real.exp (C * L * Real.exp ((14 / 10000 : ℝ) * L)) *
        Real.exp (C * L * Real.exp ((14 / 10000 : ℝ) * L)) *
        Real.exp (C * L ^ 2) * Real.exp (C * L ^ 2) * Real.exp (C * L ^ 2) := by
      gcongr
    _ ≤ _ := by
      simp only [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_right
        (show C ^ 2 + 3 * C ≤ 8 * C ^ 2 by nlinarith) (sq_nonneg L)
      have h₂ := mul_le_mul_of_nonneg_right
        (show 3 * C ≤ 8 * C ^ 2 by nlinarith) (mul_nonneg hL0 (Real.exp_nonneg ((14 / 10000 : ℝ) * L)))
      nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkWeightedErrorRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators


theorem PublishedProgressionInput.bulk_weighted_error_rate
    (P : PublishedProgressionInput) (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (J Cell : Type) [Fintype J] [Fintype Cell]
      (M Q : ℕ) [NeZero M], 2 ≤ Q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 10000 : ℝ) * L) →
      ∀ (Z : J → ℝ) (a : (J → (ZMod M)ˣ) → ℂ) (A B T : ℝ),
      (∀ j, 0 ≤ Z j) → 0 ≤ A → 0 ≤ B →
      (Fintype.card J : ℝ) ≤ C * L →
      (∀ j, Z j ≤ Real.exp (C * L)) →
      (Fintype.card Cell : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) →
      (Fintype.card (ZMod M)ˣ : ℝ) ≤ Real.exp (Real.exp ((12 / 10000 : ℝ) * L)) →
      A ≤ Real.exp (C * L * Real.exp ((1 / 1000 : ℝ) * L)) →
      B ≤ Real.exp (C * L ^ 2) →
      (∀ z, ‖a z‖ ≤ A) →
      Real.exp ((39 / 10000 : ℝ) * L) ≤ T →
      ∀ u : J → Cell → ℝ, (∀ j c, T ≤ u j c) →
      (∏ j, Z j) * ∑ c : J → Cell, ∑ z : J → (ZMod M)ˣ, ‖a z‖ *
        (2 ^ Fintype.card J * ∑ j, B * bulkPrimeErrorFactor P Q (u j (c j))) ≤
      Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) := by
  filter_upwards [P.bulk_full_progression_budget_rate (8 * C ^ 2) 2,
    eventually_ge_atTop (1 : ℝ)] with L hrate hL
  intro J Cell _ _ M Q _ hQ hlog Z a A B T hZ0 hA0 hB0 hJ hZ hcell hunit hA hB ha hT u hu
  let V := (∏ j, Z j) * (Fintype.card Cell : ℝ) ^ Fintype.card J *
    (Fintype.card (ZMod M)ˣ : ℝ) ^ Fintype.card J * A *
      2 ^ Fintype.card J * (Fintype.card J : ℝ) * B
  have hV : V ≤ Real.exp (8 * C ^ 2 * L ^ 2 +
      8 * C ^ 2 * L * Real.exp ((14 / 10000 : ℝ) * L)) :=
    bulk_weighted_cost_le_exp M Z A B C L hC hL hZ0 hA0 hB0 hJ hZ hcell hunit hA hB
  exact (bulk_weighted_error_budget P hQ Z hZ0 a A hA0 ha u T hu B hB0).trans
    (hrate Q hQ hlog T V hT hV)

end Ostmann

end OAI

end
