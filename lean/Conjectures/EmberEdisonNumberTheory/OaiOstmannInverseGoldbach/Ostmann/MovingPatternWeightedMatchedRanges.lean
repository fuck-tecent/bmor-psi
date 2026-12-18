import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternMixedIntegralCRT
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedPageDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternMixedPrimeSelectedNormRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogPrimeObservableCost
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingLeafAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTemplate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkWeightedErrorRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternHalfLogGoodIdealIntegral
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternPrimeNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternGiantSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedModulusRange
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotLossBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRestoredEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogIntegrand

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternMatchedHaarComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.moving_pattern_matched_haar_rate
    (input : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (Afreq Wwin Bφ Dφ : ℝ) (hAfreq : 0 ≤ Afreq) (hWwin : 0 ≤ Wwin)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (B C J : Type) [Fintype C] [Fintype J] (N : ℕ)
        (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
        (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n)
        (slot : (TreeLeafIndex n × Fin m) ↪ B)
        (perm : Equiv.Perm (TreeLeafIndex n × Fin m)) (pattern : Bool × MovingSampleIndex n → C)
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
      let T := movingPatternFinBulkData e n m t (fun _ => small) slot perm pattern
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
            movingPatternPrimeObservable e t (fun _ => small) slot perm pattern
              primes hprimes childBound pivotBound hfreq (fun _ {_} _ => f)
              (fun _ {_} _ _ _ _ => 1) outside R r p g (fun i _ => Dq i) input
              (giantProgressionCutoff L) y ψ X lo hi hlo hhi φ G (Real.exp z) (Real.exp y) x) *
            (Real.exp (z - center) : ℂ) / (y : ℂ)) *
          movingPatternHaarProduct e (fun q : primes => (q : ℕ)) (fun q => hprimes _ q.property)
            n t (fun _ => small) (movingPatternBulkLeaves n m slot perm) pattern x‖ ≤
        Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) +
          Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L)) := by
  filter_upwards [input.moving_original_supported_separated_diagonal_prime_rate ψ n r₀ k
    Afreq Wwin Bφ Dφ hAfreq hWwin hBφ hDφ] with L hL
  dsimp only
  intro B C J _ _ N e tierB tierC t small slot perm pattern primes hprimes x p _ g Dq
    reg _ active sreg other greg f outside childBound pivotBound R r _ P _ _ _ hfreq V
    X lo hi hlo hhi φ G Jleft Jright diagonal
  let m := spectatorBulkCount k L
  let value := fun i => (x i : ℕ)
  let T := movingPatternFinBulkData e n m t (fun _ => small) slot perm pattern
  let hf := movingPatternFinBulkData_frequencies e t (fun _ => small) slot perm
    pattern (· ≠ 0) hfreq
  let nodes := fun b => (T b).formulaNodes value (fun i => (hprimes _ (x i).property).ne_zero)
    childBound pivotBound (hf b) (.prime false) (.prime true)
  let M := ∏ b, movingArithmeticModuli r p P Finset.univ b
  intro hB htier hdisjoint hV hlarge hfnorm hg hgnorm hout hR hprecision hsmallR hres hspecLarge hP hinj hc
    hRegEq hcop hfull hpageReg hpage houtside hreg hqs hsreg hother hgreg henergy
    hVA hwindow hpupper hφ hlip hφout u v a b center hcenter huv hv hvcenter ha hab hb
  have hprime (i) : (value i).Prime := hprimes _ (x i).property
  have hVN (side) : (T side).Frequencies (fun s => s.natAbs ≤ V) :=
    movingPatternFinBulkData_frequencies e t (fun _ => small) slot perm pattern _ hV side
  have hVR (side) : (T side).Frequencies (fun s => |(s : ℝ)| ≤ (V : ℝ)) :=
    (hVN side).mono (fun s hs => by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using (show (s.natAbs : ℝ) ≤ V by exact_mod_cast hs))
  have hsmall (side) := (T side).small_frequency_units value hprime V hlarge (hf side) (hVN side)
  have hfmod (side) := (T side).small_frequency_residues value hprime V hlarge (hf side) (hVN side)
  have hden (side i) : (T side).ModularDenominators value (p i) := by
    apply (T side).modularDenominators_of_units value (p i) (hres i)
    exact movingPatternFinBulkData_frequencies e t (fun _ => small) slot perm
      pattern (fun s => (s : ZMod (p i)) ≠ 0)
      (fun b s hs => intCast_ne_zero_of_natAbs_lt (p i) s (hfreq b s hs)
        ((hV b s hs).trans_lt (hspecLarge i))) side
  have hcover := movingPatternFinBulkData_internal_cover e tierB tierC t (fun _ => small)
    slot perm pattern hB htier (fun q : primes => (q : ℕ)) x
  have hcoverP (side o) (ho : o ∈ (T side).occurrences) (j) (hj : j ∈ o.current.compensationSlots) :
      value j ∈ P := by
    rw [hP]
    exact hcover side o ho j hj
  have hperiod := movingArithmeticModuli_periods r p P Finset.univ R (n + 1) hprecision

  have hweight (side) : ‖movingDataWeight (fun {_} _ => f) (fun {_} _ _ _ _ => 1) (T side)‖ ≤ 1 :=
    movingDataWeight_unit_norm_le_one (fun {_} _ => f) (fun s _ => hfnorm s) (T side)
  have hregular (side) : MovingSlotReversal.naturalProduct value (T side).regularSlots = ∏ j, reg j :=
    (movingPatternFinBulkData_regular_product_permuted e t small slot perm pattern value side).trans hRegEq
  have hqpos : 1 ≤ (∏ j, reg j) * M := by
    apply Nat.one_le_iff_ne_zero.mpr
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => (Fact.out : (reg j).Prime).ne_zero))
      (NeZero.ne M)
  have hh := hL (Fin (N + 1)) J p ((Sum.elim tierB tierC) ∘ e) value hprime hdisjoint outside
    childBound pivotBound T hf t
    (movingPatternFinBulkData_follows e t (fun _ => small) slot perm pattern)
    (movingPatternFinBulkData_levels e tierB tierC n m t (fun _ => small) slot perm pattern hB htier)
    (movingPatternFinBulkData_regular_coherent e t (fun _ => small) slot perm pattern)
    hsmall hfmod (fun _ {_} _ => f) (fun _ {_} _ _ _ _ => 1) g hg (fun _ => Dq)
    R hR hsmallR (fun side i => hden side i) hout reg hregular active sreg other greg
    X lo hi hlo hhi φ G Jleft Jright hφ hlip hφout diagonal V hVR (Nat.cast_nonneg _) hVA hwindow hpupper
    M inferInstance hperiod.1 (fun side o ho j hj => hperiod.2.1 _ (hcoverP side o ho j hj))
    (fun i => hperiod.2.2 i (Finset.mem_univ i))
    (by simpa only [hRegEq] using hcop)
    ((∏ j, reg j) * M) hqpos (by simpa only [hRegEq] using hfull) rfl
    houtside hreg hqs (by simpa only [hRegEq] using hpageReg)
    hsreg hother hgreg henergy u v a b center hcenter huv hv hvcenter ha hab hb hweight hgnorm
  rw [movingPatternPrimeObservable_outer_integral_crt e t (fun _ => small) slot perm
    pattern primes hprimes childBound pivotBound hfreq (fun _ {_} _ => f)
    (fun _ {_} _ _ _ _ => 1) outside R r p g (fun i _ => Dq i) input (giantProgressionCutoff L)
    ψ X lo hi hlo hhi φ G x P hP hinj hR hprecision hcoverP hc hpage]
  exact hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternWeightedMatchedNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.movingPattern_weighted_original_matched_norm
    (input : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (Afreq Wwin Bφ Dφ : ℝ) (hAfreq : 0 ≤ Afreq) (hWwin : 0 ≤ Wwin)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (B C J : Type) [Fintype B] [Fintype C] [Fintype J] (N : ℕ)
        (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
        (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n)
        (slot : (TreeLeafIndex n × Fin m) ↪ B)
        (perm : Equiv.Perm (TreeLeafIndex n × Fin m)) (pattern : Bool × MovingSampleIndex n → C)
        (_rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
        (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
        (μ : ℕ → primes → ℝ) (ν : B → primes → ℝ)
        (p : Fin m → ℕ) [∀ i, Fact (p i).Prime] (_hinjp : Function.Injective p)
        (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
        (reg : J → Fin (N + 1)) (active : J → Bool) (sreg : ℤ)
        (other : (Fin (N + 1) → primes) → J → ℤ) (greg : ∀ q : ℕ, ZMod q → ℂ)
        (f : ℤ → ℂ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
        (R : ℤ) (r : ℕ) [NeZero r] (V : ℕ)
        (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
        (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
        (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright : ℝ) (diagonal : Bool)
        (E U u v a b center : ℝ)
        (wgt : (Fin (N + 1) → primes) → ℂ),
      (∀ x, ‖wgt x‖ ≤ 1) →
      let : ∀ q : primes, Fact (q : ℕ).Prime := fun q => ⟨hprimes _ q.property⟩
      let T := movingPatternFinBulkData e n m t (fun _ => small) slot perm pattern
      let coeff := movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern (fun _ => 1)
      let Pi := fun x => movingPatternInternalPrimes e (fun q : primes => (q : ℕ)) x
      let M := fun x => ∏ z, movingArithmeticModuli r p (Pi x) Finset.univ z
      let Reg := fun x => MovingSlotReversal.naturalProduct (fun i => (x i : ℕ))
        (movingPatternRegularSlots e n m small slot)
      (∀ j q, 0 ≤ μ j q) → (∀ j q, 0 ≤ ν j q) →
      (∀ j, ∑ q, μ j q = 1) → (∀ j, ∑ q, ν j q = 1) →
      0 ≤ E → 0 ≤ U → (∀ j (q : primes), (q : ℝ) * μ j q ≤ E) →
      (∀ q : primes, (q : ℝ) ≤ U) →
      (∀ b, n ≤ tierB b) → (∀ i, tierC (pattern i) = movingSampleTier i.2) →
      (∀ b, ∀ s ∈ allFrequencyList n (t b), s.natAbs ≤ V) →
      (∀ s, ‖f s‖ ≤ 1) → (∀ i, g i 0 = 0) → (∀ i z, ‖g i z‖ ≤ (p i : ℝ)) →
      (∀ q ∈ outside, ∃ i, p i = q) →
      (∀ b, (T b).frequencyProduct ∣ R) → R ^ (n + 1) ∣ (r : ℤ) →
      (∀ i, r.Coprime (p i)) → (∀ i, V < p i) →
      (V : ℝ) ≤ Real.exp (Afreq * m) → hi - lo ≤ Real.exp (Wwin * m) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      (∀ z, |φ z| ≤ Bφ) → (∀ z w, |φ z - φ w| ≤ Dφ * |z - w|) →
      (∀ z, 1 ≤ |z| → φ z = 0) →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ center → u ≤ v → v ≤ u + 1 → v ≤ center + 1 →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ a → a ≤ b → b ≤ a + 1 →
      (∀ x, Reg x = ∏ j, (x (reg j) : ℕ)) →
      (∀ x, coeff x ≠ 0 →
        (∀ b, movingRegularOutsidePairwise (fun i => (x i : ℕ)) outside (T b)) →
        (∀ i j, (Sum.elim tierB tierC) (e i) ≠ (Sum.elim tierB tierC) (e j) →
          (x i : ℕ) ≠ (x j : ℕ)) ∧
        (∀ i, V < (x i : ℕ)) ∧
        (∀ i, IsCoprime ((x i : ℕ) : ℤ) R) ∧
        (∀ i, r.Coprime (x i : ℕ)) ∧
        (∀ i j, ((x j : ℕ) : ZMod (p i)) ≠ 0) ∧
        (Reg x).Coprime (M x) ∧ Reg x * M x ≤ giantProgressionCutoff L ∧
        pageAtModulus (Reg x * M x) (selectedPageZero input (giantProgressionCutoff L)) =
          pageAtModulus (M x) (selectedPageZero input (giantProgressionCutoff L)) ∧
        pageAtModulus (M x) (selectedPageZero input (giantProgressionCutoff L)) =
          pageAtModulus r (selectedPageZero input (giantProgressionCutoff L)) ∧
        Pairwise (fun i j => (x (reg i) : ℕ).Coprime (x (reg j) : ℕ)) ∧
        (∀ i, (sreg : ZMod (x (reg i) : ℕ)) ≠ 0) ∧
        (∀ i, (other x i : ZMod (x (reg i) : ℕ)) ≠ 0) ∧
        (∀ i, greg (x (reg i) : ℕ) 0 = 0) ∧
        (∀ i, (∑ z : ZMod (x (reg i) : ℕ), ‖greg (x (reg i) : ℕ) z‖ ^ 2) = (x (reg i) : ℕ))) →
      let actual := movingOriginalPatternMatchedObservable e t small slot perm pattern primes hprimes
        p g Dq reg active sreg other greg f outside childBound pivotBound ψ X lo hi φ G
        Jleft Jright diagonal u v a b center
      let integral := fun x => ∫ z in Set.Ioc u v, ∫ y in Set.Ioc a b,
        ((giantOuterWeight φ Jleft Jright diagonal (Real.exp z) (Real.exp y) *
          (inactiveRegularDensity (fun q : primes => (q : ℕ)) reg active x : ℂ)) *
          movingPatternPrimeObservable e t (fun _ => small) slot perm pattern
            primes hprimes childBound pivotBound hfreq (fun _ {_} _ => f)
            (fun _ {_} _ _ _ _ => 1) outside R r p g (fun i _ => Dq i) input
            (giantProgressionCutoff L) y ψ X lo hi hlo hhi φ G (Real.exp z) (Real.exp y) x) *
            (Real.exp (z - center) : ℂ) / (y : ℂ)
      ‖∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern (fun x => wgt x * actual x) x‖ ≤
        (((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)) * U ^ Fintype.card C) *
          (Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) +
            Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L))) +
        ‖∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern (fun x => wgt x * integral x) x *
          movingPatternHaarProduct e (fun q : primes => (q : ℕ)) (fun q => hprimes _ q.property)
            n t (fun _ => small) (movingPatternBulkLeaves n m slot perm) pattern x‖ := by
  filter_upwards [input.moving_pattern_matched_haar_rate ψ n r₀ k Afreq Wwin Bφ Dφ
    hAfreq hWwin hBφ hDφ] with L hL
  dsimp only
  intro B C J _ _ _ N e tierB tierC t small slot perm pattern rep primes hprimes μ ν
    p _ hinjp g Dq reg active sreg other greg f outside childBound pivotBound R r _ V hfreq
    X lo hi hlo hhi φ G Jleft Jright diagonal E U u v a b center wgt hwgt
    hμ hν hμmass hνmass hE hU hbound hsize hB htier hV hf hg hgnorm hout hR
    hprecision hrp hspecLarge hVA hwindow hpupper hφ hlip hφout hcenter huv hv hvcenter
    ha hab hb hRegEq hdata
  let m := spectatorBulkCount k L
  let T := movingPatternFinBulkData e n m t (fun _ => small) slot perm pattern
  let Pi := fun x => movingPatternInternalPrimes e (fun q : primes => (q : ℕ)) x
  let haar := movingPatternHaarProduct e (fun q : primes => (q : ℕ)) (fun q => hprimes _ q.property)
    n t (fun _ => small) (movingPatternBulkLeaves n m slot perm) pattern
  let actual := movingOriginalPatternMatchedObservable e t small slot perm pattern primes hprimes
    p g Dq reg active sreg other greg f outside childBound pivotBound ψ X lo hi φ G
    Jleft Jright diagonal u v a b center
  let integral := fun x => ∫ z in Set.Ioc u v, ∫ y in Set.Ioc a b,
    ((giantOuterWeight φ Jleft Jright diagonal (Real.exp z) (Real.exp y) *
      (inactiveRegularDensity (fun q : primes => (q : ℕ)) reg active x : ℂ)) *
      movingPatternPrimeObservable e t (fun _ => small) slot perm pattern
        primes hprimes childBound pivotBound hfreq (fun _ {_} _ => f)
        (fun _ {_} _ _ _ _ => 1) outside R r p g (fun i _ => Dq i) input
        (giantProgressionCutoff L) y ψ X lo hi hlo hhi φ G (Real.exp z) (Real.exp y) x) *
        (Real.exp (z - center) : ℂ) / (y : ℂ)
  let ε := Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) +
    Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L))
  have hcompare (x : Fin (N + 1) → primes)
      (hx : movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern (fun _ => 1) x ≠ 0) :
      ‖actual x - integral x * haar x‖ ≤ ε := by
    by_cases hgood : ∀ b, movingRegularOutsidePairwise (fun i => (x i : ℕ)) outside (T b)
    ·
      obtain ⟨hdisjoint, hlarge, hsmallR, hrcop, hres, hcop, hfull, hpageReg, hpage,
        hreg, hsreg, hother, hgreg, henergy⟩ := hdata x hx hgood
      have hprime (i) : (x i : ℕ).Prime := hprimes _ (x i).property
      let : ∀ j, Fact (x (reg j) : ℕ).Prime := fun j => ⟨hprime _⟩
      have hPi := movingPatternInternalPrimes_prime e (fun q : primes => (q : ℕ))
        (fun q => hprimes _ q.property) x
      let : ∀ q : Pi x, Fact q.val.Prime := fun q => ⟨hPi _ q.property⟩
      have hnz (z) : movingArithmeticModuli r p (Pi x) Finset.univ z ≠ 0 :=
        movingArithmeticModuli_ne_zero r p (Pi x) Finset.univ (NeZero.ne r) hPi
          (fun i _ => (Fact.out : (p i).Prime)) z
      let : ∀ z, NeZero (movingArithmeticModuli r p (Pi x) Finset.univ z) := fun z => ⟨hnz z⟩
      let : NeZero (∏ z, movingArithmeticModuli r p (Pi x) Finset.univ z) :=
        ⟨Finset.prod_ne_zero_iff.mpr (fun z _ => hnz z)⟩
      have hsep (i : Fin m) (j : Fin (N + 1)) : (x j : ℕ) ≠ p i := by
        intro heq
        apply hres i j
        rw [heq]
        exact ZMod.natCast_self (p i)
      have hc := movingPattern_prime_moduli_coprime e (fun q : primes => (q : ℕ))
        (fun q => hprimes _ q.property) x r p (fun i => (Fact.out : (p i).Prime))
        hinjp hrcop hrp hsep
      have hinj := movingPattern_nonzero_internal_injective e μ ν (fun q : primes => (q : ℕ))
        Subtype.val_injective pattern (fun _ => 1) x hx
      have hqs (i : Fin m) : (∏ j, (x (reg j) : ℕ)).Coprime (p i) := by
        apply Nat.coprime_prod_left_iff.mpr
        intro j _
        exact (Nat.coprime_primes (hprime _) (Fact.out : (p i).Prime)).mpr (hsep i _)
      have hh := hL B C J N e tierB tierC t small slot perm pattern primes hprimes x p g Dq
        (fun j => (x (reg j) : ℕ)) active sreg (fun j => (other x j : ZMod (x (reg j) : ℕ)))
        (fun j => greg (x (reg j) : ℕ)) f outside childBound pivotBound R r (Pi x) hfreq V
        X lo hi hlo hhi φ G Jleft Jright diagonal hB htier hdisjoint hV hlarge hf hg hgnorm
        hout hR hprecision hsmallR hres hspecLarge rfl hinj hc (hRegEq x) hcop hfull hpageReg hpage
        hgood hreg hqs hsreg hother hgreg henergy hVA hwindow hpupper hφ hlip hφout
        u v a b center hcenter huv hv hvcenter ha hab hb
      exact hh
    · have ha0 (XL XR : ℕ) : movingOriginalSupportedOuterPair p (fun i => (x i : ℕ)) outside
          childBound pivotBound (fun _ {_} _ => f) (fun _ {_} _ _ _ _ => 1) g
          (fun _ => Dq) Finset.univ ψ X lo hi φ G Jleft Jright diagonal T t XL XR = 0 :=
        movingOriginalSupportedOuterPair_zero_of_not_regular p _ outside childBound pivotBound
          _ _ g _ Finset.univ ψ X lo hi φ G Jleft Jright diagonal T t hgood XL XR
      have hraw (z y : ℝ) : movingPatternPrimeObservable e t (fun _ => small) slot perm
          pattern primes hprimes childBound pivotBound hfreq (fun _ {_} _ => f)
          (fun _ {_} _ _ _ _ => 1) outside R r p g (fun i _ => Dq i) input
          (giantProgressionCutoff L) y ψ X lo hi hlo hhi φ G (Real.exp z) (Real.exp y) x = 0 := by
        change _ * (movingFrequencyPageAverage (fun i => (x i : ℕ)) outside
          (fun _ {_} _ => f) (fun _ {_} _ _ _ _ => 1) T _ R r input
          (giantProgressionCutoff L) y * _) = 0
        rw [movingFrequencyPageAverage_zero_of_not_regular _ outside _ _ T _ R r input
          (giantProgressionCutoff L) y hgood, zero_mul, mul_zero]
      dsimp only [T, m] at ha0
      have hactual : actual x = 0 := by
        simp only [actual, movingOriginalPatternMatchedObservable, ha0, zero_mul,
          complexIntegerInterval, complexPrimeInterval, ite_self, Finset.sum_const_zero]
      have hideal : integral x = 0 := by
        simp only [integral, hraw, mul_zero, zero_mul, zero_div, integral_zero]
      rw [hactual, hideal, zero_mul, sub_self, norm_zero]
      dsimp only [ε]
      positivity
  have hcompareW (x : Fin (N + 1) → primes)
      (hx : movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern (fun _ => 1) x ≠ 0) :
      ‖wgt x * actual x - wgt x * (integral x * haar x)‖ ≤ ε := by
    rw [← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hwgt x) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hcompare x hx)
  have hbnd := movingPattern_comparison_norm e μ ν (fun q : primes => (q : ℕ)) pattern rep
    E U ε hE hU (by dsimp only [ε]; positivity) (fun q => hprimes _ q.property)
    hμ hν hμmass hνmass hbound hsize (fun x => wgt x * actual x) (fun x => wgt x * (integral x * haar x)) hcompareW
  have he : (∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern
      (fun x => wgt x * (integral x * haar x)) x) =
      ∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern (fun x => wgt x * integral x) x * haar x := by
    apply Finset.sum_congr rfl
    intro x _
    conv_lhs => rw [movingOriginalPatternWeight_eq_coefficient_mul]
    conv_rhs => rw [movingOriginalPatternWeight_eq_coefficient_mul]
    ring
  simpa only [he] using hbnd

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternSeparatedConditions.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators


theorem movingPattern_separated_giant_conditions (input : PublishedProgressionInput)
    (n r₀ k : ℕ) (Cfreq : ℝ) (hCfreq : 0 ≤ Cfreq) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C] (N : ℕ)
        (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ)
        (tier : A → ℕ) (tierB : B → ℕ)
        (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
        (pattern : Bool × MovingSampleIndex n → C)
        (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
        (S : Finset ℤ) (V : ℕ) (t : FrequencyTree (S × S) n)
        (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
        (p : Fin m → ℕ) (lo cutoff : ℕ) (E : ℝ),
      let R := frequencyModelBase S n t
      let Pi := fun x => movingPatternInternalPrimes e prime x
      let M := fun x => ∏ b, movingArithmeticModuli (R ^ (n - 1 + 2)) p (Pi x) Finset.univ b
      let Reg := fun x => MovingSlotReversal.naturalProduct (fun i => prime (x i))
        (movingPatternRegularSlots e n m small slot)
      Function.Injective prime → (∀ a, (prime a).Prime) →
      (∀ j a, 0 ≤ μ j a) → (∀ j a, 0 ≤ ν j a) →
      (∀ j a, (prime a : ℝ) * μ j a ≤ E) →
      (∀ j, j < n → ∀ a, μ j a ≠ 0 → tier a = j) →
      (∀ j a, ν j a ≠ 0 → tier a = tierB j) → (∀ b, n ≤ tierB b) →
      (∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ V) → (V : ℝ) ≤ Real.exp (Cfreq * m) →
      V ≤ lo → V < cutoff → cutoff ≤ lo →
      (∀ j a, μ j a ≠ 0 → lo < prime a) →
      (∀ j a, ν j a ≠ 0 → lo < prime a) →
      (∀ a, (prime a : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      (∀ i, (p i).Prime ∧ cutoff ≤ p i ∧ p i ≤ lo ∧
        (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      MovingLeafLengthLE n small r₀ →
      (∀ z, selectedPageZero input (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q →
        ∀ j a, μ j a ≠ 0 → prime a ≠ q) →
      (∀ z, selectedPageZero input (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ i, p i ≠ q) →
      (∀ z, selectedPageZero input (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q →
        ∀ j a, ν j a ≠ 0 → prime a ≠ q) →
      ∀ x : Fin (N + 1) → A,
      movingOriginalPatternWeight e μ ν prime n pattern (fun _ => 1) x ≠ 0 →
      (∀ i j, (Sum.elim tierB (fun c => movingSampleTier (rep c).val.2)) (e i) ≠
        (Sum.elim tierB (fun c => movingSampleTier (rep c).val.2)) (e j) →
          prime (x i) ≠ prime (x j)) ∧
      (∀ i, V < prime (x i)) ∧
      (∀ i, IsCoprime (prime (x i) : ℤ) (R : ℤ)) ∧
      (∀ i, (R ^ (n - 1 + 2)).Coprime (prime (x i))) ∧
      (∀ i j, (prime (x j) : ZMod (p i)) ≠ 0) ∧
      Reg x * M x ≤ giantProgressionCutoff L ∧
      (Reg x).Coprime (M x) ∧
      pageAtModulus (Reg x * M x) (selectedPageZero input (giantProgressionCutoff L)) =
        pageAtModulus (M x) (selectedPageZero input (giantProgressionCutoff L)) ∧
      pageAtModulus (M x) (selectedPageZero input (giantProgressionCutoff L)) =
        pageAtModulus (R ^ (n - 1 + 2)) (selectedPageZero input (giantProgressionCutoff L)) ∧
      Real.log (M x : ℝ) ≤ Real.exp ((12 / 1000 : ℝ) * L) := by
  filter_upwards [movingPattern_giant_conditions input n r₀ k Cfreq hCfreq,
    movingPattern_actual_separated_modulus_range n r₀ k Cfreq hCfreq]
    with L hbase hmod
  dsimp only
  intro A B C _ _ _ N e prime tier tierB μ ν pattern rep S V t small slot p lo cutoff E
    hinj hprime hμ hν hbound hμtier hνtier hB hS hV hVlo hVcut hcutlo hμlo hνlo hupper
    hp hsmall hdeleteμ hdeletep hdeleteν x hx
  have hb := hbase A B C N e prime tier tierB μ ν pattern rep S V t small slot p lo cutoff E
    hinj hprime hμ hν hbound hμtier hνtier hB hS hV hVlo hVcut hcutlo hμlo hνlo hupper
    hp hsmall hdeleteμ hdeletep x hx
  dsimp only at hb
  rcases hb with ⟨hsep, hsize, hcop, hrcop, hres, _, hpage, hlog, _⟩
  let Pi := movingPatternInternalPrimes e prime x
  have hprior := movingPattern_nonzero_prior e μ ν prime pattern rep E hprime hμ hν hbound
    (fun _ => 1) x hx
  have hlarge := movingPattern_prior_lower e μ ν prime pattern rep lo hμlo hνlo x hprior
  have hcross := (movingPattern_prior_prime_separation e μ ν pattern rep tier tierB prime hinj
    hμtier hνtier hB x hprior).2
  have hspec (i j) : prime (x j) ≠ p i := by
    intro he
    have hh := (hp i).2.2.1.trans_lt (hlarge j)
    omega
  have hregcop := movingPattern_regular_arithmetic_coprime e prime hprime x
    (frequencyModelBase S n t ^ (n - 1 + 2)) p (fun i => (hp i).1)
    small slot hrcop hcross hspec
  have hdelete (z : PrimitiveRealZero)
      (hz : selectedPageZero input (giantProgressionCutoff L) = some z)
      (q : ℕ) (hq : deletedConductorPrime z.modulus cutoff = some q) :
      ∀ i, prime (x i) ≠ q := by
    intro i
    have hi := Finset.prod_ne_zero_iff.mp hprior i (Finset.mem_univ i)
    cases he : e i with
    | inl b =>
      have hνi : ν b (x i) ≠ 0 := by simpa only [he, Sum.elim_inl] using hi
      exact hdeleteν z hz q hq b (x i) hνi
    | inr c =>
      have hμi : μ (movingSampleTier (rep c).val.2) (x i) ≠ 0 := by
        simpa only [he, Sum.elim_inr] using hi
      exact hdeleteμ z hz q hq _ _ hμi
  have hregpage := movingPattern_regular_page_projection e prime hprime x p
    (fun i => (hp i).1) small slot S V cutoff t hS hVcut
    (fun i => hcutlo.trans (hlarge i).le) (selectedPageZero input (giantProgressionCutoff L))
    hdelete hdeletep
  have hPi : ∀ q ∈ Pi, q.Prime ∧ (q : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L)) := by
    intro q hq
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨hprime _, hupper _⟩
  have hcard : Pi.card ≤ 4 * n * 2 ^ n := by
    calc
      Pi.card ≤ (Finset.univ : Finset C).card := Finset.card_image_le
      _ = Fintype.card C := Finset.card_univ
      _ ≤ 4 * n * 2 ^ n := movingPattern_class_card_le n pattern rep
  have hfull := hmod B C N e small slot (fun i => prime (x i)) S V t p Pi hsmall
    (fun i => hupper _) hS hV hcard hPi (fun i => ⟨(hp i).1, (hp i).2.2.2⟩)
  exact ⟨hsep, hsize, hcop, hrcop, hres, hfull, hregcop, hregpage, hpage, hlog⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternDiagonalConditions.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem movingPattern_diagonal_conditions (input : PublishedProgressionInput)
    (n r₀ k : ℕ) (Cfreq : ℝ) (hCfreq : 0 ≤ Cfreq) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C] (N : ℕ)
        (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
        (tier : A → ℕ) (tierB : B → ℕ)
        (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
        (pattern : Bool × MovingSampleIndex n → C)
        (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
        (S : Finset ℤ) (V : ℕ) (t : FrequencyTree (S × S) n)
        (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
        (p : Fin m → ℕ) (lo cutoff : ℕ) (E : ℝ)
        (sreg : ℤ) (sets : ∀ q : ℕ, Finset (ZMod q)),
      let R := frequencyModelBase S n t
      let Pi := fun x => movingPatternInternalPrimes e prime x
      let M := fun x => ∏ b, movingArithmeticModuli (R ^ (n - 1 + 2)) p (Pi x) Finset.univ b
      let Reg := fun x => MovingSlotReversal.naturalProduct (fun i => prime (x i))
        (movingPatternRegularSlots e n m small slot)
      Function.Injective prime →
      (∀ j a, 0 ≤ μ j a) → (∀ j a, 0 ≤ ν j a) →
      (∀ j a, (prime a : ℝ) * μ j a ≤ E) →
      (∀ j, j < n → ∀ a, μ j a ≠ 0 → tier a = j) →
      (∀ j a, ν j a ≠ 0 → tier a = tierB j) → (∀ b, n ≤ tierB b) →
      (∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ V) → (V : ℝ) ≤ Real.exp (Cfreq * m) →
      V ≤ lo → V < cutoff → cutoff ≤ lo →
      (∀ j a, μ j a ≠ 0 → lo < prime a) →
      (∀ j a, ν j a ≠ 0 → lo < prime a) →
      (∀ a, (prime a : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      (∀ i, (p i).Prime ∧ cutoff ≤ p i ∧ p i ≤ lo ∧
        (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      MovingLeafLengthLE n small r₀ →
      (∀ z, selectedPageZero input (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q →
        ∀ j a, μ j a ≠ 0 → prime a ≠ q) →
      (∀ z, selectedPageZero input (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ i, p i ≠ q) →
      (∀ z, selectedPageZero input (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q →
        ∀ j a, ν j a ≠ 0 → prime a ≠ q) →
      sreg ≠ 0 → sreg.natAbs ≤ V →
      (∀ q, q.Prime → (sets q).Nonempty ∧ (sets q).card < q) →
      ∀ x : Fin (N + 1) → A,
      movingOriginalPatternWeight e μ ν prime n pattern (fun _ => 1) x ≠ 0 →
      let t₀ := fun b => frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t)
      let slots := movingPatternRegularSlots e n m small slot
      let T := movingPatternFinBulkData e n m t₀ (fun _ => small) slot (Equiv.refl _) pattern
      ∀ (outside : List ℕ),
      (∀ b, movingRegularOutsidePairwise (fun i => prime (x i)) outside (T b)) →
      let : ∀ j : Fin slots.length, Fact (prime (x (slots.get j))).Prime :=
        fun _ => ⟨hprime _⟩
      (∀ i j, (Sum.elim tierB (fun c => movingSampleTier (rep c).val.2)) (e i) ≠
        (Sum.elim tierB (fun c => movingSampleTier (rep c).val.2)) (e j) →
          prime (x i) ≠ prime (x j)) ∧
      (∀ i, V < prime (x i)) ∧
      (∀ i, IsCoprime (prime (x i) : ℤ) (R : ℤ)) ∧
      (∀ i, (R ^ (n - 1 + 2)).Coprime (prime (x i))) ∧
      (∀ i j, (prime (x j) : ZMod (p i)) ≠ 0) ∧
      (Reg x).Coprime (M x) ∧ Reg x * M x ≤ giantProgressionCutoff L ∧
      pageAtModulus (Reg x * M x) (selectedPageZero input (giantProgressionCutoff L)) =
        pageAtModulus (M x) (selectedPageZero input (giantProgressionCutoff L)) ∧
      pageAtModulus (M x) (selectedPageZero input (giantProgressionCutoff L)) =
        pageAtModulus (R ^ (n - 1 + 2)) (selectedPageZero input (giantProgressionCutoff L)) ∧
      Pairwise (fun i j : Fin slots.length =>
        (prime (x (slots.get i))).Coprime (prime (x (slots.get j)))) ∧
      (∀ i : Fin slots.length, (sreg : ZMod (prime (x (slots.get i)))) ≠ 0) ∧
      (∀ i : Fin slots.length,
        (movingRegularOther (fun j => prime (x j)) outside slots i :
          ZMod (prime (x (slots.get i)))) ≠ 0) ∧
      (∀ i : Fin slots.length, normalizedResidueFamily sets (prime (x (slots.get i))) 0 = 0) ∧
      (∀ i : Fin slots.length,
        (∑ z : ZMod (prime (x (slots.get i))),
          ‖normalizedResidueFamily sets (prime (x (slots.get i))) z‖ ^ 2) =
          prime (x (slots.get i))) := by
  filter_upwards [movingPattern_separated_giant_conditions input n r₀ k Cfreq hCfreq]
    with L hbase
  dsimp only
  intro A B C _ _ _ N e prime hprime tier tierB μ ν pattern rep S V t small slot p lo cutoff E
    sreg sets hinj hμ hν hbound hμtier hνtier hB hS hV hVlo hVcut hcutlo hμlo hνlo
    hupper hp hsmall hdeleteμ hdeletep hdeleteν hsreg hsregV hsets x hx outside hgood
  have hb := hbase A B C N e prime tier tierB μ ν pattern rep S V t small slot p lo cutoff E
    hinj hprime hμ hν hbound hμtier hνtier hB hS hV hVlo hVcut hcutlo hμlo hνlo hupper
    hp hsmall hdeleteμ hdeletep hdeleteν x hx
  dsimp only at hb
  rcases hb with ⟨hsep, hlarge, hcop, hrcop, hres, hfull, hregcop, hpageReg, hpage, _⟩
  let t₀ := fun b => frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t)
  let slots := movingPatternRegularSlots e n (spectatorBulkCount k L) small slot
  let : ∀ j : Fin slots.length, Fact (prime (x (slots.get j))).Prime := fun _ => ⟨hprime _⟩
  refine ⟨hsep, hlarge, hcop, hrcop, hres, hregcop, hfull, hpageReg, hpage, ?_, ?_, ?_, ?_, ?_⟩
  · exact movingPattern_regular_pairwise e t₀ small slot pattern (fun i => prime (x i))
      outside false (hgood false)
  · exact movingPattern_regular_frequency_unit (fun i => prime (x i)) (fun _ => hprime _)
      slots V hlarge sreg hsreg hsregV
  · exact movingPattern_regular_other_unit e t₀ small slot pattern (fun i => prime (x i))
      (fun _ => hprime _) outside false (hgood false)
  · intro i
    exact normalizedResidueFamily_zero sets _
  · intro i
    exact normalizedResidueFamily_energy sets _ (hsets _ (hprime _)).1 (hsets _ (hprime _)).2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRestoredPrimeLaws.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def movingRestoredPrimeSets (n r m : ℕ) (Qμ : Finset ℕ)
    (Qν : MovingRegularSlot n r m → Finset ℕ) : MovingRegularSlot n (4 + r) m → Finset ℕ :=
  fun i => Sum.elim (fun _ => Qμ) Qν ((movingReverseTemplate n r m).symm i)

noncomputable def movingRestoredTiers (n r m : ℕ)
    (tier : MovingRegularSlot n r m → ℕ) : MovingRegularSlot n (4 + r) m → ℕ :=
  fun i => Sum.elim (fun _ => n) tier ((movingReverseTemplate n r m).symm i)

@[simp] theorem movingRestoredPrimeSets_compensation (n r m : ℕ) (Qμ : Finset ℕ)
    (Qν : MovingRegularSlot n r m → Finset ℕ) (i : TreeLeafIndex n × Fin 4) :
    movingRestoredPrimeSets n r m Qμ Qν (movingReverseTemplate n r m (.inl i)) = Qμ := by
  simp only [movingRestoredPrimeSets, Equiv.symm_apply_apply, Sum.elim_inl]

@[simp] theorem movingRestoredPrimeSets_surviving (n r m : ℕ) (Qμ : Finset ℕ)
    (Qν : MovingRegularSlot n r m → Finset ℕ) (i : MovingRegularSlot n r m) :
    movingRestoredPrimeSets n r m Qμ Qν (movingReverseTemplate n r m (.inr i)) = Qν i := by
  simp only [movingRestoredPrimeSets, Equiv.symm_apply_apply, Sum.elim_inr]

@[simp] theorem movingRestoredPrimeSets_bulk (n r m : ℕ) (Qμ : Finset ℕ)
    (Qν : MovingRegularSlot n r m → Finset ℕ) (i : TreeLeafIndex n × Fin m) :
    movingRestoredPrimeSets n r m Qμ Qν (movingTemplateBulk n (4 + r) m i) =
      Qν (movingTemplateBulk n r m i) := by
  rw [← movingReverseTemplate_bulk, movingRestoredPrimeSets_surviving]

theorem movingRestoredPrimeSets_prior (P : Finset ℕ) (n r m : ℕ) (Qμ : Finset ℕ)
    (Qν : MovingRegularSlot n r m → Finset ℕ) :
    (fun i => primeSubsetPrior P (movingRestoredPrimeSets n r m Qμ Qν i)) =
      movingTemplateRestoredPrior n r m (primeSubsetPrior P Qμ) (fun i => primeSubsetPrior P (Qν i)) := by
  funext i a
  unfold movingTemplateRestoredPrior movingRestoredPrimeSets
  cases (movingReverseTemplate n r m).symm i <;> rfl

theorem movingRestoredTiers_lower (n r m : ℕ) (tier : MovingRegularSlot n r m → ℕ)
    (h : ∀ i, n ≤ tier i) : ∀ i, n ≤ movingRestoredTiers n r m tier i := by
  intro i
  unfold movingRestoredTiers
  cases (movingReverseTemplate n r m).symm i with
  | inl _ => exact le_rfl
  | inr j => exact h j

theorem movingRestoredPrimeSets_tier (P : Finset ℕ) (n r m : ℕ) (Qμ : Finset ℕ)
    (Qν : MovingRegularSlot n r m → Finset ℕ)
    (tier : MovingRegularSlot n r m → ℕ) (t : P → ℕ)
    (hμ : ∀ q : P, (q : ℕ) ∈ Qμ → t q = n)
    (hν : ∀ i (q : P), (q : ℕ) ∈ Qν i → t q = tier i) :
    ∀ i (q : P), (q : ℕ) ∈ movingRestoredPrimeSets n r m Qμ Qν i →
      t q = movingRestoredTiers n r m tier i := by
  intro i q
  unfold movingRestoredPrimeSets movingRestoredTiers
  cases (movingReverseTemplate n r m).symm i with
  | inl _ => exact hμ q
  | inr j => exact hν j q

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRestoredTierSeparation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

@[simp] theorem movingRestoredTiers_compensation (n r m : ℕ)
    (tier : MovingRegularSlot n r m → ℕ) (i : TreeLeafIndex n × Fin 4) :
    movingRestoredTiers n r m tier (movingReverseTemplate n r m (.inl i)) = n := by
  simp only [movingRestoredTiers, Equiv.symm_apply_apply, Sum.elim_inl]

@[simp] theorem movingRestoredTiers_surviving (n r m : ℕ)
    (tier : MovingRegularSlot n r m → ℕ) (i : MovingRegularSlot n r m) :
    movingRestoredTiers n r m tier (movingReverseTemplate n r m (.inr i)) = tier i := by
  simp only [movingRestoredTiers, Equiv.symm_apply_apply, Sum.elim_inr]

theorem movingRestoredTiers_small (n r m k : ℕ) (hn : n ≠ k)
    (tier : MovingRegularSlot n r m → ℕ)
    (h : ∀ j : TreeLeafIndex n × Fin r, tier (j.1, .inl j.2) ≠ k) :
    ∀ j : TreeLeafIndex n × Fin (4 + r),
      movingRestoredTiers n r m tier (j.1, .inl j.2) ≠ k := by
  rintro ⟨j, i⟩
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · change movingRestoredTiers n r m tier
      (movingReverseTemplate n r m (.inl (j, a))) ≠ k
    simpa only [movingRestoredTiers_compensation] using hn
  · change movingRestoredTiers n r m tier
      (movingReverseTemplate n r m (.inr (j, .inl b))) ≠ k
    simpa only [movingRestoredTiers_surviving] using h (j, b)

theorem movingRestoredTiers_bulk (n r m k : ℕ)
    (tier : MovingRegularSlot n r m → ℕ)
    (h : ∀ j, tier (movingTemplateBulk n r m j) = k) :
    ∀ j, movingRestoredTiers n r m tier (movingTemplateBulk n (4 + r) m j) = k := by
  intro j
  rw [← movingReverseTemplate_bulk, movingRestoredTiers_surviving]
  exact h j

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingLeafPermutation.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingLocalSupport_leaf_perm {A : Type*} (value : A → ℕ)
    (outside : List ℕ) (L R : List A) (h : L.Perm R) (s : ℤ) (XL XR : ℕ) :
    movingLocalSupport value outside ⟨0, .leaf s L, XL, XR⟩ ↔
      movingLocalSupport value outside ⟨0, .leaf s R, XL, XR⟩ := by
  have hp : MovingSlotReversal.naturalProduct value L =
      MovingSlotReversal.naturalProduct value R := (h.map value).prod_eq
  have hpair := (((h.map value).cons XR).cons XL).append_right outside
  have he : (XL :: XR :: L.map value ++ outside).Pairwise Nat.Coprime ↔
      (XL :: XR :: R.map value ++ outside).Pairwise Nat.Coprime :=
    hpair.pairwise_iff (fun h => h.symm)
  simp only [movingLocalSupport, MovingSlotData.currentSlots, MovingSlotData.regularSlots,
    movingLocalGiantUnits, MovingSlotData.frequencyProduct, List.cons_append, hp]
  exact and_congr_left (fun _ => by simpa only [List.cons_append] using he)

theorem movingOriginalLeaf_constant_leaf_perm {A I : Type*} (value : A → ℕ)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (L R : List A) (h : L.Perm R) (s : ℤ) (XL XR : ℕ) :
    movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi ⟨0, .leaf s L, XL, XR⟩ s =
    movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi ⟨0, .leaf s R, XL, XR⟩ s := by
  have hp : MovingSlotReversal.naturalProduct value L =
      MovingSlotReversal.naturalProduct value R := (h.map value).prod_eq
  simp only [movingOriginalLeaf, movingWindowLeaf, movingDataLeaf, movingFourierLeaf,
    movingSlotModulus, spectatorHistoryLeaf, hp]
  rfl

theorem movingFrequencyCoefficient_zero_small_perm {A I : Type} [Fintype A]
    (value : A → ℕ) (outside : List ℕ) (μ : ℕ → A → ℝ)
    (childBound pivotBound V : ℕ → ℕ)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (L R bulk : List A) (h : L.Perm R) (s : ℤ) (XL XR : ℕ) :
    movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G 0 s L bulk XL XR =
    movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G 0 s R bulk XL XR := by
  rw [movingFrequencyCoefficient_levelZero, movingFrequencyCoefficient_levelZero]
  unfold movingGuardedLeaf
  rw [movingLocalSupport_leaf_perm value outside (L ++ bulk) (R ++ bulk) (h.append_right bulk)]
  rw [movingOriginalLeaf_constant_leaf_perm value q f g Dq S ψ X lo hi
    (L ++ bulk) (R ++ bulk) (h.append_right bulk)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternMatchedConditions.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem movingPattern_matched_conditions (input : PublishedProgressionInput)
    (n r₀ k : ℕ) (Cfreq : ℝ) (hCfreq : 0 ≤ Cfreq) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C] (N : ℕ)
        (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
        (tier : A → ℕ) (tierB : B → ℕ)
        (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
        (pattern : Bool × MovingSampleIndex n → C)
        (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
        (S : Finset ℤ) (V : ℕ) (t : FrequencyTree (S × S) n)
        (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
        (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
        (p : Fin m → ℕ) (lo cutoff : ℕ) (E : ℝ)
        (sreg : ℤ) (sets : ∀ q : ℕ, Finset (ZMod q)),
      let R := frequencyModelBase S n t
      let Pi := fun x => movingPatternInternalPrimes e prime x
      let M := fun x => ∏ b, movingArithmeticModuli (R ^ (n - 1 + 2)) p (Pi x) Finset.univ b
      let Reg := fun x => MovingSlotReversal.naturalProduct (fun i => prime (x i))
        (movingPatternRegularSlots e n m small slot)
      Function.Injective prime →
      (∀ j a, 0 ≤ μ j a) → (∀ j a, 0 ≤ ν j a) →
      (∀ j a, (prime a : ℝ) * μ j a ≤ E) →
      (∀ j, j < n → ∀ a, μ j a ≠ 0 → tier a = j) →
      (∀ j a, ν j a ≠ 0 → tier a = tierB j) → (∀ b, n ≤ tierB b) →
      (∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ V) → (V : ℝ) ≤ Real.exp (Cfreq * m) →
      V ≤ lo → V < cutoff → cutoff ≤ lo →
      (∀ j a, μ j a ≠ 0 → lo < prime a) →
      (∀ j a, ν j a ≠ 0 → lo < prime a) →
      (∀ a, (prime a : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      (∀ i, (p i).Prime ∧ cutoff ≤ p i ∧ p i ≤ lo ∧
        (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      MovingLeafLengthLE n small r₀ →
      (∀ z, selectedPageZero input (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q →
        ∀ j a, μ j a ≠ 0 → prime a ≠ q) →
      (∀ z, selectedPageZero input (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ i, p i ≠ q) →
      (∀ z, selectedPageZero input (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q →
        ∀ j a, ν j a ≠ 0 → prime a ≠ q) →
      sreg ≠ 0 → sreg.natAbs ≤ V →
      (∀ q, q.Prime → (sets q).Nonempty ∧ (sets q).card < q) →
      ∀ x : Fin (N + 1) → A,
      movingOriginalPatternWeight e μ ν prime n pattern (fun _ => 1) x ≠ 0 →
      let t₀ := fun b => frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t)
      let slots := movingPatternRegularSlots e n m small slot
      let T := movingPatternFinBulkData e n m t₀ (fun _ => small) slot perm pattern
      ∀ (outside : List ℕ),
      (∀ b, movingRegularOutsidePairwise (fun i => prime (x i)) outside (T b)) →
      let : ∀ j : Fin slots.length, Fact (prime (x (slots.get j))).Prime :=
        fun _ => ⟨hprime _⟩
      (∀ i j, (Sum.elim tierB (fun c => movingSampleTier (rep c).val.2)) (e i) ≠
        (Sum.elim tierB (fun c => movingSampleTier (rep c).val.2)) (e j) →
          prime (x i) ≠ prime (x j)) ∧
      (∀ i, V < prime (x i)) ∧
      (∀ i, IsCoprime (prime (x i) : ℤ) (R : ℤ)) ∧
      (∀ i, (R ^ (n - 1 + 2)).Coprime (prime (x i))) ∧
      (∀ i j, (prime (x j) : ZMod (p i)) ≠ 0) ∧
      (Reg x).Coprime (M x) ∧ Reg x * M x ≤ giantProgressionCutoff L ∧
      pageAtModulus (Reg x * M x) (selectedPageZero input (giantProgressionCutoff L)) =
        pageAtModulus (M x) (selectedPageZero input (giantProgressionCutoff L)) ∧
      pageAtModulus (M x) (selectedPageZero input (giantProgressionCutoff L)) =
        pageAtModulus (R ^ (n - 1 + 2)) (selectedPageZero input (giantProgressionCutoff L)) ∧
      Pairwise (fun i j : Fin slots.length =>
        (prime (x (slots.get i))).Coprime (prime (x (slots.get j)))) ∧
      (∀ i : Fin slots.length, (sreg : ZMod (prime (x (slots.get i)))) ≠ 0) ∧
      (∀ i : Fin slots.length,
        (movingRegularOther (fun j => prime (x j)) outside slots i :
          ZMod (prime (x (slots.get i)))) ≠ 0) ∧
      (∀ i : Fin slots.length, normalizedResidueFamily sets (prime (x (slots.get i))) 0 = 0) ∧
      (∀ i : Fin slots.length,
        (∑ z : ZMod (prime (x (slots.get i))),
          ‖normalizedResidueFamily sets (prime (x (slots.get i))) z‖ ^ 2) =
          prime (x (slots.get i))) := by
  filter_upwards [movingPattern_separated_giant_conditions input n r₀ k Cfreq hCfreq]
    with L hbase
  dsimp only
  intro A B C _ _ _ N e prime hprime tier tierB μ ν pattern rep S V t small slot perm p lo cutoff E
    sreg sets hinj hμ hν hbound hμtier hνtier hB hS hV hVlo hVcut hcutlo hμlo hνlo
    hupper hp hsmall hdeleteμ hdeletep hdeleteν hsreg hsregV hsets x hx outside hgood
  have hb := hbase A B C N e prime tier tierB μ ν pattern rep S V t small slot p lo cutoff E
    hinj hprime hμ hν hbound hμtier hνtier hB hS hV hVlo hVcut hcutlo hμlo hνlo hupper
    hp hsmall hdeleteμ hdeletep hdeleteν x hx
  dsimp only at hb
  rcases hb with ⟨hsep, hlarge, hcop, hrcop, hres, hfull, hregcop, hpageReg, hpage, _⟩
  let t₀ := fun b => frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t)
  let slots := movingPatternRegularSlots e n (spectatorBulkCount k L) small slot
  let : ∀ j : Fin slots.length, Fact (prime (x (slots.get j))).Prime := fun _ => ⟨hprime _⟩
  refine ⟨hsep, hlarge, hcop, hrcop, hres, hregcop, hfull, hpageReg, hpage, ?_, ?_, ?_, ?_, ?_⟩
  · exact movingPattern_regular_pairwise e t₀ small slot pattern (fun i => prime (x i))
      outside false (hgood false)
  · exact movingPattern_regular_frequency_unit (fun i => prime (x i)) (fun _ => hprime _)
      slots V hlarge sreg hsreg hsregV
  · exact movingPattern_regular_other_unit e t₀ small slot pattern (fun i => prime (x i))
      (fun _ => hprime _) outside false (hgood false)
  · intro i
    exact normalizedResidueFamily_zero sets _
  · intro i
    exact normalizedResidueFamily_energy sets _ (hsets _ (hprime _)).1 (hsets _ (hprime _)).2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternWeightedMatchedRanges.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.movingPattern_weighted_matched_prime_ranges
    (input : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (Afreq Wwin Bφ Dφ : ℝ) (hAfreq : 0 ≤ Afreq) (hWwin : 0 ≤ Wwin)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (B C : Type) [Fintype B] [Fintype C] (N : ℕ)
        (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
        (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n)
        (slot : (TreeLeafIndex n × Fin m) ↪ B)
        (perm : Equiv.Perm (TreeLeafIndex n × Fin m)) (pattern : Bool × MovingSampleIndex n → C)
        (_rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
        (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
        (μ : ℕ → primes → ℝ) (ν : B → primes → ℝ)
        (p : Fin m → ℕ) [∀ i, Fact (p i).Prime] (_hinjp : Function.Injective p)
        (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
        (active : Fin (movingPatternRegularSlots e n m small slot).length → Bool)
        (sreg : ℤ) (sets : ∀ q : ℕ, Finset (ZMod q))
        (f : ℤ → ℂ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
        (S : Finset ℤ) (ft : FrequencyTree (S × S) n)
        [NeZero (frequencyModelBase S n ft ^ (n - 1 + 2))] (V : ℕ)
        (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
        (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
        (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright : ℝ) (diagonal : Bool)
        (E U u v a b center : ℝ)
        (wgt : (Fin (N + 1) → primes) → ℂ),
      let reg := (movingPatternRegularSlots e n m small slot).get
      let other := fun (x : Fin (N + 1) → primes) =>
        movingRegularOther (fun i => (x i : ℕ)) outside (movingPatternRegularSlots e n m small slot)
      let greg := normalizedResidueFamily sets
      let R : ℤ := frequencyModelBase S n ft
      let r := frequencyModelBase S n ft ^ (n - 1 + 2)
      (∀ x, ‖wgt x‖ ≤ 1) →
      (∀ j q, 0 ≤ μ j q) → (∀ j q, 0 ≤ ν j q) →
      (∀ j, ∑ q, μ j q = 1) → (∀ j, ∑ q, ν j q = 1) →
      0 ≤ E → 0 ≤ U → (∀ j (q : primes), (q : ℝ) * μ j q ≤ E) →
      (∀ q : primes, (q : ℝ) ≤ U) →
      (∀ b, n ≤ tierB b) → (∀ i, tierC (pattern i) = movingSampleTier i.2) →
      (∀ b, ∀ s ∈ allFrequencyList n (t b), s.natAbs ≤ V) →
      (∀ s, ‖f s‖ ≤ 1) → (∀ i, g i 0 = 0) → (∀ i z, ‖g i z‖ ≤ (p i : ℝ)) →
      (∀ q ∈ outside, ∃ i, p i = q) →
      (V : ℝ) ≤ Real.exp (Afreq * m) → hi - lo ≤ Real.exp (Wwin * m) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      (∀ z, |φ z| ≤ Bφ) → (∀ z w, |φ z - φ w| ≤ Dφ * |z - w|) →
      (∀ z, 1 ≤ |z| → φ z = 0) →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ center → u ≤ v → v ≤ u + 1 → v ≤ center + 1 →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ a → a ≤ b → b ≤ a + 1 →
      t = (fun b => frequencyTreeMap Subtype.val n (frequencyPairProjection S n b ft)) →
      (∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ V) →
      ∀ (tier : primes → ℕ) (lower cutoff : ℕ),
      V ≤ lower → V < cutoff → cutoff ≤ lower →
      (∀ j, j < n → ∀ q, μ j q ≠ 0 → tier q = j) →
      (∀ j q, ν j q ≠ 0 → tier q = tierB j) →
      (∀ j q, μ j q ≠ 0 → lower < (q : ℕ)) →
      (∀ j q, ν j q ≠ 0 → lower < (q : ℕ)) →
      (∀ q : primes, (q : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      (∀ i, cutoff ≤ p i ∧ p i ≤ lower) →
      MovingLeafLengthLE n small r₀ →
      (∀ z, selectedPageZero input (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q →
        ∀ j a, μ j a ≠ 0 → (a : ℕ) ≠ q) →
      (∀ z, selectedPageZero input (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ i, p i ≠ q) →
      (∀ z, selectedPageZero input (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q →
        ∀ j a, ν j a ≠ 0 → (a : ℕ) ≠ q) →
      sreg ≠ 0 → sreg.natAbs ≤ V →
      (∀ q, q.Prime → (sets q).Nonempty ∧ (sets q).card < q) →
      let actual := movingOriginalPatternMatchedObservable e t small slot perm pattern primes hprimes
        p g Dq reg active sreg other greg f outside childBound pivotBound ψ X lo hi φ G
        Jleft Jright diagonal u v a b center
      let integral := fun x => ∫ z in Set.Ioc u v, ∫ y in Set.Ioc a b,
        ((giantOuterWeight φ Jleft Jright diagonal (Real.exp z) (Real.exp y) *
          (inactiveRegularDensity (fun q : primes => (q : ℕ)) reg active x : ℂ)) *
          movingPatternPrimeObservable e t (fun _ => small) slot perm pattern
            primes hprimes childBound pivotBound hfreq (fun _ {_} _ => f)
            (fun _ {_} _ _ _ _ => 1) outside R r p g (fun i _ => Dq i) input
            (giantProgressionCutoff L) y ψ X lo hi hlo hhi φ G (Real.exp z) (Real.exp y) x) *
            (Real.exp (z - center) : ℂ) / (y : ℂ)
      ‖∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern (fun x => wgt x * actual x) x‖ ≤
        (((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)) * U ^ Fintype.card C) *
          (Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) +
            Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L))) +
        ‖∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern (fun x => wgt x * integral x) x *
          movingPatternHaarProduct e (fun q : primes => (q : ℕ)) (fun q => hprimes _ q.property)
            n t (fun _ => small) (movingPatternBulkLeaves n m slot perm) pattern x‖ := by
  filter_upwards [input.movingPattern_weighted_original_matched_norm ψ n r₀ k Afreq Wwin Bφ Dφ
    hAfreq hWwin hBφ hDφ, movingPattern_matched_conditions input n r₀ k Afreq hAfreq]
    with L hnorm hconditions
  dsimp only
  intro B C _ _ N e tierB tierC t small slot perm pattern rep primes hprimes μ ν p _ hinjp
    g Dq active sreg sets f outside childBound pivotBound S ft _ V hfreq
    X lo hi hlo hhi φ G Jleft Jright diagonal E U u v a b center wgt
    hwgt hμ hν hμmass hνmass hE hU hbound hsize hB htier hV hf hg hgnorm hout
    hVA hwindow hpupper hφ hlip hφout hcenter huv hv hvcenter ha hab hb
    ht hS tier lower cutoff hVlo hVcut hcutlo hμtier hνtier hμlo hνlo hupper
    hp hsmall hdeleteμ hdeletep hdeleteν hsreg hsregV hsets
  let m := spectatorBulkCount k L
  let R := frequencyModelBase S n ft
  let r := R ^ (n - 1 + 2)
  let slots := movingPatternRegularSlots e n m small slot
  let reg := slots.get
  let other := fun (x : Fin (N + 1) → primes) => movingRegularOther (fun i => (x i : ℕ)) outside slots
  have hR (b : Bool) :
      (movingPatternFinBulkData e n m t (fun _ => small) slot perm pattern b).frequencyProduct ∣
        (R : ℤ) := by
    simpa only [ht, R] using
      movingPattern_frequencyProduct_dvd e S ft (fun _ => small) slot perm pattern b
  have hrp (i) : r.Coprime (p i) := by
    exact ((prime_coprime_frequencyModelBase S V (p i) n Fact.out
      (hVcut.trans_le (hp i).1) hS ft).pow_right _).symm
  apply hnorm B C (Fin slots.length) N e tierB tierC t small slot perm pattern rep primes hprimes μ ν
    p hinjp g Dq reg active sreg other (normalizedResidueFamily sets) f outside
    childBound pivotBound (R : ℤ) r V hfreq X lo hi hlo hhi φ G Jleft Jright diagonal
    E U u v a b center wgt hwgt hμ hν hμmass hνmass hE hU hbound hsize hB htier hV hf hg hgnorm hout
    hR (frequencyModelModulus_precision R n) hrp (fun i => hVcut.trans_le (hp i).1)
    hVA hwindow hpupper hφ hlip hφout hcenter huv hv hvcenter ha hab hb
  · intro x
    exact naturalProduct_eq_finprod (fun i => (x i : ℕ)) slots
  · intro x hx hgood
    have hh := hconditions primes B C N e (fun q : primes => (q : ℕ))
      (fun q => hprimes _ q.property) tier tierB μ ν pattern rep S V ft small slot perm p lower cutoff E
      sreg sets Subtype.val_injective hμ hν hbound hμtier hνtier hB hS hVA hVlo hVcut hcutlo
      hμlo hνlo hupper (fun i => ⟨Fact.out, (hp i).1, (hp i).2, hpupper i⟩) hsmall
      hdeleteμ hdeletep hdeleteν hsreg hsregV hsets x hx outside
    have hteq : tierC = fun c => movingSampleTier (rep c).val.2 := by
      funext c
      have hh := htier (rep c).val
      simpa only [(rep c).property] using hh
    simpa only [← ht, ← hteq] using hh (by simpa only [← ht] using hgood)

end Ostmann

end OAI

end
