import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTemplate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogPrimeObservableCost
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkWeightedErrorRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternHalfLogGoodIdealIntegral
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternWeightedMatchedRanges
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.IntervalArithmeticStep
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPrimeHaarError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOccurrenceRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseIntegerExpansion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternMixedPrimeSelectedNormRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCoordinatePrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailPairDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FrequencyBulkSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogIntegrand
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedAverages
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRestoredEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterSlices
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedBulkCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetCutConjugations
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingCutoffReserve

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternOriginalDiagonalNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.movingPattern_original_diagonal_norm
    (input : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (Afreq Wwin Bφ Dφ : ℝ) (hAfreq : 0 ≤ Afreq) (hWwin : 0 ≤ Wwin)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (B C J : Type) [Fintype B] [Fintype C] [Fintype J] (N : ℕ)
        (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
        (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n)
        (slot : (TreeLeafIndex n × Fin m) ↪ B) (pattern : Bool × MovingSampleIndex n → C)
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
        (E U u v a b center : ℝ),
      let : ∀ q : primes, Fact (q : ℕ).Prime := fun q => ⟨hprimes _ q.property⟩
      let T := movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern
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
      let actual := movingOriginalPatternDiagonalObservable e t small slot pattern primes hprimes
        p g Dq reg active sreg other greg f outside childBound pivotBound ψ X lo hi φ G
        Jleft Jright diagonal u v a b center
      let integral := fun x => ∫ z in Set.Ioc u v, ∫ y in Set.Ioc a b,
        ((giantOuterWeight φ Jleft Jright diagonal (Real.exp z) (Real.exp y) *
          (inactiveRegularDensity (fun q : primes => (q : ℕ)) reg active x : ℂ)) *
          movingPatternPrimeObservable e t (fun _ => small) slot (Equiv.refl _) pattern
            primes hprimes childBound pivotBound hfreq (fun _ {_} _ => f)
            (fun _ {_} _ _ _ _ => 1) outside R r p g (fun i _ => Dq i) input
            (giantProgressionCutoff L) y ψ X lo hi hlo hhi φ G (Real.exp z) (Real.exp y) x) *
            (Real.exp (z - center) : ℂ) / (y : ℂ)
      ‖∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern actual x‖ ≤
        (((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)) * U ^ Fintype.card C) *
          (Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) +
            Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L))) +
        ‖∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern integral x *
          movingPatternHaarProduct e (fun q : primes => (q : ℕ)) (fun q => hprimes _ q.property)
            n t (fun _ => small) (movingPatternBulkLeaves n m slot (Equiv.refl _)) pattern x‖ := by
  filter_upwards [input.moving_pattern_diagonal_haar_rate ψ n r₀ k Afreq Wwin Bφ Dφ
    hAfreq hWwin hBφ hDφ] with L hL
  dsimp only
  intro B C J _ _ _ N e tierB tierC t small slot pattern rep primes hprimes μ ν
    p _ hinjp g Dq reg active sreg other greg f outside childBound pivotBound R r _ V hfreq
    X lo hi hlo hhi φ G Jleft Jright diagonal E U u v a b center
    hμ hν hμmass hνmass hE hU hbound hsize hB htier hV hf hg hgnorm hout hR
    hprecision hrp hspecLarge hVA hwindow hpupper hφ hlip hφout hcenter huv hv hvcenter
    ha hab hb hRegEq hdata
  let m := spectatorBulkCount k L
  let T := movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern
  let Pi := fun x => movingPatternInternalPrimes e (fun q : primes => (q : ℕ)) x
  let haar := movingPatternHaarProduct e (fun q : primes => (q : ℕ)) (fun q => hprimes _ q.property)
    n t (fun _ => small) (movingPatternBulkLeaves n m slot (Equiv.refl _)) pattern
  let actual := movingOriginalPatternDiagonalObservable e t small slot pattern primes hprimes
    p g Dq reg active sreg other greg f outside childBound pivotBound ψ X lo hi φ G
    Jleft Jright diagonal u v a b center
  let integral := fun x => ∫ z in Set.Ioc u v, ∫ y in Set.Ioc a b,
    ((giantOuterWeight φ Jleft Jright diagonal (Real.exp z) (Real.exp y) *
      (inactiveRegularDensity (fun q : primes => (q : ℕ)) reg active x : ℂ)) *
      movingPatternPrimeObservable e t (fun _ => small) slot (Equiv.refl _) pattern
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
      have hh := hL B C J N e tierB tierC t small slot pattern primes hprimes x p g Dq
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
      have hraw (z y : ℝ) : movingPatternPrimeObservable e t (fun _ => small) slot (Equiv.refl _)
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
        simp only [actual, movingOriginalPatternDiagonalObservable, ha0, zero_mul,
          complexIntegerInterval, complexPrimeInterval, ite_self, Finset.sum_const_zero]
      have hideal : integral x = 0 := by
        simp only [integral, hraw, mul_zero, zero_mul, zero_div, integral_zero]
      rw [hactual, hideal, zero_mul, sub_self, norm_zero]
      dsimp only [ε]
      positivity
  have hbnd := movingPattern_comparison_norm e μ ν (fun q : primes => (q : ℕ)) pattern rep
    E U ε hE hU (by dsimp only [ε]; positivity) (fun q => hprimes _ q.property)
    hμ hν hμmass hνmass hbound hsize actual (fun x => integral x * haar x) hcompare
  have he : (∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern
      (fun x => integral x * haar x) x) =
      ∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern integral x * haar x := by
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
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternDiagonalPrimeRanges.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.movingPattern_original_diagonal_prime_ranges
    (input : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (Afreq Wwin Bφ Dφ : ℝ) (hAfreq : 0 ≤ Afreq) (hWwin : 0 ≤ Wwin)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (B C : Type) [Fintype B] [Fintype C] (N : ℕ)
        (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
        (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n)
        (slot : (TreeLeafIndex n × Fin m) ↪ B) (pattern : Bool × MovingSampleIndex n → C)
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
        (E U u v a b center : ℝ),
      let reg := (movingPatternRegularSlots e n m small slot).get
      let other := fun (x : Fin (N + 1) → primes) =>
        movingRegularOther (fun i => (x i : ℕ)) outside (movingPatternRegularSlots e n m small slot)
      let greg := normalizedResidueFamily sets
      let R : ℤ := frequencyModelBase S n ft
      let r := frequencyModelBase S n ft ^ (n - 1 + 2)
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
      let actual := movingOriginalPatternDiagonalObservable e t small slot pattern primes hprimes
        p g Dq reg active sreg other greg f outside childBound pivotBound ψ X lo hi φ G
        Jleft Jright diagonal u v a b center
      let integral := fun x => ∫ z in Set.Ioc u v, ∫ y in Set.Ioc a b,
        ((giantOuterWeight φ Jleft Jright diagonal (Real.exp z) (Real.exp y) *
          (inactiveRegularDensity (fun q : primes => (q : ℕ)) reg active x : ℂ)) *
          movingPatternPrimeObservable e t (fun _ => small) slot (Equiv.refl _) pattern
            primes hprimes childBound pivotBound hfreq (fun _ {_} _ => f)
            (fun _ {_} _ _ _ _ => 1) outside R r p g (fun i _ => Dq i) input
            (giantProgressionCutoff L) y ψ X lo hi hlo hhi φ G (Real.exp z) (Real.exp y) x) *
            (Real.exp (z - center) : ℂ) / (y : ℂ)
      ‖∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern actual x‖ ≤
        (((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)) * U ^ Fintype.card C) *
          (Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) +
            Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L))) +
        ‖∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern integral x *
          movingPatternHaarProduct e (fun q : primes => (q : ℕ)) (fun q => hprimes _ q.property)
            n t (fun _ => small) (movingPatternBulkLeaves n m slot (Equiv.refl _)) pattern x‖ := by
  filter_upwards [input.movingPattern_original_diagonal_norm ψ n r₀ k Afreq Wwin Bφ Dφ
    hAfreq hWwin hBφ hDφ, movingPattern_diagonal_conditions input n r₀ k Afreq hAfreq]
    with L hnorm hconditions
  dsimp only
  intro B C _ _ N e tierB tierC t small slot pattern rep primes hprimes μ ν p _ hinjp
    g Dq active sreg sets f outside childBound pivotBound S ft _ V hfreq
    X lo hi hlo hhi φ G Jleft Jright diagonal E U u v a b center
    hμ hν hμmass hνmass hE hU hbound hsize hB htier hV hf hg hgnorm hout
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
      (movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern b).frequencyProduct ∣
        (R : ℤ) := by
    simpa only [ht, R] using
      movingPattern_frequencyProduct_dvd e S ft (fun _ => small) slot (Equiv.refl _) pattern b
  have hrp (i) : r.Coprime (p i) := by
    exact ((prime_coprime_frequencyModelBase S V (p i) n Fact.out
      (hVcut.trans_le (hp i).1) hS ft).pow_right _).symm
  apply hnorm B C (Fin slots.length) N e tierB tierC t small slot pattern rep primes hprimes μ ν
    p hinjp g Dq reg active sreg other (normalizedResidueFamily sets) f outside
    childBound pivotBound (R : ℤ) r V hfreq X lo hi hlo hhi φ G Jleft Jright diagonal
    E U u v a b center hμ hν hμmass hνmass hE hU hbound hsize hB htier hV hf hg hgnorm hout
    hR (frequencyModelModulus_precision R n) hrp (fun i => hVcut.trans_le (hp i).1)
    hVA hwindow hpupper hφ hlip hφout hcenter huv hv hvcenter ha hab hb
  · intro x
    exact naturalProduct_eq_finprod (fun i => (x i : ℕ)) slots
  · intro x hx hgood
    have hh := hconditions primes B C N e (fun q : primes => (q : ℕ))
      (fun q => hprimes _ q.property) tier tierB μ ν pattern rep S V ft small slot p lower cutoff E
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

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingWeightedMatchedMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingWeightedMatchedKernel {σ I B : Type*} {n : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (childBound pivotBound : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n) (bulk : Bool → TreeLeafTuple (List B) n)
    (W : (B → σ) → ℝ → ℝ → ℂ) (u v r w center : ℝ)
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
      W y x z))

noncomputable def movingWeightedMatchedMean {σ I B : Type*}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n) (bulk : Bool → TreeLeafTuple (List B) n)
    (W : (B → σ) → ℝ → ℝ → ℂ) (u v r w center : ℝ) : ℂ :=
  ∑ y : B → σ, ((∏ b, ν b (y b) : ℝ) : ℂ) *
    complexPrimeInterval 1 0 r w (fun z => complexIntegerInterval 1 0 u v center (fun x =>
      (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
        g Dq S ψ X lo hi φ G n (t false) (treeLeafMap (List.map y) n small)
        (treeLeafMap (List.map y) n (bulk false)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ *
      star (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
        g Dq S ψ X lo hi φ G n (t true) (treeLeafMap (List.map y) n small)
        (treeLeafMap (List.map y) n (bulk true)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)) *
      W y x z))

theorem movingWeightedMatchedMean_patterns {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n) (bulk : Bool → TreeLeafTuple (List B) n)
    (W : (B → σ) → ℝ → ℝ → ℂ) (u v r w center : ℝ)
    (N : Setoid (Bool × MovingSampleIndex n) → ℕ)
    (e : ∀ s : Setoid (Bool × MovingSampleIndex n), Fin (N s + 1) ≃ B ⊕ Quotient s) :
    let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
    movingWeightedMatchedMean q value outside μ ν childBound pivotBound f g Dq S
      ψ X lo hi φ G n t small bulk W u v r w center =
    ∑ s : Setoid (Bool × MovingSampleIndex n), ∑ x : Fin (N s + 1) → σ,
      movingOriginalPatternWeight (e s) μ ν value n (fun i => Quotient.mk'' i)
        (fun x => movingWeightedMatchedKernel q value outside childBound pivotBound f g Dq S
          ψ X lo hi φ G t small bulk W u v r w center
          (fun b => x ((e s).symm (.inl b)))
          ((movingSamplePairCoordinates σ n).symm
            (fun i => x ((e s).symm (.inr (Quotient.mk'' i)))))) x := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  dsimp only
  let H := movingWeightedMatchedKernel q value outside childBound pivotBound f g Dq S
    ψ X lo hi φ G t small bulk W u v r w center
  have hpair (y : B → σ) :
      complexPrimeInterval 1 0 r w (fun z => complexIntegerInterval 1 0 u v center (fun x =>
        (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
          g Dq S ψ X lo hi φ G n (t false) (treeLeafMap (List.map y) n small)
          (treeLeafMap (List.map y) n (bulk false)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ *
        star (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
          g Dq S ψ X lo hi φ G n (t true) (treeLeafMap (List.map y) n small)
          (treeLeafMap (List.map y) n (bulk true)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)) *
        W y x z)) =
      ∑ s : Setoid (Bool × MovingSampleIndex n),
        ∑ a : {a : Quotient s → σ // Function.Injective a},
          (internalPatternWeight (fun i => Quotient.mk'' i)
            (fun i => μ (movingSampleTier i.2)) value a.val : ℂ) *
          H y ((movingSamplePairCoordinates σ n).symm (fun i => a.val (Quotient.mk'' i))) := by
    simp_rw [movingOriginalSampleAverage_compensated]
    exact movingCompensatedAverage_diagonal_patterns μ value n _ _ _ u v r w center
  unfold movingWeightedMatchedMean
  simp_rw [hpair]
  exact moving_external_pattern_mean μ ν value n H N e

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingWeightedMatchedRelabel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingWeightedMatchedKernel_fin {B C J : Type*} [Fintype J] {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
    (reg : J → Fin (N + 1)) (active : J → Bool)
    (other : (Fin (N + 1) → primes) → J → ℤ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ)
    (f : ℤ → ℂ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v a b center : ℝ)
    (W : (B → primes) → ℝ → ℝ → ℂ)
    (x : Fin (N + 1) → primes)
    (hW : ∀ z y, W (fun j => x (e.symm (.inl j))) z y =
      movingPatternExternalMultiplier primes hprimes reg active other greg sreg φ
        Jleft Jright diagonal x z y) :
    movingWeightedMatchedKernel p (fun q : primes => (q : ℕ)) outside
      childBound pivotBound f g Dq Finset.univ ψ X lo hi φ G t small
      (movingPatternBulkLeaves n m slot perm) W u v a b center
      (fun j => x (e.symm (.inl j)))
      ((movingSamplePairCoordinates primes n).symm
        (fun i => x (e.symm (.inr (pattern i))))) =
    movingOriginalPatternMatchedObservable e t small slot perm pattern primes hprimes p g Dq
      reg active sreg other greg f outside childBound pivotBound
      ψ X lo hi φ G Jleft Jright diagonal u v a b center x := by
  have heval (side : Bool) :
      (movingPatternFinBulkData e n m t (fun _ => small) slot perm pattern side).map x =
      buildMovingSlotData n (t side)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n small)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n (movingPatternBulkLeaves n m slot perm side))
        (movingPatternSamples primes n (fun i => x (e.symm (.inr (pattern i)))) side) := by
    exact movingPatternFinData_evaluate e t (fun _ => small)
      (movingPatternBulkLeaves n m slot perm) pattern x side
  have hterm (side : Bool) (XL XR : ℕ) :
      let T := buildMovingSlotData n (t side)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n small)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n (movingPatternBulkLeaves n m slot perm side))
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
  unfold movingOriginalPatternMatchedObservable
  unfold movingWeightedMatchedKernel
  dsimp only
  rw [← movingPatternSamples_pair]
  dsimp only
  apply congrArg (complexPrimeInterval 1 0 a b)
  funext y
  apply congrArg (complexIntegerInterval 1 0 u v center)
  funext z
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [hterm false, hterm true]
  rw [hW z y]
  unfold movingPatternExternalMultiplier movingOriginalSupportedOuterPair
  dsimp only
  exact (mul_assoc _ _ _).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingMatchedExteriorWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingWeightedMatchedKernel_mul {σ I B : Type*} {n : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (childBound pivotBound : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n)
    (bulk : Bool → TreeLeafTuple (List B) n)
    (weight : (B → σ) → ℂ) (W : (B → σ) → ℝ → ℝ → ℂ)
    (u v r w center : ℝ) (y : B → σ)
    (a : MovingSampleSlots σ n × MovingSampleSlots σ n) :
    movingWeightedMatchedKernel q value outside childBound pivotBound f g Dq S ψ X lo hi φ G
      t small bulk (fun y x z => weight y * W y x z) u v r w center y a =
    weight y * movingWeightedMatchedKernel q value outside childBound pivotBound f g Dq S
      ψ X lo hi φ G t small bulk W u v r w center y a := by
  unfold movingWeightedMatchedKernel
  simp_rw [mul_left_comm _ (weight y), complexIntegerInterval_const_mul,
    complexPrimeInterval_const_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticPrimeNormRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped SchwartzMap

theorem arithmetic_prime_page_spectator_cost (n m : ℕ) :
    ((2 : ℝ) ^ (2 ^ n * m) * 2 * 3 ^ (2 ^ n * m)) * 2 ^ (2 ^ n * m) =
      2 * Real.exp (Real.log 12 * (2 ^ n : ℕ) * m) := by
  have hbase : (2 : ℝ) * 3 * 2 = 12 := by norm_num
  calc
    _ = 2 * (((2 : ℝ) * 3 * 2) ^ (2 ^ n * m)) := by
      simp only [mul_pow]
      ring
    _ = _ := by
      rw [hbase]
      congr 1
      rw [show Real.log 12 * (2 ^ n : ℕ) * m =
        ((2 ^ n * m : ℕ) : ℝ) * Real.log 12 by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 12)]


theorem arithmetic_prime_norm_budget_rate (n : ℕ) (A C ε : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∃ D : ℝ, 0 ≤ D ∧
      (∀ q : ℕ, q ≠ 0 → (q : ℝ) ≤ Real.exp (2 * C * m) → (q.divisors.card : ℝ) ≤ D) ∧
      ∀ N V : ℕ, ∀ Δ : ℝ, (N : ℝ) ≤ Real.exp (C * m) →
      (V : ℝ) ≤ Real.exp (Δ + Real.sqrt (4 * m)) →
      (A * Real.exp (-(2 ^ n : ℕ) * Δ)) *
        ((2 * Real.exp (Real.log 12 * (2 ^ n : ℕ) * m)) *
          ((8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (2 ^ n - 1) *
            (2 * (V : ℝ)) ^ (2 * 2 ^ n))) ≤
        Real.exp ((2 ^ n : ℕ) * Δ + Real.log 12 * (2 ^ n : ℕ) * m + ε * m) := by
  have hlog : Real.log 12 = Real.log 2 + Real.log 6 := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (6 : ℝ) ≠ 0)]
    norm_num
  filter_upwards [arithmetic_norm_budget_rate n A C ε hA hC hε] with m hm
  obtain ⟨D, hD, hdiv, hcost⟩ := hm
  refine ⟨D, hD, hdiv, ?_⟩
  intro N V Δ hN hV
  have h := mul_le_mul_of_nonneg_left (hcost N V Δ hN hV)
    (Real.exp_pos (Real.log 2 * (2 ^ n : ℕ) * m)).le
  convert h using 1 <;> rw [hlog] <;>
    simp only [add_mul, Real.exp_add] <;> ring


theorem arithmetic_prime_fourier_budget_rate (ψ : 𝓢(ℝ, ℂ)) (n k : ℕ) (hk : 0 < k)
    (B C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∃ D : ℝ, 0 ≤ D ∧
        (∀ q : ℕ, q ≠ 0 → (q : ℝ) ≤ Real.exp (2 * C * m) → (q.divisors.card : ℝ) ≤ D) ∧
        ∀ N V : ℕ, ∀ Δ : ℝ, (N : ℝ) ≤ Real.exp (C * m) →
        (V : ℝ) ≤ Real.exp (Δ + Real.sqrt (4 * m)) →
        (((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt (Real.exp Δ)) ^ (2 ^ n) *
          B ^ (2 ^ n - 1)) ^ 2 *
          (((2 : ℝ) ^ (2 ^ n * m) * 2 * 3 ^ (2 ^ n * m)) *
            ((8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (2 ^ n - 1) *
              (2 * (V : ℝ)) ^ (2 * 2 ^ n)))) * 2 ^ (2 ^ n * m) ≤
          Real.exp ((2 ^ n : ℕ) * Δ + Real.log 12 * (2 ^ n : ℕ) * m + ε * m) := by
  let A : ℝ := ((SchwartzMap.seminorm ℝ 0 0 ψ) ^ (2 ^ n) * B ^ (2 ^ n - 1)) ^ 2
  have hrate := (spectatorBulkCount_tendsto k hk).eventually
    (arithmetic_prime_norm_budget_rate n A C ε (sq_nonneg _) hC hε)
  filter_upwards [hrate] with L hrate
  obtain ⟨D, hD, hdiv, hcost⟩ := hrate
  refine ⟨D, hD, hdiv, ?_⟩
  intro N V Δ hN hV
  have h := hcost N V Δ hN hV
  rw [← arithmetic_prime_page_spectator_cost n (spectatorBulkCount k L)] at h
  rw [fourier_window_pair_exp]
  exact le_trans (le_of_eq (by dsimp only [A]; ring)) h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticPatternPriorRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter


theorem movingPattern_prior_cost_rate (k : ℕ) (hk : 0 < k)
    (C ε : ℝ) (hC : 1 ≤ C) (hε : 0 < ε) (hdepth : 8 * C ≤ (k : ℝ) ^ 3) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, n ≤ k →
      (2 : ℝ) ^ ((4 * n * 2 ^ n) ^ 2) *
          (max 2 (Real.exp (C * L))) ^ (4 * n * 2 ^ n) ≤
        Real.exp ((2 ^ n : ℕ) * spectatorBulkCount k L + ε * spectatorBulkCount k L) := by
  let J := 4 * k * 2 ^ k
  let A : ℝ := (J ^ 2 : ℕ) * Real.log 2
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm := (spectatorBulkCount_tendsto k hk).eventually
    (eventually_ge_atTop (A / ε))
  filter_upwards [hm, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (4 / (k : ℝ) ^ 4)] with L hm hL hscale n hn
  have hL0 : 0 ≤ L := by linarith
  have hscale' : 4 ≤ (k : ℝ) ^ 4 * L := by
    simpa only [mul_comm] using
      (div_le_iff₀ (by positivity : 0 < (k : ℝ) ^ 4)).mp hscale
  have hbulk := spectatorBulkCount_half k L hscale'
  have hsmall : A ≤ ε * spectatorBulkCount k L := by
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hm
  have hJ : 4 * n * 2 ^ n ≤ J := by
    dsimp only [J]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn) (Nat.pow_le_pow_right (by decide) hn)
  have hcount : (((4 * n * 2 ^ n) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ A := by
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    exact_mod_cast Nat.pow_le_pow_left hJ 2
  have hkc : 8 * C * (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc
      _ ≤ (k : ℝ) ^ 3 * k := mul_le_mul_of_nonneg_right hdepth hkR.le
      _ = _ := by ring
  have hkcL := mul_le_mul_of_nonneg_right hkc hL0
  have hprior : 4 * (n : ℝ) * C * L ≤ (spectatorBulkCount k L : ℝ) := by
    have hnR : (n : ℝ) ≤ k := by exact_mod_cast hn
    have hnk := mul_le_mul_of_nonneg_right hnR (mul_nonneg (by linarith : 0 ≤ C) hL0)
    nlinarith
  have hprior' := mul_le_mul_of_nonneg_left hprior
    (show (0 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) by positivity)
  have hCL : 1 ≤ C * L := one_le_mul_of_one_le_of_one_le hC hL
  have he : (2 : ℝ) ≤ Real.exp (C * L) := by linarith [Real.add_one_le_exp (C * L)]
  rw [max_eq_right he, ← Real.exp_log (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast at hcount hprior' ⊢
  nlinarith


theorem arithmetic_prime_pattern_budget_rate (ψ : SchwartzMap ℝ ℂ) (n k : ℕ)
    (hk : 0 < k) (hn : n ≤ k) (B Cfreq Cprior ε : ℝ)
    (hCfreq : 0 ≤ Cfreq) (hCprior : 1 ≤ Cprior) (hε : 0 < ε)
    (hdepth : 8 * Cprior ≤ (k : ℝ) ^ 3) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∃ D : ℝ, 0 ≤ D ∧
        (∀ q : ℕ, q ≠ 0 → (q : ℝ) ≤ Real.exp (2 * Cfreq * m) →
          (q.divisors.card : ℝ) ≤ D) ∧
        ∀ N V : ℕ, ∀ Δ : ℝ, (N : ℝ) ≤ Real.exp (Cfreq * m) →
        (V : ℝ) ≤ Real.exp (Δ + Real.sqrt (4 * m)) →
        ((2 : ℝ) ^ ((4 * n * 2 ^ n) ^ 2) *
          (max 2 (Real.exp (Cprior * L))) ^ (4 * n * 2 ^ n)) *
          ((((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt (Real.exp Δ)) ^ (2 ^ n) *
            B ^ (2 ^ n - 1)) ^ 2 *
            (((2 : ℝ) ^ (2 ^ n * m) * 4 * 3 ^ (2 ^ n * m)) *
              ((8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (2 ^ n - 1) *
                (2 * (V : ℝ)) ^ (2 * 2 ^ n)))) * 2 ^ (2 ^ n * m)) ≤
          Real.exp ((2 ^ n : ℕ) * Δ + (Real.log 12 + 1) * (2 ^ n : ℕ) * m + ε * m) := by
  filter_upwards [movingPattern_prior_cost_rate k hk Cprior (ε / 4) hCprior
      (by positivity) hdepth,
    arithmetic_prime_fourier_budget_rate ψ n k hk B Cfreq (ε / 4) hCfreq (by positivity),
    (spectatorBulkCount_tendsto k hk).eventually (eventually_ge_atTop (2 / ε))]
    with L hprior hrate hm
  dsimp only
  obtain ⟨D, hD, hdiv, hcost⟩ := hrate
  refine ⟨D, hD, hdiv, ?_⟩
  intro N V Δ hN hV
  have hp := hprior n hn
  have hc := hcost N V Δ hN hV
  have htwo : (2 : ℝ) ≤ Real.exp ((ε / 2) * spectatorBulkCount k L) := by
    have hscale := (div_le_iff₀ hε).mp hm
    have he := Real.add_one_le_exp ((ε / 2) * spectatorBulkCount k L)
    nlinarith
  have hprod := mul_le_mul hp hc (by positivity) (Real.exp_nonneg _)
  have hmain := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 2)
  apply le_trans (le_of_eq (by ring)) hmain |>.trans
  apply (mul_le_mul_of_nonneg_right htwo (by positivity)).trans_eq
  simp only [← Real.exp_add]
  congr 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticPatternErrorRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter

theorem pairedFrequencyTree_card (S : Finset ℤ) (n : ℕ) :
    Fintype.card (FrequencyTree (S × S) n) = (Fintype.card (FrequencyTree S n)) ^ 2 := by
  simp only [card_frequencyTree, Fintype.card_prod, pow_two, mul_pow]

theorem movingPattern_frequency_error_rate (n k : ℕ) (hk : 0 < k)
    (Cprior Cfreq α β : ℝ) (hCprior : 1 ≤ Cprior) (hCfreq : 0 ≤ Cfreq)
    (hα : 0 < α) (hβα : β < α) :
    ∀ᶠ L : ℝ in atTop, ∀ S : Finset ℤ,
      (S.card : ℝ) ≤ Real.exp (Cfreq * spectatorBulkCount k L) →
      ((2 : ℝ) ^ ((4 * n * 2 ^ n) ^ 2) *
        (max 2 (Real.exp (Cprior * L))) ^ (4 * n * 2 ^ n)) *
        (Fintype.card (FrequencyTree (S × S) n) : ℝ) * Real.exp (-Real.exp (α * L)) ≤
          Real.exp (-Real.exp (β * L)) := by
  let J := 4 * n * 2 ^ n
  let A : ℝ := ((J ^ 2 + J : ℕ) : ℝ) * Cprior
  let B : ℝ := (2 * (2 ^ (n + 1) - 1 : ℕ) : ℝ) * Cfreq
  let H := A + B * (k : ℝ) ^ 4
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  filter_upwards [arithmetic_exponent_absorption 0 α β H 1 0 hα hα hβα (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hrate hL S hS
  have hL0 : 0 ≤ L := by linarith
  have hp := movingPattern_total_cost_le_exp n Cprior L hCprior hL
  have hc := frequency_history_pair_card_bound S n Cfreq (spectatorBulkCount k L) hS
  have hc' : (Fintype.card (FrequencyTree (S × S) n) : ℝ) ≤
      Real.exp (B * (k : ℝ) ^ 4 * L) := by
    rw [pairedFrequencyTree_card, Nat.cast_pow]
    apply hc.trans
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left (spectatorBulkCount_upper k L hL0) hB
    exact hm.trans_eq (by ring)
  have hprod := mul_le_mul hp hc' (Nat.cast_nonneg _) (Real.exp_nonneg _)
  have hexp : ((2 : ℝ) ^ ((4 * n * 2 ^ n) ^ 2) *
      (max 2 (Real.exp (Cprior * L))) ^ (4 * n * 2 ^ n)) *
      (Fintype.card (FrequencyTree (S × S) n) : ℝ) ≤ Real.exp (H * L) := by
    apply hprod.trans_eq
    rw [← Real.exp_add]
    congr 1
    dsimp only [H, A, J]
    ring
  apply (mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [pow_zero, mul_one, zero_mul, Real.exp_zero, one_mul] at hrate
  linarith


theorem movingPattern_three_errors_rate (n k : ℕ) (hk : 0 < k)
    (Cprior Cfreq : ℝ) (hCprior : 1 ≤ Cprior) (hCfreq : 0 ≤ Cfreq) :
    ∀ᶠ L : ℝ in atTop, ∀ S : Finset ℤ,
      (S.card : ℝ) ≤ Real.exp (Cfreq * spectatorBulkCount k L) →
      ((2 : ℝ) ^ ((4 * n * 2 ^ n) ^ 2) *
        (max 2 (Real.exp (Cprior * L))) ^ (4 * n * 2 ^ n)) *
        (Fintype.card (FrequencyTree (S × S) n) : ℝ) *
          (Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
            2 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))) ≤
        3 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)) := by
  filter_upwards [movingPattern_frequency_error_rate n k hk Cprior Cfreq
      (125 / 100000) (12 / 10000) hCprior hCfreq (by norm_num) (by norm_num),
    movingPattern_frequency_error_rate n k hk Cprior Cfreq
      (2 / 1000) (12 / 10000) hCprior hCfreq (by norm_num) (by norm_num)]
    with L hfirst hsecond S hS
  have h := add_le_add (hfirst S hS) (mul_le_mul_of_nonneg_left (hsecond S hS)
    (by norm_num : (0 : ℝ) ≤ 2))
  nlinarith only [h]


theorem movingPattern_four_errors_rate (n k : ℕ) (hk : 0 < k)
    (Cprior Cfreq : ℝ) (hCprior : 1 ≤ Cprior) (hCfreq : 0 ≤ Cfreq) :
    ∀ᶠ L : ℝ in atTop, ∀ S : Finset ℤ,
      (S.card : ℝ) ≤ Real.exp (Cfreq * spectatorBulkCount k L) →
      ((2 : ℝ) ^ ((4 * n * 2 ^ n) ^ 2) *
        (max 2 (Real.exp (Cprior * L))) ^ (4 * n * 2 ^ n)) *
        (Fintype.card (FrequencyTree (S × S) n) : ℝ) *
          (Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
            3 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))) ≤
        4 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)) := by
  filter_upwards [movingPattern_three_errors_rate n k hk Cprior Cfreq hCprior hCfreq,
    movingPattern_frequency_error_rate n k hk Cprior Cfreq
      (2 / 1000) (12 / 10000) hCprior hCfreq (by norm_num) (by norm_num)]
    with L hthree hone S hS
  have h := add_le_add (hthree S hS) (hone S hS)
  nlinarith only [h]


theorem movingPattern_five_errors_rate (n k : ℕ) (hk : 0 < k)
    (Cprior Cfreq : ℝ) (hCprior : 1 ≤ Cprior) (hCfreq : 0 ≤ Cfreq) :
    ∀ᶠ L : ℝ in atTop, ∀ S : Finset ℤ,
      (S.card : ℝ) ≤ Real.exp (Cfreq * spectatorBulkCount k L) →
      ((2 : ℝ) ^ ((4 * n * 2 ^ n) ^ 2) *
        (max 2 (Real.exp (Cprior * L))) ^ (4 * n * 2 ^ n)) *
        (Fintype.card (FrequencyTree (S × S) n) : ℝ) *
          (Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
            4 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))) ≤
        5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)) := by
  filter_upwards [movingPattern_four_errors_rate n k hk Cprior Cfreq hCprior hCfreq,
    movingPattern_frequency_error_rate n k hk Cprior Cfreq
      (2 / 1000) (12 / 10000) hCprior hCfreq (by norm_num) (by norm_num)]
    with L hfour hone S hS
  have h := add_le_add (hfour S hS) (hone S hS)
  nlinarith only [h]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticDiagonalPatternNormRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators


theorem arithmetic_diagonal_pattern_norm_rate (ψ : SchwartzMap ℝ ℂ) (n k : ℕ)
    (hk : 0 < k) (hn : n ≤ k) (B Cfreq Cprior ε : ℝ)
    (hCfreq : 0 ≤ Cfreq) (hCprior : 1 ≤ Cprior) (hε : 0 < ε)
    (hdepth : 8 * Cprior ≤ (k : ℝ) ^ 3) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∃ D : ℝ, 0 ≤ D ∧
        (∀ q : ℕ, q ≠ 0 → (q : ℝ) ≤ Real.exp (2 * Cfreq * m) →
          (q.divisors.card : ℝ) ≤ D) ∧
        ∀ (S : Finset ℤ) (N V : ℕ) (Δ err : ℝ),
        (S.card : ℝ) ≤ Real.exp (Cfreq * m) →
        (∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N) →
        (N : ℝ) ≤ Real.exp (Cfreq * m) →
        (V : ℝ) ≤ Real.exp (Δ + Real.sqrt (4 * m)) →
        0 ≤ err → err ≤ Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
          4 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)) →
        let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
        let K := ((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt (Real.exp Δ)) ^ (2 ^ n) *
            B ^ (2 ^ n - 1)) ^ 2 *
          ((2 : ℝ) ^ (2 ^ n * m) * 4 * 3 ^ (2 ^ n * m)) * 2 ^ (2 ^ n * m)
        ∀ R : Setoid (Bool × MovingSampleIndex n) → FrequencyTree (S × S) n → ℂ,
        (∀ s t, ‖R s t‖ ≤
          ((2 : ℝ) ^ Fintype.card (Quotient s) *
            (Real.exp (Cprior * L)) ^ (4 * n * 2 ^ n - Fintype.card (Quotient s))) *
          (err + K * (frequencyLeafWeight (pairedFrequencyLeaf S V) n t *
            ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod))) →
        ‖∑ s, ∑ t, R s t‖ ≤
          Real.exp ((2 ^ n : ℕ) * Δ + (Real.log 12 + 1) * (2 ^ n : ℕ) * m + ε * m) +
            5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)) := by
  filter_upwards [arithmetic_prime_pattern_budget_rate ψ n k hk hn B Cfreq Cprior ε
      hCfreq hCprior hε hdepth,
    movingPattern_five_errors_rate n k hk Cprior Cfreq hCprior hCfreq]
    with L hbudget herrors
  dsimp only
  obtain ⟨D, hD, hdiv, hbudget⟩ := hbudget
  refine ⟨D, hD, hdiv, ?_⟩
  intro S N V Δ err hcard hS hN hV herr herrbound R hR
  have hdivN : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D := by
    intro q hq hqN
    apply hdiv q hq
    calc
      (q : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hqN
      _ ≤ (Real.exp (Cfreq * spectatorBulkCount k L)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg N) hN 2
      _ = Real.exp (2 * Cfreq * spectatorBulkCount k L) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have hsum := pattern_frequency_norm_sum_le S n N V D (Real.exp (Cprior * L))
    (((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt (Real.exp Δ)) ^ (2 ^ n) *
      B ^ (2 ^ n - 1)) ^ 2 *
      ((2 : ℝ) ^ (2 ^ n * spectatorBulkCount k L) * 4 * 3 ^ (2 ^ n * spectatorBulkCount k L)) *
        2 ^ (2 ^ n * spectatorBulkCount k L)) err hD (Real.exp_nonneg _) (by positivity)
      herr hS hdivN R hR
  have hcost := hbudget N V Δ hN hV
  have he := (mul_le_mul_of_nonneg_left herrbound
    (show 0 ≤ ((2 : ℝ) ^ ((4 * n * 2 ^ n) ^ 2) *
      (max 2 (Real.exp (Cprior * L))) ^ (4 * n * 2 ^ n)) *
      (Fintype.card (FrequencyTree (S × S) n) : ℝ) by positivity)).trans (herrors S hcard)
  apply hsum.trans
  nlinarith only [hcost, he]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingAlphabetRestriction.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingCompensationExtra_map {A B : Type*} (e : B → A) (value : A → ℕ)
    {n : ℕ} (T : MovingSlotData B n) (s v w : ℤ) :
    movingCompensationExtra value (T.map e) s v w =
      movingCompensationExtra (value ∘ e) T s v w := by
  cases T <;> simp only [MovingSlotData.map, movingCompensationExtra,
    MovingSlotReversal.naturalProduct_map]

theorem movingOriginalSampleAverage_alphabet {A B I : Type} [Fintype A] [Fintype B]
    (e : B ↪ A) (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : A → ℕ) (outside : List ℕ) (μ : ℕ → A → ℝ)
    (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData A n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List B) n)
    (XL XR : ℕ) (hμ : ∀ j a, j < n → μ j a ≠ 0 → a ∈ Set.range e) :
    movingOriginalSampleAverage q value outside μ childBound pivotBound F g Dq S ψ X lo hi φ G
      n t (treeLeafMap (List.map e) n small) (treeLeafMap (List.map e) n bulk) XL XR =
    movingOriginalSampleAverage q (value ∘ e) outside (fun j b => μ j (e b)) childBound pivotBound
      (fun T => F (T.map e)) g Dq S ψ X lo hi φ G n t small bulk XL XR := by
  unfold movingOriginalSampleAverage
  rw [movingSamplesPrior_alphabet_sum e μ n _ hμ]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  rw [← buildMovingSlotData_map, movingOriginalGiantWeight_map, movingSupportedWeight_map]
  congr 2
  funext d T s v w
  exact movingCompensationExtra_map e value T s v w

theorem movingFrequencyCoefficient_original_alphabet {A B I : Type} [Fintype A] [Fintype B]
    (e : B ↪ A) (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : A → ℕ) (outside : List ℕ) (μ : ℕ → A → ℝ)
    (childBound pivotBound V : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData A n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (s : ℤ) (small bulk : TreeLeafTuple (List B) n)
    (XL XR : ℕ) (hμ : ∀ j a, j < n → μ j a ≠ 0 → a ∈ Set.range e) :
    movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G n s
      (treeLeafMap (List.map e) n small) (treeLeafMap (List.map e) n bulk) XL XR =
    movingFrequencyCoefficient (value ∘ e) outside (fun j b => μ j (e b)) childBound pivotBound V
      (movingOriginalLeaf (value ∘ e) q (fun T => F (T.map e)) g Dq S ψ X lo hi)
      φ G n s small bulk XL XR := by
  simp only [movingFrequencyCoefficient_original]
  apply Finset.sum_congr rfl
  intro t _
  exact movingOriginalSampleAverage_alphabet e q value outside μ childBound pivotBound F g Dq S
    ψ X lo hi φ G n _ small bulk XL XR hμ

theorem movingTemplateCoefficient_original_alphabet {A B I : Type} [Fintype A] [Fintype B]
    (e : B ↪ A) (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : A → ℕ) (outside : List ℕ) (μ : ℕ → A → ℝ)
    (childBound pivotBound V : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData A n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n r m : ℕ) (s : ℤ) (y : MovingRegularSlot n r m → B)
    (XL XR : ℕ) (hμ : ∀ j a, j < n → μ j a ≠ 0 → a ∈ Set.range e) :
    movingTemplateCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G n r m s (e ∘ y) XL XR =
    movingTemplateCoefficient (value ∘ e) outside (fun j b => μ j (e b)) childBound pivotBound V
      (movingOriginalLeaf (value ∘ e) q (fun T => F (T.map e)) g Dq S ψ X lo hi)
      φ G n r m s y XL XR := by
  unfold movingTemplateCoefficient
  rw [← treeLeafMap_list_comp, ← treeLeafMap_list_comp]
  exact movingFrequencyCoefficient_original_alphabet e q value outside μ childBound pivotBound V F
    g Dq S ψ X lo hi φ G n s _ _ XL XR hμ

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingAmplitudeAlphabet.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

private theorem movingTemplatePrimeAmplitude_alphabet_sum {P T J A B : Type}
    [Fintype P] [Fintype T] [Fintype J] [Fintype A] [Fintype B]
    [Fintype (J → A)] [Fintype (J → B)]
    (ρ : P → ℝ) (ν : J → A → ℝ) (e : B ↪ A)
    (termA : P → P → T → (J → A) → ℂ) (termB : P → P → T → (J → B) → ℂ)
    (hν : ∀ i a, ν i a ≠ 0 → a ∈ Set.range e)
    (hterm : ∀ XL XR s y, termA XL XR s (e ∘ y) = termB XL XR s y) :
    (∑ XL : P, (ρ XL : ℂ) * ∑ XR : P, (ρ XR : ℂ) * ∑ s : T,
      ∑ x : J → A, ((∏ i, ν i (x i) : ℝ) : ℂ) * termA XL XR s x) =
    ∑ XL : P, (ρ XL : ℂ) * ∑ XR : P, (ρ XR : ℂ) * ∑ s : T,
      ∑ y : J → B, ((∏ i, ν i (e (y i)) : ℝ) : ℂ) * termB XL XR s y := by
  refine Finset.sum_congr (rfl : (Finset.univ : Finset P) = Finset.univ) ?_
  intro XL _
  refine congrArg (fun z : ℂ => (ρ XL : ℂ) * z) ?_
  refine Finset.sum_congr (rfl : (Finset.univ : Finset P) = Finset.univ) ?_
  intro XR _
  refine congrArg (fun z : ℂ => (ρ XR : ℂ) * z) ?_
  refine Finset.sum_congr (rfl : (Finset.univ : Finset T) = Finset.univ) ?_
  intro s _
  have hprior :
      (∑ x : J → A, ((∏ i, ν i (x i) : ℝ) : ℂ) * termA XL XR s x) =
      ∑ y : J → B, ((∏ i, ν i (e (y i)) : ℝ) : ℂ) * termA XL XR s (e ∘ y) := by
    simpa only [finite_univ_canonical] using
      (productPrior_alphabet_sum e ν (termA XL XR s) hν)
  refine hprior.trans (Finset.sum_congr
    (rfl : (Finset.univ : Finset (J → B)) = Finset.univ) ?_)
  intro y _
  exact congrArg (fun z : ℂ => ((∏ i, ν i (e (y i)) : ℝ) : ℂ) * z) (hterm XL XR s y)

theorem movingTemplatePrimeAmplitude_original_alphabet {A B I : Type}
    [Fintype A] [Fintype B]
    (e : B ↪ A) (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : A → ℕ) (outside : List ℕ) (μ : ℕ → A → ℝ)
    (childBound pivotBound V : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData A n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n r m : ℕ) (Pg : Finset ℕ) (ρ : Pg → ℝ)
    (ν : MovingRegularSlot n r m → A → ℝ)
    (hμ : ∀ j a, j < n → μ j a ≠ 0 → a ∈ Set.range e)
    (hν : ∀ i a, ν i a ≠ 0 → a ∈ Set.range e)
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (favorable : ℕ → Bool) :
    movingTemplatePrimeAmplitude value outside μ childBound pivotBound V
      (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G n r m Pg ρ ν greg ggiant favorable =
    movingTemplatePrimeAmplitude (value ∘ e) outside (fun j b => μ j (e b)) childBound pivotBound V
      (movingOriginalLeaf (value ∘ e) q (fun T => F (T.map e)) g Dq S ψ X lo hi)
      φ G n r m Pg ρ (fun i b => ν i (e b)) greg ggiant favorable := by
  let transform (XL XR : Pg) (s : transferFrequencyRange (V n))
      (p : MovingRegularSlot n r m → ℕ) : ℂ :=
    movingTaggedTransform
      (Sum.elim (fun b : Bool => if b then (XL : ℕ) else (XR : ℕ)) p)
      (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable outside.prod s.val
  let termA (XL XR : Pg) (s : transferFrequencyRange (V n))
      (y : MovingRegularSlot n r m → A) : ℂ :=
    movingTemplateCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (@F) g Dq S ψ X lo hi) φ G n r m s.val y XL XR *
      transform XL XR s (value ∘ y)
  let termB (XL XR : Pg) (s : transferFrequencyRange (V n))
      (y : MovingRegularSlot n r m → B) : ℂ :=
    movingTemplateCoefficient (value ∘ e) outside (fun j b => μ j (e b)) childBound pivotBound V
      (movingOriginalLeaf (value ∘ e) q (fun {d} T => F (n := d) (T.map e)) g Dq S ψ X lo hi)
      φ G n r m s.val y XL XR * transform XL XR s ((value ∘ e) ∘ y)
  have hterm (XL XR : Pg) (s : transferFrequencyRange (V n))
      (y : MovingRegularSlot n r m → B) : termA XL XR s (e ∘ y) = termB XL XR s y :=
    congrArg (fun z : ℂ => z * transform XL XR s ((value ∘ e) ∘ y))
      (movingTemplateCoefficient_original_alphabet e q value outside μ childBound pivotBound V
        (@F) g Dq S ψ X lo hi φ G n r m s.val y XL XR hμ)
  unfold movingTemplatePrimeAmplitude
  exact movingTemplatePrimeAmplitude_alphabet_sum ρ ν e termA termB hν hterm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingBulkPairedCutoffs.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem treeLeafProduct_eq_prod {A : Type*} [CommMonoid A] (n : ℕ)
    (a : TreeLeafTuple A n) :
    treeLeafProduct n a = ∏ i : TreeLeafIndex n, treeLeafTupleEquiv A n a i := by
  induction n with
  | zero =>
    change A at a
    change a = @Finset.prod Unit A _ Finset.univ (fun _ => a)
    simp
  | succ n ih =>
    change treeLeafProduct n a.1 * treeLeafProduct n a.2 =
      ∏ i : TreeLeafIndex n ⊕ TreeLeafIndex n,
        Sum.elim (treeLeafTupleEquiv A n a.1) (treeLeafTupleEquiv A n a.2) i
    rw [Fintype.prod_sum_type, ih, ih]
    rfl

noncomputable def movingBulkPairedCutoffSlots {B : Type*} (n : ℕ)
    (bulk : Bool → TreeLeafTuple (List B) n) : Fin (2 ^ n + 2 ^ n) → List B :=
  Fin.append (fun i => treeLeafTupleEquiv (List B) n (bulk false) ((treeLeafEnumeration n).symm i))
    (fun i => treeLeafTupleEquiv (List B) n (bulk true) ((treeLeafEnumeration n).symm i))

theorem movingBulkPairedCutoffSlots_product {B : Type*} (n : ℕ)
    (bulk : Bool → TreeLeafTuple (List B) n) (f : List B → ℝ) :
    (∏ j, f (movingBulkPairedCutoffSlots n bulk j)) =
      treeLeafProduct n (treeLeafMap f n (bulk false)) *
        treeLeafProduct n (treeLeafMap f n (bulk true)) := by
  simp only [movingBulkPairedCutoffSlots, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    treeLeafProduct_eq_prod, treeLeafTupleEquiv_map]
  exact congrArg₂ (· * ·)
    ((treeLeafEnumeration n).symm.prod_comp (fun i => f (treeLeafTupleEquiv (List B) n (bulk false) i)))
    ((treeLeafEnumeration n).symm.prod_comp (fun i => f (treeLeafTupleEquiv (List B) n (bulk true) i)))

theorem movingBulkPairedCutoffSlots_map {B C : Type*} (n : ℕ)
    (bulk : Bool → TreeLeafTuple (List B) n) (g : B → C) (j : Fin (2 ^ n + 2 ^ n)) :
    movingBulkPairedCutoffSlots n (fun b => treeLeafMap (List.map g) n (bulk b)) j =
      (movingBulkPairedCutoffSlots n bulk j).map g := by
  refine Fin.addCases ?_ ?_ j <;> intro i <;>
    simp only [movingBulkPairedCutoffSlots, Fin.append_left, Fin.append_right, treeLeafTupleEquiv_map]

theorem bulkLogCutoffWeight_map {B C : Type*} (value : C → ℝ)
    (g : B → C) (cb : ℝ) (slots : List B) :
    bulkLogCutoffWeight value cb (slots.map g) =
      bulkLogCutoffWeight (value ∘ g) cb slots := by
  simp only [bulkLogCutoffWeight, realSlotProduct, List.map_map]

theorem treeLeafTuple_list_length {B : Type*} (n : ℕ) (bulk : TreeLeafTuple (List B) n)
    (m : ℕ) (h : MovingLeafLengthLE n bulk m) (j : TreeLeafIndex n) :
    (treeLeafTupleEquiv (List B) n bulk j).length ≤ m := by
  induction n with
  | zero => exact h
  | succ n ih =>
    cases j with
    | inl j => exact ih bulk.1 h.1 j
    | inr j => exact ih bulk.2 h.2 j

theorem movingBulkPairedCutoffSlots_length {B : Type*} (n m : ℕ)
    (bulk : Bool → TreeLeafTuple (List B) n)
    (h : ∀ b, MovingLeafLengthLE n (bulk b) m) (j : Fin (2 ^ n + 2 ^ n)) :
    (movingBulkPairedCutoffSlots n bulk j).length ≤ m := by
  refine Fin.addCases ?_ ?_ j <;> intro i
  · simp only [movingBulkPairedCutoffSlots, Fin.append_left]
    exact treeLeafTuple_list_length n (bulk false) m (h false) _
  · simp only [movingBulkPairedCutoffSlots, Fin.append_right]
    exact treeLeafTuple_list_length n (bulk true) m (h true) _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingBulkPairedLogWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingBulkLeafProduct_eq_cutoffs {σ : Type*}
    (value : σ → ℕ) (hvalue : ∀ a, 0 < value a)
    (outside : List ℕ) (cb cd : ℝ) (n : ℕ) (bulk : TreeLeafTuple (List σ) n) :
    treeLeafProduct (U := ℝ) n (treeLeafMap (movingBulkListLogWeight value outside cb cd) n bulk) =
      logCellProfile ((outside.map (fun p => Real.log (p : ℝ))).sum - cd) ^ (2 ^ n) *
        treeLeafProduct n (treeLeafMap (fun slots =>
          bulkLogCutoffWeight (fun a => (value a : ℝ)) cb slots) n bulk) := by
  simp only [treeLeafProduct_eq_prod, treeLeafTupleEquiv_map,
    movingBulkListLogWeight_eq_cutoff value hvalue, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, card_treeLeafIndex]
  ring

theorem movingBulkLeafProduct_pair_eq_cutoffs {σ : Type*}
    (value : σ → ℕ) (hvalue : ∀ a, 0 < value a)
    (outside : List ℕ) (cb cd : ℝ) (n : ℕ) (bulk : Bool → TreeLeafTuple (List σ) n) :
    (treeLeafProduct (U := ℝ) n (treeLeafMap (movingBulkListLogWeight value outside cb cd) n (bulk false)) : ℂ) *
        star (treeLeafProduct (U := ℝ) n (treeLeafMap (movingBulkListLogWeight value outside cb cd) n (bulk true)) : ℂ) =
      (logCellProfile ((outside.map (fun p => Real.log (p : ℝ))).sum - cd) ^
        (2 ^ n + 2 ^ n) : ℝ) *
        ((∏ j, bulkLogCutoffWeight (fun a => (value a : ℝ)) cb
          (movingBulkPairedCutoffSlots n bulk j) : ℝ) : ℂ) := by
  rw [movingBulkLeafProduct_eq_cutoffs value hvalue outside cb cd n (bulk false),
    movingBulkLeafProduct_eq_cutoffs value hvalue outside cb cd n (bulk true),
    movingBulkPairedCutoffSlots_product]
  simp only [Complex.ofReal_mul, star_mul, Complex.star_def, Complex.conj_ofReal, pow_add,
    Complex.ofReal_pow, map_pow]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalLogCoefficientPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingOriginalCoefficientPair_bulk_log {σ I : Type} [Fintype σ]
    (value tier : σ → ℕ) (hvalue : ∀ a, 0 < value a)
    (k : ℕ) (outside : List ℕ) (cb cd : ℝ)
    (μ : ℕ → σ → ℝ) (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (F : {d : ℕ} → MovingSlotData σ d → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (childBound pivotBound V : ℕ → ℕ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (s : ℤ) (small : TreeLeafTuple (List σ) n)
    (bulk : Bool → TreeLeafTuple (List σ) n)
    (hn : n ≤ k) (hsmall : ∀ i ∈ flattenMovingSlots n small, tier i ≠ k)
    (hbulk : ∀ b i, i ∈ flattenMovingSlots n (bulk b) → tier i = k)
    (XL XR : ℕ) :
    let coeff := fun b => movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G n s small (bulk b) XL XR
    let weighted := fun b => movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q
        (fun T s => (movingBulkLeafLogWeight value tier k outside cb cd T : ℂ) * F T s)
        g Dq S ψ X lo hi) φ G n s small (bulk b) XL XR
    weighted false * star (weighted true) =
      (logCellProfile ((outside.map (fun p => Real.log (p : ℝ))).sum - cd) ^
        (2 ^ n + 2 ^ n) : ℝ) *
        ((∏ j, bulkLogCutoffWeight (fun a => (value a : ℝ)) cb
          (movingBulkPairedCutoffSlots n bulk j) : ℝ) : ℂ) *
        (coeff false * star (coeff true)) := by
  dsimp only
  rw [movingFrequencyCoefficient_original_bulk_log value tier k outside cb cd μ hμ q F g Dq S
    ψ X lo hi childBound pivotBound V φ G n s small (bulk false) hn hsmall (hbulk false) XL XR,
    movingFrequencyCoefficient_original_bulk_log value tier k outside cb cd μ hμ q F g Dq S
    ψ X lo hi childBound pivotBound V φ G n s small (bulk true) hn hsmall (hbulk true) XL XR,
    star_mul]
  calc
    _ = ((treeLeafProduct (U := ℝ) n (treeLeafMap (movingBulkListLogWeight value outside cb cd) n (bulk false)) : ℂ) *
        star (treeLeafProduct (U := ℝ) n (treeLeafMap (movingBulkListLogWeight value outside cb cd) n (bulk true)) : ℂ)) *
        (movingFrequencyCoefficient value outside μ childBound pivotBound V
          (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G n s small (bulk false) XL XR *
          star (movingFrequencyCoefficient value outside μ childBound pivotBound V
          (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G n s small (bulk true) XL XR)) := by ring
    _ = _ := by rw [movingBulkLeafProduct_pair_eq_cutoffs value hvalue outside cb cd n bulk]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingIntegerRanges.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped BigOperators

theorem movingCutoffExponent_ge_reserve (Bs BD Bz z m : ℝ) (n : ℕ)
    (hBs : 0 ≤ Bs) (hBD : 0 ≤ BD) (hBz : 0 ≤ Bz) (hz : 1 ≤ z) (hm : 0 ≤ m) :
    (2 : ℝ) ^ n * Real.sqrt (4 * m) ≤ movingCutoffExponent Bs BD Bz z m n := by
  have hlogz := Real.log_nonneg hz
  have hs : 0 ≤ ∑ j ∈ Finset.range n, spectatorStepGap BD Bz z ((2 : ℝ) ^ j) m := by
    apply Finset.sum_nonneg
    intro j _
    have hl := Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : 1 ≤ (2 : ℝ) ^ j)
    unfold spectatorStepGap
    positivity
  have hb : 0 ≤ spectatorBaseGap Bs z m := by unfold spectatorBaseGap; positivity
  unfold movingCutoffExponent
  linarith


theorem eventually_moving_integer_ranges (Bs BD Bz z C : ℝ)
    (hBs : 0 ≤ Bs) (hBD : Bs + 1 ≤ BD) (hBz : 8 ≤ Bz) (hz : 1 ≤ z) :
    ∀ᶠ m : ℝ in atTop, ∀ n : ℕ, ∀ T : ℝ, ∀ M R : ℕ,
      Real.exp (T - C) ≤ M →
      Real.exp (T + spectatorStepGap BD Bz z ((2 : ℝ) ^ n) m - C) ≤ R →
      2 * naturalProductCap (T + C) * movingNaturalCutoff Bs BD Bz z m n < R ∧
      2 * movingNaturalCutoff Bs BD Bz z m n *
        naturalProductCap (T + spectatorStepGap BD Bz z ((2 : ℝ) ^ n) m + C) ≤
        movingNaturalCutoff Bs BD Bz z m (n + 1) * M := by
  filter_upwards [eventually_ge_atTop (64 : ℝ),
    eventually_gt_atTop ((20 / 3 : ℝ) * (Real.log 2 + 2 * C)),
    Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop (Real.log 4 + 2 * C))]
    with m hm hlinear hsqrt
  intro n T M R hM hR
  have hm0 : 0 ≤ m := by linarith
  have hr : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hdiag := movingCutoff_diagonal_reserve Bs BD Bz z m hBD hBz hz hm n
  have hgap : Real.log 2 + 2 * C <
      spectatorStepGap BD Bz z ((2 : ℝ) ^ n) m - movingCutoffExponent Bs BD Bz z m n := by
    nlinarith [mul_le_mul_of_nonneg_right hr hm0]
  have hs4 : Real.sqrt m ≤ Real.sqrt (4 * m) := Real.sqrt_le_sqrt (by linarith)
  have hnext : Real.log 4 + 2 * C <
      movingCutoffExponent Bs BD Bz z m (n + 1) -
        (movingCutoffExponent Bs BD Bz z m n + spectatorStepGap BD Bz z ((2 : ℝ) ^ n) m) := by
    rw [movingCutoff_frequency_reserve]
    nlinarith [Real.sqrt_nonneg (4 * m)]
  have hlog2 : Real.log 2 ≤ movingCutoffExponent Bs BD Bz z m (n + 1) := by
    have he := movingCutoffExponent_ge_reserve Bs BD Bz z m (n + 1) hBs
      (by linarith) (by linarith) hz hm0
    have hr' : 1 ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
    have hroot : 1 ≤ Real.sqrt (4 * m) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    nlinarith [Real.sqrt_nonneg (4 * m)]
  have hfloor (a : ℝ) : (naturalProductCap a : ℝ) ≤ Real.exp a :=
    Nat.floor_le (Real.exp_pos _).le
  have hV : (movingNaturalCutoff Bs BD Bz z m n : ℝ) ≤
      Real.exp (movingCutoffExponent Bs BD Bz z m n) := Nat.floor_le (Real.exp_pos _).le
  have hVnext := (natural_exp_cutoff_bounds (movingCutoffExponent Bs BD Bz z m (n + 1)) hlog2).2.2
  constructor
  · exact transfer_integer_rigidity_gap _ _ R T _ _ C (hfloor _) hV hR hgap
  · exact transfer_integer_frequency_cutoff M _ _ _ T _ _ _ C hM (hfloor _) hV hVnext
      (by linarith)

end Ostmann

end OAI

end
