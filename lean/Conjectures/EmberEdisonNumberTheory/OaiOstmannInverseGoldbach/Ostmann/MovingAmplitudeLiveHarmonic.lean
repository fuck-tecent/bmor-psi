import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedPageDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingHarmonicMassBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkMajorant
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRestoredEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternHalfLogGoodIdealIntegral
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingMaskedEnergyIntegral
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPrimeHaarError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingTemplateLiveRaw
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingProductRounding
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOriginalPrimeStatisticBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialPrimeWindow

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternEnumeration.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingPattern_enumeration (B : Type) [Fintype B] (b : B) (n : ℕ) :
    ∃ (N : Setoid (Bool × MovingSampleIndex n) → ℕ)
      (_e : ∀ s : Setoid (Bool × MovingSampleIndex n), Fin (N s + 1) ≃ B ⊕ Quotient s),
      ∀ s, N s + 1 ≤ Fintype.card B + 4 * n * 2 ^ n := by
  let N := fun s : Setoid (Bool × MovingSampleIndex n) => Fintype.card (B ⊕ Quotient s) - 1
  have hpos (s : Setoid (Bool × MovingSampleIndex n)) : 0 < Fintype.card (B ⊕ Quotient s) := by
    let : Nonempty (B ⊕ Quotient s) := ⟨Sum.inl b⟩
    exact Fintype.card_pos
  have heq (s : Setoid (Bool × MovingSampleIndex n)) :
      Fintype.card (B ⊕ Quotient s) = N s + 1 := by
    dsimp only [N]
    have hp := hpos s
    omega
  let e := fun s : Setoid (Bool × MovingSampleIndex n) => (Fintype.equivFinOfCardEq (heq s)).symm
  refine ⟨N, e, ?_⟩
  intro s
  rw [← heq s, Fintype.card_sum]
  apply Nat.add_le_add_left
  simpa only [card_movingSamplePairIndex] using Fintype.card_quotient_le s

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSelectedTemplateEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap


theorem PublishedProgressionInput.moving_selected_template_diagonal_energy
    (P : PublishedProgressionInput) (C : ℝ) (hM : MertensEstimate C)
    (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ) (hk : 0 < k) (hn : n ≤ k)
    (A Wwin Bφ Dφ c K ε : ℝ)
    (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
    (hc : 0 < c) (hK : 0 ≤ K) (hε : 0 < ε)
    (hdepth : 8 * (K + 1) ≤ (k : ℝ) ^ 3) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      let Cprior := K + 1
      ∀ (tierB : MovingRegularSlot n r₀ m → ℕ)
        (primes : Finset ℕ) (_hprimes : ∀ p ∈ primes, p.Prime) [Nonempty primes]
        (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
        (outside : List ℕ) (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
        (Dq : ∀ i, (ZMod (p i))ˣ) (sets : ∀ i, Finset (ZMod (p i)))
        (primeLo cutoff : ℕ) (tier : primes → ℕ) (X Δ hi : ℝ)
        (φ : ℝ → ℝ) (G : ℕ → ℝ)
        (active : MovingRegularSlot n r₀ m → Bool)
        (global : Finset ℕ) (Qμ : ℕ → Finset ℕ) (Qν : MovingRegularSlot n r₀ m → Finset ℕ)
        (setsReg : ∀ q : ℕ, Finset (ZMod q))
        (Jleft Jright : ℝ) (diagonal : Bool) (uG vG rG sG center : ℝ),
      let small := movingTemplateSmall n r₀ m
      let slot := movingTemplateBulk n r₀ m
      let μ := fun j => primeSubsetPrior primes (Qμ j)
      let ν := fun j => primeSubsetPrior primes (Qν j)
      let S := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
        (Real.exp ((6 / 1000 : ℝ) * L))
      let Sfreq := (transferFrequencyRange (V n)).erase 0
      Monotone V → f 0 = 0 →
      (∀ s, ‖f s‖ ≤ if s.natAbs ≤ V 0 then 1 else 0) →
      (Sfreq.card : ℝ) ≤ Real.exp (A * m) →
      (V n : ℝ) ≤ Real.exp (A * m) →
      (V 0 : ℝ) ≤ Real.exp (Δ + Real.sqrt (4 * m)) →
      0 ≤ Δ → Real.exp Δ ≤ hi → hi - Real.exp Δ ≤ Real.exp (Wwin * m) →
      1 ≤ uG → 1 ≤ rG → uG ≤ vG → rG ≤ sG → vG ≤ uG + 1 → sG ≤ rG + 1 → vG ≤ center + 1 →
      (∀ i, n ≤ tierB i) →
      0 < m → (∀ i, 3 ≤ p i) →
      (∀ i, (sets i).Nonempty) → (∀ i, (sets i).card < p i) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      (∀ x, |φ x| ≤ Bφ) → (∀ x y, |φ x - φ y| ≤ Dφ * |x - y|) →
      (∀ x, 1 ≤ |x| → φ x = 0) → S ⊆ primes →
      ((global.card + (Fintype.card (MovingRegularSlot n r₀ m) + 4 * n * 2 ^ n) + outside.length : ℕ) : ℝ) ≤ Real.exp (Cprior * L) →
      (∀ q ∈ outside, q.Prime) → (∀ j, Qν (slot j) = S \ global) →
      (∀ j, Qμ j ⊆ primes) → (∀ j, Qν j ⊆ primes) →
      (∀ j, c / Real.exp (K * L) ≤ ∑ q ∈ Qμ j, (q : ℝ)⁻¹) →
      (∀ j, c / Real.exp (K * L) ≤ ∑ q ∈ Qν j, (q : ℝ)⁻¹) →
      (∀ j q, q ∈ Qμ j → Real.exp (Real.exp ((1 / 100 : ℝ) * L)) ≤ (q : ℝ)) →
      (∀ j q, q ∈ Qν j → Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (q : ℝ)) →
      (∀ j, active (slot j) = true) →
      (∀ q ∈ outside, ∃ i, p i = q) → Function.Injective p →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ center → Real.exp ((49 / 1000 : ℝ) * L) ≤ rG →
      (∀ j, j < n → ∀ q : primes, (q : ℕ) ∈ Qμ j → tier q = j) →
      (∀ j (q : primes), (q : ℕ) ∈ Qν j → tier q = tierB j) →
      V n ≤ primeLo → V n < cutoff → cutoff ≤ primeLo →
      (primeLo : ℝ) < Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) →
      (∀ a : primes, (a : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      (∀ i, cutoff ≤ p i ∧ p i ≤ primeLo) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ j, q ∉ Qμ j) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ i, p i ≠ q) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ j, q ∉ Qν j) →
      (∀ q, q.Prime → (setsReg q).Nonempty ∧ (setsReg q).card < q) →
      ‖movingWeightedDiagonalEnergy p (fun q : primes => (q : ℕ)) outside μ ν
        childBound pivotBound V f (fun i => normalizedResidueTransform (sets i)) Dq Finset.univ
        ψ X (Real.exp Δ) hi φ G n small (bulkSlotLeaves n m slot)
        (fun s => movingTemplateExternalMultiplier primes _hprimes n r₀ m active outside
          (normalizedResidueFamily setsReg) s φ Jleft Jright diagonal) uG vG rG sG center‖ ≤
        Real.exp ((2 ^ n : ℕ) * Δ + (Real.log 12 + 1) * (2 ^ n : ℕ) * m + ε * m) +
          5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)) := by
  have hCprior : 1 ≤ K + 1 := (selected_harmonic_family_bounds c K hc hK).1
  filter_upwards [P.movingPattern_diagonal_selected_masked_priors_rate C hM ψ n r₀ k
    A Wwin Bφ Dφ c K hA hWwin hc hK hBφ hDφ,
    movingTemplateDiagonalEnergy_pattern_rate ψ n k hk hn Bφ A (K + 1) ε
      hA hCprior hε hdepth] with L hprime henergy
  dsimp only
  dsimp only at henergy
  obtain ⟨D, hD, hdiv, henergy⟩ := henergy
  intro tierB primes hprimes _ childBound pivotBound V f outside p _ Dq sets
    primeLo cutoff tier X Δ hi φ G active global Qμ Qν setsReg Jleft Jright diagonal uG vG rG sG center
    hV hf0 hf hcard hVn hV0 hΔ hhi hwindow huG hrG huvG hrsG hvG hsG hvcenter hB
    hm hp hsets hsetsp hpupper hφ hlip hφout hShell hdel hout hν hμP hνP hμmass hνmass
    hμrange hνrange hactive houtcover hinjp huBig hrBig hμtier hνtier hNlo hNcut hcutlo hloReal
    hupper hpband hdeleteμ hdeletep hdeleteν hsetsReg
  let B := MovingRegularSlot n r₀ (spectatorBulkCount k L)
  let small := movingTemplateSmall n r₀ (spectatorBulkCount k L)
  let slot := movingTemplateBulk n r₀ (spectatorBulkCount k L)
  have hsmall := movingTemplateSmall_not_bulk n r₀ (spectatorBulkCount k L)
  have hsmallLen := movingTemplateSmall_length n r₀ (spectatorBulkCount k L)
  let Sfreq := (transferFrequencyRange (V n)).erase 0
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  let j₀ : TreeLeafIndex n × Fin (spectatorBulkCount k L) :=
    ⟨Classical.choice inferInstance, ⟨0, hm⟩⟩
  obtain ⟨N, e, hNcard⟩ := movingPattern_enumeration B (slot j₀) n
  have hdel' (s) : ((global.card + (N s + 1) + outside.length : ℕ) : ℝ) ≤
      Real.exp ((K + 1) * L) := by
    exact (Nat.cast_le.mpr (Nat.add_le_add_right
      (Nat.add_le_add_left (hNcard s) global.card) outside.length)).trans hdel
  apply henergy r₀ primes hprimes p
    (fun j => primeSubsetPrior primes (Qμ j)) (fun j => primeSubsetPrior primes (Qν j))
    childBound pivotBound V f (fun i => normalizedResidueTransform (sets i)) Dq
    X Δ hi φ G active (normalizedResidueFamily setsReg) outside Jleft Jright diagonal
    uG vG rG sG center N e hV hf0 hcard hVn hV0
  intro s t
  let rep : ∀ c : Quotient s, {i : Bool × MovingSampleIndex n // Quotient.mk'' i = c} :=
    fun c => ⟨c.out, Quotient.out_eq' c⟩
  have hS : ∀ a ∈ Sfreq, a ≠ 0 := fun a ha => (Finset.mem_erase.mp ha).1
  have hN : ∀ a ∈ Sfreq, a.natAbs ≤ V n := by
    intro a ha
    exact (mem_transferFrequencyRange _ _).mp (Finset.mem_erase.mp ha).2
  have hdiv' (q : ℕ) (hq : q ≠ 0) (hsize : q ≤ (V n) ^ 2) : (q.divisors.card : ℝ) ≤ D := by
    apply hdiv q hq
    calc
      (q : ℝ) ≤ ((V n : ℕ) : ℝ) ^ 2 := by exact_mod_cast hsize
      _ ≤ (Real.exp (A * spectatorBulkCount k L)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hVn 2
      _ = Real.exp (2 * A * spectatorBulkCount k L) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have hh := hprime (Real.exp Δ) hi (Real.one_le_exp_iff.mpr hΔ) hhi hwindow
    B (Quotient s) (N s) (e s) tierB
    (fun b => frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n b t))
    Sfreq t (V n) (V 0) D small slot (fun i => Quotient.mk'' i) rep primes hprimes
    childBound pivotBound f outside p Dq sets primeLo cutoff tier X j₀ φ G global Qμ Qν
    (fun i => active (movingPatternTemplateEquiv n r₀ (spectatorBulkCount k L) (e s) i))
    (frequencyRoot n (frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n false t)))
    setsReg Jleft Jright diagonal uG vG rG sG center
    huG hrG huvG hrsG hvG hsG hvcenter (fun _ => hsmall) hB (fun _ => hsmallLen)
    rfl hS hN (fun _ a _ => hf a) hD hdiv' hm hp hsets hsetsp hpupper
    hφ hlip hφout hShell (hdel' s) hout hν hμP hνP hμmass hνmass hμrange hνrange
    (fun i hi => movingPatternTemplate_inactive_not_bulk n r₀ (spectatorBulkCount k L)
      (e s) active hactive i hi) houtcover hinjp huBig hrBig hVn hμtier hνtier hNlo hNcut hcutlo hloReal hupper hpband
    hdeleteμ hdeletep hdeleteν
    (hS _ (allFrequencyList_subtype_mem Sfreq n (frequencyPairProjection Sfreq n false t) _
      (frequencyRoot_mem_allFrequencyList n _)))
    (hN _ (allFrequencyList_subtype_mem Sfreq n (frequencyPairProjection Sfreq n false t) _
      (frequencyRoot_mem_allFrequencyList n _))) hsetsReg
  calc
    _ ≤ _ := hh
    _ ≤ _ := by
      rw [Fintype.card_prod, card_treeLeafIndex, Fintype.card_fin]
      have hw : 0 ≤ frequencyLeafWeight (pairedFrequencyLeaf Sfreq (V 0)) n t *
          ((frequencySplitList Sfreq n t).map (pairFrequencySupportBound D)).prod := by
        apply mul_nonneg
        · exact frequencyLeafWeight_nonneg _ (fun _ => by
            unfold pairedFrequencyLeaf
            split_ifs <;> norm_num) n t
        · apply List.prod_nonneg
          intro a ha
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
          exact pairFrequencySupportBound_nonneg D a
      have hκ : 0 ≤ (2 : ℝ) ^ Fintype.card (Quotient s) *
          (Real.exp ((K + 1) * L)) ^ (4 * n * 2 ^ n - Fintype.card (Quotient s)) := by positivity
      have hreserve : 0 ≤
          (((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt (Real.exp Δ)) ^ (2 ^ n) *
            Bφ ^ (2 ^ n - 1)) ^ 2) *
          ((2 : ℝ) ^ (2 ^ n * spectatorBulkCount k L) * 3 ^ (2 ^ n * spectatorBulkCount k L)) *
          (frequencyLeafWeight (pairedFrequencyLeaf Sfreq (V 0)) n t *
            ((frequencySplitList Sfreq n t).map (pairFrequencySupportBound D)).prod) *
          2 ^ (2 ^ n * spectatorBulkCount k L) := by positivity
      nlinarith only [mul_nonneg hκ hreserve]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateSupportedHarmonic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingTemplate_harmonic_diagonal_supported
    (P Pg : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPg : ∀ p ∈ Pg, p.Prime)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (F : MovingSlotState P → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (G : ℕ → ℝ)
    (cg : ℝ)
    (n r m : ℕ) (Q : MovingRegularSlot n r m → Finset ℕ)
    (u : TreeLeafIndex n × Fin 4 → P) (p : ℕ)
    (hvg : ∀ q : Pg, smoothGiantPrior Pg φ cg q ≠ 0 → V n < (q : ℕ)) (hvr : ∀ q : P, V n < (q : ℕ))
    (hsep : ∀ q : Pg, smoothGiantPrior Pg φ cg q ≠ 0 → ∀ a : P, (q : ℕ) ≠ (a : ℕ))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    let A := Pg × ((MovingRegularSlot n r m → P) × transferFrequencyRange (V n))
    let X := fun a : A => (a.1 : ℕ)
    let y := fun a : A => a.2.1
    let v := fun a : A => (a.2.2 : ℤ)
    let _ : ∀ a, Fact (X a).Prime := fun a => ⟨hPg _ a.1.property⟩
    let _ : ∀ a i, Fact (y a i : ℕ).Prime := fun a i => ⟨hP _ (y a i).property⟩
    let α := fun a : A => smoothGiantPrior Pg φ cg a.1 *
      ∏ i, primeSubsetPrior P (Q i) (y a i)
    let C := fun a : A => movingTemplateCoefficient (fun q : P => (q : ℕ)) outside μ
      childBound pivotBound V F φ G n (4 + r) m (v a)
        (movingRestoreSample n r m u (y a)) p (X a)
    let θ := fun a : A => (Real.exp (smoothGiantLogNormalizer Pg φ cg) / X a) *
      ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹) * ((∏ i, (y a i : ℕ)) : ℝ)⁻¹
    let D := p * (∏ i, (u i : ℕ)) * outside.prod
    (pivotDiagonal (fun a => X a * ∏ i, (y a i : ℕ)) v
      (fun a => (α a : ℂ) * C a *
        movingRegularTransform (movingOneGiantModuli (X a) (fun i => (y a i : ℕ)))
          (movingOneGiantFactors (X a) (fun i => (y a i : ℕ)) greg ggiant favorable) D (v a))).re ≤
      ∑ a, α a * θ a *
        ‖C a * primeProductTransform greg (D * X a) (∏ i, (y a i : ℕ)) (v a)‖ ^ 2 := by
  intro A X y v instX instY α C θ D
  let g := fun q : ℕ => Real.exp (smoothGiantLogNormalizer Pg φ cg) / q
  have hg q : 0 ≤ g q := div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _)
  have hα a : 0 ≤ α a :=
    mul_nonneg (smoothGiantPrior_nonneg Pg φ cg hφ0 a.1)
      (Finset.prod_nonneg (fun i _ => primeSubsetPrior_nonneg P (Q i) (y a i)))
  have hpoint a : α a ≤ g (X a) * ∏ i, primeSubsetPrior P (Q i) (y a i) := by
    apply mul_le_mul_of_nonneg_right _
      (Finset.prod_nonneg (fun i _ => primeSubsetPrior_nonneg P (Q i) (y a i)))
    change Real.exp (smoothGiantLogNormalizer Pg φ cg) * φ (Real.log (a.1 : ℕ) - cg) /
      (a.1 : ℕ) ≤ Real.exp (smoothGiantLogNormalizer Pg φ cg) / (a.1 : ℕ)
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (Real.exp_nonneg _) (hφ1 _)) (Nat.cast_nonneg _)
  have hrow (a b : A) (hx : X a = X b) (hy : y a = y b) (hv : v a = v b) : a = b :=
    Prod.ext (Subtype.ext hx) (Prod.ext hy (Subtype.ext hv))
  have hc a (ha : (α a : ℂ) * C a ≠ 0) : C a ≠ 0 := right_ne_zero_of_mul ha
  have hinj a (ha : (α a : ℂ) * C a ≠ 0) : Function.Injective (y a) := by
    have hs := movingTemplateCoefficient_restored_support (fun q : P => (q : ℕ)) outside μ
      childBound pivotBound V F φ G n r m (v a) u (y a) p (X a) (hc a ha)
    intro i j hij
    by_contra hne
    have hh := hs.2.2.1 (show (Sum.inr i : Unit ⊕ MovingRegularSlot n r m) ≠ .inr j from
      fun he => hne (Sum.inr.inj he))
    change (y a i : ℕ).Coprime (y a j : ℕ) at hh
    rw [hij] at hh
    exact (hP _ (y a j).property).ne_one (by simpa only [Nat.coprime_self] using hh)
  have hz a (ha : (α a : ℂ) * C a ≠ 0) : v a ≠ 0 := by
    intro he
    apply hc a ha
    simpa only [C, movingTemplateCoefficient, he] using
      movingFrequencyCoefficient_zero (fun q : P => (q : ℕ)) outside μ
        childBound pivotBound V F hF φ G n
        (treeLeafMap (List.map (movingRestoreSample n r m u (y a))) n
          (movingTemplateSmall n (4 + r) m))
        (treeLeafMap (List.map (movingRestoreSample n r m u (y a))) n
          (bulkSlotLeaves n m (movingTemplateBulk n (4 + r) m))) p (X a)
  have hsupp (a : A) (ha : (α a : ℂ) * C a ≠ 0) : smoothGiantPrior Pg φ cg a.1 ≠ 0 := by
    have ha' : α a ≠ 0 := by exact_mod_cast left_ne_zero_of_mul ha
    exact left_ne_zero_of_mul ha'
  have h := movingOneGiant_harmonic_diagonal_le P hP Q X
    (fun a => hPg _ a.1.property) y v α C hα g hg hrow hpoint hinj hz
    (fun a ha => ((mem_transferFrequencyRange _ _).mp a.2.2.property).trans_lt (hvg a.1 (hsupp a ha)))
    (fun a _ i => ((mem_transferFrequencyRange _ _).mp a.2.2.property).trans_lt (hvr (y a i)))
    (fun a b ha _ i => hsep a.1 (hsupp a ha) (y b i)) greg ggiant favorable D
  simpa only [g, θ, Nat.cast_prod] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingAmplitudeSupportedHarmonic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingAmplitude_harmonic_diagonal_supported
    (P Pg I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPg : ∀ p ∈ Pg, p.Prime)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (hμ : ∀ j a, 0 ≤ μ j a)
    (childBound pivotBound V : ℕ → ℕ)
    (F : MovingSlotState P → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (G : ℕ → ℝ)
    (n r m : ℕ) (Q : MovingRegularSlot n r m → Finset ℕ)
    (hvg : ∀ q : Pg, smoothGiantPrior Pg φ (G (n + 1)) q ≠ 0 → V n < (q : ℕ)) (hvr : ∀ q : P, V n < (q : ℕ))
    (hsep : ∀ q : Pg, smoothGiantPrior Pg φ (G (n + 1)) q ≠ 0 → ∀ a : P, (q : ℕ) ≠ (a : ℕ))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    let ρ := smoothGiantPrior Pg φ (G (n + 1))
    let ν := fun i => primeSubsetPrior P (Q i)
    let A := MovingAmplitudeIndex P Pg n r m V
    let α := fun a : A => movingAmplitudePrior Pg n r m V ρ ν a
    let θ := fun a : A =>
      (Real.exp (smoothGiantLogNormalizer Pg φ (G (n + 1))) / (a.1 : ℕ)) *
      ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹) * ((∏ i, (a.2.1 i : ℕ)) : ℝ)⁻¹
    movingAmplitudeDiagonal Subtype.val outside μ childBound pivotBound V F φ G n r m Pg I
      ρ ν greg ggiant favorable ≤
    ∑ u : TreeLeafIndex n × Fin 4 → P, (∏ i, μ n (u i)) * (∏ i, (u i : ℕ) : ℕ) *
      ∑ p ∈ I, φ (Real.log p - G (n + 1)) * ∑ a : A, α a * θ a *
        ‖movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V F φ G
          n (4 + r) m a.2.2.val (movingRestoreSample n r m u a.2.1) p a.1 *
          primeProductTransform greg (p * (∏ i, (u i : ℕ)) * outside.prod * (a.1 : ℕ))
            (∏ i, (a.2.1 i : ℕ)) a.2.2.val‖ ^ 2 := by
  intro ρ ν A α θ
  unfold movingAmplitudeDiagonal
  dsimp only
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (Finset.prod_nonneg (fun i _ => hμ n (u i))) (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (hφ0 _)
  have hd := movingTemplate_harmonic_diagonal_supported P Pg hP hPg outside μ childBound pivotBound V
    F hF φ hφ0 hφ1 G (G (n + 1)) n r m Q u p hvg hvr hsep greg ggiant favorable
  dsimp only at hd
  let : ∀ a : A, Fact (a.1 : ℕ).Prime := fun a => ⟨hPg _ a.1.property⟩
  let : ∀ a : A, ∀ i, Fact (a.2.1 i : ℕ).Prime := fun a i => ⟨hP _ (a.2.1 i).property⟩
  simpa only [movingTemplateTransferWeight, movingAmplitudePrior, movingOneGiant_transform_tagged,
    ρ, ν, α, θ, Nat.cast_prod, Function.comp_def]
    using hd

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingAmplitudeEnergyLogNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingAmplitudeRegularEnergy_bulk_log_le
    (P Pg I : Finset ℕ) (tier : P → ℕ) (k : ℕ)
    (outside : List ℕ) (cb cd : ℝ) (μ : ℕ → P → ℝ)
    (hμ0 : ∀ j a, 0 ≤ μ j a) (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x) (G : ℕ → ℝ)
    (n r m : ℕ) (hn : n < k) (Q : MovingRegularSlot n r m → Finset ℕ)
    (hsmall : ∀ j : TreeLeafIndex n × Fin r, ∀ q : P,
      primeSubsetPrior P (Q (j.1, .inl j.2)) q ≠ 0 → tier q ≠ k)
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, ∀ q : P,
      primeSubsetPrior P (Q (j.1, .inr j.2)) q ≠ 0 → tier q = k)
    (greg : ∀ q : ℕ, ZMod q → ℂ) :
    movingAmplitudeRegularEnergy P Pg I outside μ childBound pivotBound V
      (fun x s => (movingBulkLeafLogWeight Subtype.val tier k outside cb cd x.data : ℂ) * F x s)
      φ G n r m Q greg ≤
    movingAmplitudeRegularEnergy P Pg I outside μ childBound pivotBound V F φ G n r m Q greg := by
  unfold movingAmplitudeRegularEnergy
  dsimp only
  apply Finset.sum_le_sum
  intro u _
  by_cases hu : (∏ i, μ n (u i)) = 0
  · simp only [hu, zero_mul, le_refl]
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (Finset.prod_nonneg (fun i _ => hμ0 n (u i))) (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (hφ _)
  apply Finset.sum_le_sum
  intro a _
  let α := movingAmplitudePrior Pg n r m V (smoothGiantPrior Pg φ (G (n + 1)))
    (fun i => primeSubsetPrior P (Q i)) a
  have hα : 0 ≤ α := mul_nonneg (smoothGiantPrior_nonneg Pg φ (G (n + 1)) hφ a.1)
    (Finset.prod_nonneg (fun i _ => primeSubsetPrior_nonneg P (Q i) (a.2.1 i)))
  by_cases ha : α = 0
  · simp only [show movingAmplitudePrior Pg n r m V (smoothGiantPrior Pg φ (G (n + 1)))
      (fun i => primeSubsetPrior P (Q i)) a = 0 from ha, zero_mul, le_refl]
  have hν i : primeSubsetPrior P (Q i) (a.2.1 i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha) i (Finset.mem_univ i)
  apply mul_le_mul_of_nonneg_left _ hα
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact movingTemplateCoefficient_restored_bulk_log_norm_le Subtype.val tier k outside cb cd
    μ hμ childBound pivotBound V F φ G n r m a.2.2.val u hu a.2.1 hn
    (fun j => hsmall j _ (hν _)) (fun j => hbulk j _ (hν _)) p a.1

theorem movingAmplitude_harmonic_unweighted_cost_le
    (P Pg I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPg : ∀ p ∈ Pg, p.Prime)
    (tier : P → ℕ) (k : ℕ) (outside : List ℕ) (cb cd : ℝ)
    (μ : ℕ → P → ℝ) (hμ0 : ∀ j a, 0 ≤ μ j a)
    (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (G : ℕ → ℝ)
    (n r m : ℕ) (hn : n < k) (Q : MovingRegularSlot n r m → Finset ℕ)
    (hsmall : ∀ j : TreeLeafIndex n × Fin r, ∀ q : P,
      primeSubsetPrior P (Q (j.1, .inl j.2)) q ≠ 0 → tier q ≠ k)
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, ∀ q : P,
      primeSubsetPrior P (Q (j.1, .inr j.2)) q ≠ 0 → tier q = k)
    (hvg : ∀ q : Pg, V n < (q : ℕ)) (hvr : ∀ q : P, V n < (q : ℕ))
    (hsep : ∀ q : Pg, ∀ a : P, (q : ℕ) ≠ (a : ℕ))
    (Gmin : ℝ) (hX : ∀ q : Pg, Real.exp Gmin ≤ (q : ℝ))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    let Fw := fun x s =>
      (movingBulkLeafLogWeight Subtype.val tier k outside cb cd x.data : ℂ) * F x s
    let K := Real.exp (smoothGiantLogNormalizer Pg φ (G (n + 1)) - Gmin -
      (2 ^ n : ℕ) * (cb - 1)) * ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹)
    movingAmplitudeDiagonal Subtype.val outside μ childBound pivotBound V Fw φ G n r m Pg I
      (smoothGiantPrior Pg φ (G (n + 1))) (fun i => primeSubsetPrior P (Q i)) greg ggiant favorable ≤
      K * movingAmplitudeRegularEnergy P Pg I outside μ childBound pivotBound V F φ G n r m Q greg := by
  intro Fw K
  have hcost := movingAmplitude_harmonic_cost_le P Pg I hP hPg tier k outside cb cd μ hμ0 hμ
    childBound pivotBound V F hF φ hφ0 hφ1 G n r m hn Q hsmall hbulk hvg hvr hsep
    Gmin hX greg ggiant favorable
  have hK : 0 ≤ K := by
    dsimp only [K]
    apply mul_nonneg
    · exact mul_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _)
    · exact Finset.prod_nonneg (fun i _ => inv_nonneg.mpr
        (Finset.sum_nonneg (fun q _ => inv_nonneg.mpr (Nat.cast_nonneg q))))
  exact hcost.trans (mul_le_mul_of_nonneg_left
    (movingAmplitudeRegularEnergy_bulk_log_le P Pg I tier k outside cb cd μ hμ0 hμ
      childBound pivotBound V F φ hφ0 G n r m hn Q hsmall hbulk greg) hK)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingAmplitudeSupportedFullCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingAmplitude_full_harmonic_cost_supported
    (P Pg I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPg : ∀ p ∈ Pg, p.Prime)
    (tier : P → ℕ) (k : ℕ) (outside : List ℕ) (cb cd : ℝ)
    (μ : ℕ → P → ℝ) (hμ0 : ∀ j a, 0 ≤ μ j a)
    (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (G : ℕ → ℝ)
    (n r m : ℕ) (hn : n < k) (Q : MovingRegularSlot n r m → Finset ℕ)
    (hsmall : ∀ j : TreeLeafIndex n × Fin r, ∀ q : P,
      primeSubsetPrior P (Q (j.1, .inl j.2)) q ≠ 0 → tier q ≠ k)
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, ∀ q : P,
      primeSubsetPrior P (Q (j.1, .inr j.2)) q ≠ 0 → tier q = k)
    (lower : TreeLeafIndex n × Fin r → ℝ)
    (hlower : ∀ j : TreeLeafIndex n × Fin r, ∀ q : P,
      primeSubsetPrior P (Q (j.1, .inl j.2)) q ≠ 0 → Real.exp (lower j) ≤ (q : ℝ))
    (hvg : ∀ q : Pg, smoothGiantPrior Pg φ (G (n + 1)) q ≠ 0 → V n < (q : ℕ)) (hvr : ∀ q : P, V n < (q : ℕ))
    (hsep : ∀ q : Pg, smoothGiantPrior Pg φ (G (n + 1)) q ≠ 0 → ∀ a : P, (q : ℕ) ≠ (a : ℕ))
    (Gmin : ℝ) (hX : ∀ q : Pg, smoothGiantPrior Pg φ (G (n + 1)) q ≠ 0 → Real.exp Gmin ≤ (q : ℝ))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    let Fw := fun x s =>
      (movingBulkLeafLogWeight Subtype.val tier k outside cb cd x.data : ℂ) * F x s
    let K := Real.exp (smoothGiantLogNormalizer Pg φ (G (n + 1)) - Gmin -
      ((∑ j, lower j) + (2 ^ n : ℕ) * (cb - 1))) * ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹)
    movingAmplitudeDiagonal Subtype.val outside μ childBound pivotBound V Fw φ G n r m Pg I
      (smoothGiantPrior Pg φ (G (n + 1))) (fun i => primeSubsetPrior P (Q i)) greg ggiant favorable ≤
      K * movingAmplitudeRegularEnergy P Pg I outside μ childBound pivotBound V Fw φ G n r m Q greg := by
  intro Fw K
  have hFw x : Fw x 0 = 0 := by simp only [Fw, hF, mul_zero]
  have hdiag := movingAmplitude_harmonic_diagonal_supported P Pg I hP hPg outside μ hμ0
    childBound pivotBound V Fw hFw φ hφ0 hφ1 G n r m Q hvg hvr hsep greg ggiant favorable
  apply hdiag.trans
  dsimp only at hdiag ⊢
  unfold movingAmplitudeRegularEnergy
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  by_cases hu : (∏ i, μ n (u i)) = 0
  · simp only [hu, zero_mul, mul_zero, Finset.sum_const_zero, le_refl]
  have hU : 0 ≤ (∏ i, μ n (u i)) * (∏ i, (u i : ℕ) : ℕ) :=
    mul_nonneg (Finset.prod_nonneg (fun i _ => hμ0 n (u i))) (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro a _
  let α := movingAmplitudePrior Pg n r m V (smoothGiantPrior Pg φ (G (n + 1)))
    (fun i => primeSubsetPrior P (Q i)) a
  have hα : 0 ≤ α := mul_nonneg (smoothGiantPrior_nonneg Pg φ (G (n + 1)) hφ0 a.1)
    (Finset.prod_nonneg (fun i _ => primeSubsetPrior_nonneg P (Q i) (a.2.1 i)))
  by_cases ha : α = 0
  · simp only [show movingAmplitudePrior Pg n r m V (smoothGiantPrior Pg φ (G (n + 1)))
      (fun i => primeSubsetPrior P (Q i)) a = 0 from ha, zero_mul, mul_zero, le_refl]
  have hν i : primeSubsetPrior P (Q i) (a.2.1 i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha) i (Finset.mem_univ i)
  by_cases hc : movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V Fw φ G
      n (4 + r) m a.2.2.val (movingRestoreSample n r m u a.2.1) p a.1 = 0
  · simp only [hc, zero_mul, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, le_refl]
  have hcost := movingTemplate_restored_full_harmonic_cost_le Subtype.val tier
    (fun q => (hP q q.property).pos) k outside cb cd μ hμ childBound pivotBound V F φ G
    n r m a.2.2.val u hu a.2.1 hn (fun j => hsmall j _ (hν _))
    (fun j => hbulk j _ (hν _)) lower (fun j => hlower j _ (hν _)) p a.1 Q (smoothGiantLogNormalizer Pg φ (G (n + 1)))
    Gmin (hX a.1 (left_ne_zero_of_mul ha)) hc
  have hpos := mul_nonneg hU (hφ0 (Real.log p - G (n + 1)))
  have hcost' := mul_le_mul_of_nonneg_left hcost
    (mul_nonneg (mul_nonneg hpos hα) (sq_nonneg
      ‖movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V Fw φ G
        n (4 + r) m a.2.2.val (movingRestoreSample n r m u a.2.1) p a.1 *
        primeProductTransform greg (p * (∏ i, (u i : ℕ)) * outside.prod * (a.1 : ℕ))
          (∏ i, (a.2.1 i : ℕ)) a.2.2.val‖))
  dsimp only [α] at hcost'
  simp only [Nat.cast_prod] at hcost'
  dsimp only [K]
  simp only [Nat.cast_prod]
  convert hcost' using 1 <;> ring

theorem movingAmplitude_full_harmonic_unweighted_cost_supported
    (P Pg I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPg : ∀ p ∈ Pg, p.Prime)
    (tier : P → ℕ) (k : ℕ) (outside : List ℕ) (cb cd : ℝ)
    (μ : ℕ → P → ℝ) (hμ0 : ∀ j a, 0 ≤ μ j a)
    (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (G : ℕ → ℝ)
    (n r m : ℕ) (hn : n < k) (Q : MovingRegularSlot n r m → Finset ℕ)
    (hsmall : ∀ j : TreeLeafIndex n × Fin r, ∀ q : P,
      primeSubsetPrior P (Q (j.1, .inl j.2)) q ≠ 0 → tier q ≠ k)
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, ∀ q : P,
      primeSubsetPrior P (Q (j.1, .inr j.2)) q ≠ 0 → tier q = k)
    (lower : TreeLeafIndex n × Fin r → ℝ)
    (hlower : ∀ j : TreeLeafIndex n × Fin r, ∀ q : P,
      primeSubsetPrior P (Q (j.1, .inl j.2)) q ≠ 0 → Real.exp (lower j) ≤ (q : ℝ))
    (hvg : ∀ q : Pg, smoothGiantPrior Pg φ (G (n + 1)) q ≠ 0 → V n < (q : ℕ)) (hvr : ∀ q : P, V n < (q : ℕ))
    (hsep : ∀ q : Pg, smoothGiantPrior Pg φ (G (n + 1)) q ≠ 0 → ∀ a : P, (q : ℕ) ≠ (a : ℕ))
    (Gmin : ℝ) (hX : ∀ q : Pg, smoothGiantPrior Pg φ (G (n + 1)) q ≠ 0 → Real.exp Gmin ≤ (q : ℝ))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    let Fw := fun x s =>
      (movingBulkLeafLogWeight Subtype.val tier k outside cb cd x.data : ℂ) * F x s
    let K := Real.exp (smoothGiantLogNormalizer Pg φ (G (n + 1)) - Gmin -
      ((∑ j, lower j) + (2 ^ n : ℕ) * (cb - 1))) * ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹)
    movingAmplitudeDiagonal Subtype.val outside μ childBound pivotBound V Fw φ G n r m Pg I
      (smoothGiantPrior Pg φ (G (n + 1))) (fun i => primeSubsetPrior P (Q i)) greg ggiant favorable ≤
      K * movingAmplitudeRegularEnergy P Pg I outside μ childBound pivotBound V F φ G n r m Q greg := by
  intro Fw K
  have hcost := movingAmplitude_full_harmonic_cost_supported P Pg I hP hPg tier k outside cb cd μ hμ0 hμ
    childBound pivotBound V F hF φ hφ0 hφ1 G n r m hn Q hsmall hbulk lower hlower hvg hvr hsep
    Gmin hX greg ggiant favorable
  have hK : 0 ≤ K := by
    dsimp only [K]
    apply mul_nonneg
    · exact mul_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _)
    · exact Finset.prod_nonneg (fun i _ => inv_nonneg.mpr
        (Finset.sum_nonneg (fun q _ => inv_nonneg.mpr (Nat.cast_nonneg q))))
  exact hcost.trans (mul_le_mul_of_nonneg_left
    (movingAmplitudeRegularEnergy_bulk_log_le P Pg I tier k outside cb cd μ hμ0 hμ
      childBound pivotBound V F φ hφ0 G n r m hn Q hsmall hbulk greg) hK)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingMaskedOriginalIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

set_option maxHeartbeats 1600000 in
theorem movingMaskedTemplateKernel_original_integral {I : Type}
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (outside : List ℕ) (μ : ℕ → P → ℝ) (n r m : ℕ)
    (ν : MovingRegularSlot n (4 + r) m → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (H : ℝ) (u v a b center : ℝ) :
    mixedExternalAverage ν (V n) u v a b center
      (fun s x z y => (φ (z - H) : ℂ) * (φ (y - H) : ℂ) *
        (movingMaskedTemplateKernel P hP outside μ childBound pivotBound V
          (movingOriginalLeaf Subtype.val q (fun _ => f) g Dq S ψ X lo hi) φ G n r m greg
          x ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ s : ℝ)) =
    movingWeightedDiagonalEnergy q Subtype.val outside μ ν childBound pivotBound V f g Dq S
      ψ X lo hi φ G n (movingTemplateSmall n (4 + r) m)
      (bulkSlotLeaves n m (movingTemplateBulk n (4 + r) m))
      (fun s => movingTemplateExternalMultiplier P hP n (4 + r) m
        (movingRestoredActive n r m) outside greg s φ H H false) u v a b center := by
  unfold mixedExternalAverage movingWeightedDiagonalEnergy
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
      movingMaskedTemplateKernel, movingTemplateExternalMultiplier,
      movingTemplateCoefficient, giantOuterWeight, positiveLogCutoff,
      ite_eq_left hp, ite_eq_left hq, Bool.false_eq_true, ite_false, mul_one, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  · rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingProductRigidity.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

theorem movingProductFrequency_gap (T : ℕ → ℝ) (W Y m : ℝ) (n : ℕ) :
    (movingProductExponent T W n - 2 * T n) - movingProductFrequencyExponent T W Y m n =
      Y - 2 * T n - (2 : ℝ) ^ n * Real.sqrt (4 * m) := by
  unfold movingProductFrequencyExponent
  ring


theorem movingProductFrequency_rigidity_margin (T U : ℕ → ℝ) (W Z Y m R : ℝ) (n : ℕ)
    (hT : T n ≤ U n + (2 : ℝ) ^ n * R) (hR : R ≤ m / 40)
    (hideal : (3 / 20 : ℝ) * (2 : ℝ) ^ n * m ≤
      (movingProductExponent U Z n - 2 * U n) -
        movingProductFrequencyExponent U Z Y m n) :
    (1 / 10 : ℝ) * (2 : ℝ) ^ n * m ≤
      (movingProductExponent T W n - 2 * T n) -
        movingProductFrequencyExponent T W Y m n := by
  rw [movingProductFrequency_gap] at hideal ⊢
  have he := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ (2 : ℝ) ^ n)
  nlinarith only [hideal, hT, he]

theorem movingProductFrequency_prescribed_margin (G J Y Bs BD Bz L : ℝ) (k n : ℕ)
    (hn : n < k) (T : ℕ → ℝ) (W R : ℝ)
    (hbase : 2 * G + J + (movingCompensationTargets J (movingCompensationGaps k BD Bz L)).sum - Y =
      spectatorBaseGap Bs ((k : ℝ) ^ 4) (spectatorBulkCount k L))
    (hT : T n ≤ movingTargetPivotExponent G
      (movingCompensationTargets J (movingCompensationGaps k BD Bz L)) n + (2 : ℝ) ^ n * R)
    (hR : R ≤ (spectatorBulkCount k L : ℝ) / 40)
    (hBD : Bs + 1 ≤ BD) (hBz : 8 ≤ Bz) (hk : 1 ≤ (k : ℝ) ^ 4)
    (hm : 64 ≤ (spectatorBulkCount k L : ℝ)) :
    (1 / 10 : ℝ) * (2 : ℝ) ^ n * spectatorBulkCount k L ≤
      (movingProductExponent T W n - 2 * T n) -
        movingProductFrequencyExponent T W Y (spectatorBulkCount k L) n := by
  let ds := movingCompensationGaps k BD Bz L
  let ws := movingCompensationTargets J ds
  let U := movingTargetPivotExponent G ws
  let Z := 2 * G + J + ws.sum
  apply movingProductFrequency_rigidity_margin T U W Z Y (spectatorBulkCount k L) R n hT hR
  have he := movingProductExponent_target_gap G J ds n (by simpa only [ds, movingCompensationGaps_length] using hn)
  have hfreq := movingProductFrequency_prescribed G J Y Bs BD Bz L k n hn.le hbase
  change movingProductFrequencyExponent U Z Y (spectatorBulkCount k L) n = _ at hfreq
  change movingProductExponent U Z n - 2 * U n = _ at he
  rw [hfreq, he]
  have hg : (2 : ℝ) ^ n * (ds.drop n).headD 0 =
      spectatorStepGap BD Bz ((k : ℝ) ^ 4) ((2 : ℝ) ^ n) (spectatorBulkCount k L) := by
    have hs := movingProductFrequency_prescribed G J Y Bs BD Bz L k (n + 1) (by omega) hbase
    have hr := movingProductFrequency_reserve U Z Y (spectatorBulkCount k L) n
    change movingProductFrequencyExponent U Z Y (spectatorBulkCount k L) (n + 1) = _ at hs
    rw [hs, hfreq, movingCutoffExponent_succ] at hr
    linarith only [hr, he]
  rw [hg]
  exact movingCutoff_diagonal_reserve Bs BD Bz ((k : ℝ) ^ 4) (spectatorBulkCount k L)
    hBD hBz hk hm n

theorem movingProductNaturalCutoff_rigidity (T : ℕ → ℝ) (W Y m C : ℝ)
    (n P R : ℕ)
    (hP : (P : ℝ) ≤ Real.exp (T n + C))
    (hR : Real.exp (movingProductExponent T W n - T n - C) ≤ (R : ℝ))
    (hmargin : Real.log 2 + 2 * C <
      (movingProductExponent T W n - 2 * T n) - movingProductFrequencyExponent T W Y m n) :
    2 * P * movingProductNaturalCutoff T W Y m n < R := by
  apply transfer_integer_rigidity_gap P (movingProductNaturalCutoff T W Y m n) R
    (T n) (movingProductExponent T W n - 2 * T n)
    (movingProductFrequencyExponent T W Y m n) C hP
    (Nat.floor_le (Real.exp_pos _).le) _ hmargin
  convert hR using 1
  congr 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSelectedTemplateHalfLogGood.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.moving_selected_template_half_log_good_correlation
    (P : PublishedProgressionInput) (C : ℝ) (hM : MertensEstimate C)
    (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ) (hk : 0 < k)
    (A Wwin Bφ Dφ c K gain : ℝ)
    (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
    (hc : 0 < c) (hK : 0 ≤ K)
    (Dlog : ℝ) (hDlog : 0 ≤ Dlog)
    (hloglip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ Dlog * |x - y|)
    (tlog : ℕ) (htlog : tlog ≤ 4 * 2 ^ (n + 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ primeCutoff : ℕ, 3 ≤ primeCutoff ∧
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      let Cprior := K + 1
      ∀ (tierB : MovingRegularSlot (n + 2) r₀ m → ℕ)
        (primes : Finset ℕ) (_hprimes : ∀ p ∈ primes, p.Prime) [Nonempty primes]
        (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
        (outside : List ℕ) (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
        (Dq : ∀ i, (ZMod (p i))ˣ) (sets : ∀ i, Finset (ZMod (p i)))
        (β : Fin m → ℝ)
        (primeLo cutoff : ℕ) (tier : primes → ℕ) (X Δ hi : ℝ)
        (φ : ℝ → ℝ) (G : ℕ → ℝ)
        (active : MovingRegularSlot (n + 2) r₀ m → Bool)
        (perm : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m))
        (global : Finset ℕ) (Qμ : ℕ → Finset ℕ) (Qν : MovingRegularSlot (n + 2) r₀ m → Finset ℕ)
        (setsReg : ∀ q : ℕ, Finset (ZMod q))
        (Jleft Jright : ℝ) (diagonal : Bool) (uG vG rG sG center cb : ℝ)
        (logSlots : Fin tlog → List (MovingRegularSlot (n + 2) r₀ m)),
      let small := movingTemplateSmall (n + 2) r₀ m
      let slot := movingTemplateBulk (n + 2) r₀ m
      let wgt := fun (y : MovingRegularSlot (n + 2) r₀ m → primes) =>
        ((∏ j, bulkLogCutoffWeight (fun i => ((y i : ℕ) : ℝ)) cb (logSlots j) : ℝ) : ℂ)
      let μ := fun j => primeSubsetPrior primes (Qμ j)
      let ν := fun j => primeSubsetPrior primes (Qν j)
      let S := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
        (Real.exp ((6 / 1000 : ℝ) * L))
      let Sfreq := (transferFrequencyRange (V (n + 2))).erase 0
      (∀ j, (logSlots j).length ≤ m) →
      Monotone V → f 0 = 0 →
      (∀ s, ‖f s‖ ≤ 1) →
      (Sfreq.card : ℝ) ≤ Real.exp (A * m) →
      (V (n + 2) : ℝ) ≤ Real.exp (A * m) →
      0 ≤ Δ → Real.exp Δ ≤ hi → hi - Real.exp Δ ≤ Real.exp (Wwin * m) →
      1 ≤ uG → 1 ≤ rG → uG ≤ vG → rG ≤ sG → vG ≤ uG + 1 → sG ≤ rG + 1 → vG ≤ center + 1 →
      (∀ i, (n + 2) ≤ tierB i) →
      1 ≤ m → (∀ i, primeCutoff ≤ p i) →
      (∀ i, (sets i).Nonempty) → (∀ i, (sets i).card < p i) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      4 * Fintype.card (arrangementGraph m perm).ConnectedComponent ≤
        3 * Fintype.card (TreeLeafIndex (n + 2)) →
      (∀ i, (1 / 3 : ℝ) ≤ residueDensity (sets i)) →
      (∀ i, residueDensity (sets i) ≤ 2 / 3) →
      (∀ i, 2 * β i ≤ ε) →
      (∀ i (χ : MulChar (ZMod (p i)) ℂ), χ ≠ 1 → ∀ a : ZMod (p i),
        ‖((sets i).card : ℂ)⁻¹ * ∑ x ∈ sets i, χ⁻¹ (-a - x)‖ ≤ β i) →
      (∀ x, |φ x| ≤ Bφ) → (∀ x y, |φ x - φ y| ≤ Dφ * |x - y|) →
      (∀ x, 1 ≤ |x| → φ x = 0) → S ⊆ primes →
      ((global.card + (Fintype.card (MovingRegularSlot (n + 2) r₀ m) + 4 * (n + 2) * 2 ^ (n + 2)) + outside.length : ℕ) : ℝ) ≤ Real.exp (Cprior * L) →
      (∀ q ∈ outside, q.Prime) → (∀ j, Qν (slot j) = S \ global) →
      (∀ j, Qμ j ⊆ primes) → (∀ j, Qν j ⊆ primes) →
      (∀ j, c / Real.exp (K * L) ≤ ∑ q ∈ Qμ j, (q : ℝ)⁻¹) →
      (∀ j, c / Real.exp (K * L) ≤ ∑ q ∈ Qν j, (q : ℝ)⁻¹) →
      (∀ j q, q ∈ Qμ j → Real.exp (Real.exp ((1 / 100 : ℝ) * L)) ≤ (q : ℝ)) →
      (∀ j q, q ∈ Qν j → Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (q : ℝ)) →
      (∀ j, active (slot j) = true) →
      (∀ q ∈ outside, ∃ i, p i = q) → Function.Injective p →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ center → Real.exp ((49 / 1000 : ℝ) * L) ≤ rG →
      (∀ j, j < (n + 2) → ∀ q : primes, (q : ℕ) ∈ Qμ j → tier q = j) →
      (∀ j (q : primes), (q : ℕ) ∈ Qν j → tier q = tierB j) →
      V (n + 2) ≤ primeLo → V (n + 2) < cutoff → cutoff ≤ primeLo →
      (primeLo : ℝ) < Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) →
      (∀ a : primes, (a : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      (∀ i, cutoff ≤ p i ∧ p i ≤ primeLo) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ j, q ∉ Qμ j) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ i, p i ≠ q) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ j, q ∉ Qν j) →
      (∀ z, selectedPageZero P (bulkProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ i, p i ≠ q) →
      (∀ q, q.Prime → (setsReg q).Nonempty ∧ (setsReg q).card < q) →
      ‖movingWeightedMatchedCorrelation p (fun q : primes => (q : ℕ)) outside μ ν
        childBound pivotBound V f (fun i => normalizedResidueTransform (sets i)) Dq Finset.univ
        ψ X (Real.exp Δ) hi φ G (n + 2) small (movingPatternBulkLeaves (n + 2) m slot perm)
        (fun s y x z => wgt y * movingTemplateExternalMultiplier primes _hprimes (n + 2) r₀ m active outside
          (normalizedResidueFamily setsReg) s φ Jleft Jright diagonal y x z) uG vG rG sG center‖ ≤
        Real.exp (-gain * m) + 5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)) := by
  have hCprior : 1 ≤ K + 1 := (selected_harmonic_family_bounds c K hc hK).1
  obtain ⟨ε, hε, hε1, primeCutoff, hpc, hprime⟩ :=
    P.movingPattern_half_log_good_selected_masked_priors_rate C hM ψ n r₀ k A Wwin Bφ Dφ c K
      (goodPatternGain (n + 2) (K + 1) A gain) hA hWwin hc hK hBφ hDφ
      Dlog hDlog hloglip tlog htlog
  refine ⟨ε, hε, hε1, primeCutoff, hpc, ?_⟩
  filter_upwards [hprime, movingTemplateLogFamilyMatchedCorrelation_pattern_rate ψ (n + 2) k hk
    A (K + 1) gain hA hCprior] with L hprime hcorr
  dsimp only at hcorr ⊢
  intro tierB primes hprimes _ childBound pivotBound V f outside p _ Dq sets β
    primeLo cutoff tier X Δ hi φ G active perm global Qμ Qν setsReg Jleft Jright diagonal uG vG rG sG center cb logSlots
    hslots hV hf0 hf hcard hVn hΔ hhi hwindow huG hrG huvG hrsG hvG hsG hvcenter hB
    hm hp hsets hsetsp hpupper hgood hdlo hdhi hβ hbias hφ hlip hφout hShell hdel hout hν hμP hνP hμmass hνmass
    hμrange hνrange hactive houtcover hinjp huBig hrBig hμtier hνtier hNlo hNcut hcutlo hloReal
    hupper hpband hdeleteμ hdeletep hdeleteν hdeletebulk hsetsReg
  let m := spectatorBulkCount k L
  let B := MovingRegularSlot (n + 2) r₀ m
  let small := movingTemplateSmall (n + 2) r₀ m
  let slot := movingTemplateBulk (n + 2) r₀ m
  have hsmall := movingTemplateSmall_not_bulk (n + 2) r₀ m
  have hsmallLen := bulkSlotLeaves_length (n + 2) r₀ (fun j : TreeLeafIndex (n + 2) × Fin r₀ => ((j.1, Sum.inl j.2) : B))
  let Sfreq := (transferFrequencyRange (V (n + 2))).erase 0
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex (n + 2))
  let j₀ : TreeLeafIndex (n + 2) × Fin (spectatorBulkCount k L) :=
    ⟨Classical.choice inferInstance, ⟨0, by omega⟩⟩
  obtain ⟨N, e, hNcard⟩ := movingPattern_enumeration B (slot j₀) (n + 2)
  have hdel' (s) : ((global.card + (N s + 1) + outside.length : ℕ) : ℝ) ≤
      Real.exp ((K + 1) * L) := by
    exact (Nat.cast_le.mpr (Nat.add_le_add_right
      (Nat.add_le_add_left (hNcard s) global.card) outside.length)).trans hdel
  apply hcorr r₀ primes hprimes p
    (fun j => primeSubsetPrior primes (Qμ j)) (fun j => primeSubsetPrior primes (Qν j))
    childBound pivotBound V f (fun i => normalizedResidueTransform (sets i)) Dq
    X Δ hi φ G active perm (normalizedResidueFamily setsReg) outside Jleft Jright diagonal
    uG vG rG sG center cb tlog logSlots N e hV hf0 hcard
  intro s t
  let rep : ∀ c : Quotient s, {i : Bool × MovingSampleIndex (n + 2) // Quotient.mk'' i = c} :=
    fun c => ⟨c.out, Quotient.out_eq' c⟩
  have hS : ∀ a ∈ Sfreq, a ≠ 0 := fun a ha => (Finset.mem_erase.mp ha).1
  have hN : ∀ a ∈ Sfreq, a.natAbs ≤ V (n + 2) := by
    intro a ha
    exact (mem_transferFrequencyRange _ _).mp (Finset.mem_erase.mp ha).2
  have hh := hprime (Real.exp Δ) hi (Real.one_le_exp_iff.mpr hΔ) hhi hwindow
    B (Quotient s) (N s) (e s) tierB
    (fun b => frequencyTreeMap Subtype.val (n + 2) (frequencyPairProjection Sfreq (n + 2) b t))
    Sfreq t (V (n + 2)) small slot perm (fun i => Quotient.mk'' i) rep primes hprimes
    childBound pivotBound f outside p Dq sets β primeLo cutoff tier X j₀ φ G global Qμ Qν
    (fun j => (logSlots j).map
      (fun i => (e s).symm (.inl i))) cb
    (fun i => active (movingPatternTemplateEquiv (n + 2) r₀ m (e s) i))
    (frequencyRoot (n + 2) (frequencyTreeMap Subtype.val (n + 2) (frequencyPairProjection Sfreq (n + 2) false t)))
    setsReg Jleft Jright diagonal uG vG rG sG center
    (fun j => by
      rw [List.length_map]
      exact (hslots j).trans (by nlinarith only [Nat.one_le_pow (n + 2) 2 (by omega)]))
    huG hrG huvG hrsG hvG hsG hvcenter (fun _ => hsmall) hB (fun _ => hsmallLen)
    rfl hS hN hf hm hp hsets hsetsp hpupper hgood hdlo hdhi hβ hbias
    hφ hlip hφout hShell (hdel' s) hout hν hμP hνP hμmass hνmass hμrange hνrange
    (fun i hi => movingPatternTemplate_inactive_not_bulk (n + 2) r₀ m (e s) active hactive i hi)
    houtcover hinjp huBig hrBig hVn hμtier hνtier hNlo hNcut hcutlo hloReal hupper hpband
    hdeleteμ hdeletep hdeleteν hdeletebulk
    (hS _ (allFrequencyList_subtype_mem Sfreq (n + 2) (frequencyPairProjection Sfreq (n + 2) false t) _
      (frequencyRoot_mem_allFrequencyList (n + 2) _)))
    (hN _ (allFrequencyList_subtype_mem Sfreq (n + 2) (frequencyPairProjection Sfreq (n + 2) false t) _
      (frequencyRoot_mem_allFrequencyList (n + 2) _))) hsetsReg
  simpa only [add_assoc] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSelectedInitialSymmetrization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.moving_selected_initial_symmetrized_energy
    (P : PublishedProgressionInput) (C : ℝ) (hM : MertensEstimate C)
    (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ) (hk : 0 < k) (hn : n + 2 ≤ k)
    (A Wwin Bφ Dφ c K εdiag gain : ℝ)
    (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
    (hc : 0 < c) (hK : 0 ≤ K) (hεdiag : 0 < εdiag)
    (hdepth : 8 * (K + 1) ≤ (k : ℝ) ^ 3)
    (Dlog : ℝ) (hDlog : 0 ≤ Dlog)
    (hloglip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ Dlog * |x - y|) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ primeCutoff : ℕ, 3 ≤ primeCutoff ∧
    ∀ᶠ L : ℝ in atTop, ∀ b : ℕ, spectatorBulkCount k L = b + b →
      let m := b + b
      let Cprior := K + 1
      ∀ (tierB : MovingRegularSlot (n + 2) r₀ m → ℕ)
        (primes : Finset ℕ) (_hprimes : ∀ p ∈ primes, p.Prime) [Nonempty primes]
        (d r : ℕ) (sl sr : Fin d → primes) (fallback : primes)
        (childBound pivotBound V : ℕ → ℕ)
        (outside : List ℕ) (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
        (Dq : ∀ i, (ZMod (p i))ˣ) (sets : ∀ i, Finset (ZMod (p i)))
        (β : Fin m → ℝ)
        (primeLo cutoff : ℕ) (tier : primes → ℕ) (X Δ hi : ℝ)
        (φ : ℝ → ℝ) (G : ℕ → ℝ)
        (active : MovingRegularSlot (n + 2) r₀ m → Bool)
        (global : Finset ℕ) (Qμ : ℕ → Finset ℕ) (Qν : MovingRegularSlot (n + 2) r₀ m → Finset ℕ)
        (setsReg : ∀ q : ℕ, Finset (ZMod q))
        (Jleft Jright : ℝ) (diagonal : Bool) (uG vG rG sG center cb cd : ℝ),
      let slot := movingTemplateBulk (n + 2) r₀ m
      let μ := fun j => primeSubsetPrior primes (Qμ j)
      let ν := fun j => primeSubsetPrior primes (Qν j)
      let S := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
        (Real.exp ((6 / 1000 : ℝ) * L))
      let Sfreq := (transferFrequencyRange (V (n + 2))).erase 0
      r₀ + 4 * (n + 2) = r + r →
      Monotone V →
      (Sfreq.card : ℝ) ≤ Real.exp (A * m) →
      (V (n + 2) : ℝ) ≤ Real.exp (A * m) →
      (V 0 : ℝ) ≤ Real.exp (Δ + Real.sqrt (4 * m)) →
      0 ≤ Δ → Real.exp Δ ≤ hi → hi - Real.exp Δ ≤ Real.exp (Wwin * m) →
      1 ≤ uG → 1 ≤ rG → uG ≤ vG → rG ≤ sG → vG ≤ uG + 1 → sG ≤ rG + 1 → vG ≤ center + 1 →
      (∀ i, (n + 2) ≤ tierB i) →
      1 ≤ m → (∀ i, primeCutoff ≤ p i) →
      (∀ i, (sets i).Nonempty) → (∀ i, (sets i).card < p i) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      (∀ i, (1 / 3 : ℝ) ≤ residueDensity (sets i)) →
      (∀ i, residueDensity (sets i) ≤ 2 / 3) →
      (∀ i, 2 * β i ≤ ε) →
      (∀ i (χ : MulChar (ZMod (p i)) ℂ), χ ≠ 1 → ∀ a : ZMod (p i),
        ‖((sets i).card : ℂ)⁻¹ * ∑ x ∈ sets i, χ⁻¹ (-a - x)‖ ≤ β i) →
      (∀ x, 0 ≤ φ x) → (∀ x, |φ x| ≤ Bφ) → (∀ x y, |φ x - φ y| ≤ Dφ * |x - y|) →
      (∀ x, 1 ≤ |x| → φ x = 0) → S ⊆ primes →
      ((global.card + (Fintype.card (MovingRegularSlot (n + 2) r₀ m) + 4 * (n + 2) * 2 ^ (n + 2)) + outside.length : ℕ) : ℝ) ≤ Real.exp (Cprior * L) →
      (∀ q ∈ outside, q.Prime) → (∀ j, Qν (slot j) = S \ global) →
      (∀ j, Qμ j ⊆ primes) → (∀ j, Qν j ⊆ primes) →
      (∀ j, c / Real.exp (K * L) ≤ ∑ q ∈ Qμ j, (q : ℝ)⁻¹) →
      (∀ j, c / Real.exp (K * L) ≤ ∑ q ∈ Qν j, (q : ℝ)⁻¹) →
      (∀ j q, q ∈ Qμ j → Real.exp (Real.exp ((1 / 100 : ℝ) * L)) ≤ (q : ℝ)) →
      (∀ j q, q ∈ Qν j → Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (q : ℝ)) →
      (∀ j, active (slot j) = true) →
      (∀ q ∈ outside, ∃ i, p i = q) → Function.Injective p →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ center → Real.exp ((49 / 1000 : ℝ) * L) ≤ rG →
      (∀ j, j < n + 2 → ∀ q : primes, (q : ℕ) ∈ Qμ j → tier q = j) →
      (∀ j (q : primes), (q : ℕ) ∈ Qν j → tier q = tierB j) →
      V (n + 2) ≤ primeLo → V (n + 2) < cutoff → cutoff ≤ primeLo →
      (primeLo : ℝ) < Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) →
      (∀ a : primes, (a : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      (∀ i, cutoff ≤ p i ∧ p i ≤ primeLo) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ j, q ∉ Qμ j) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ i, p i ≠ q) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ j, q ∉ Qν j) →
      (∀ z, selectedPageZero P (bulkProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ i, p i ≠ q) →
      (∀ q, q.Prime → (setsReg q).Nonempty ∧ (setsReg q).card < q) →
      ‖movingTemplateMaskedSymmetrizedEnergy primes _hprimes outside μ childBound pivotBound V
        (movingOriginalLeaf Subtype.val p
          (initialMovingDataCutoff Subtype.val b d r cb cd sl sr fallback)
          (fun i => normalizedResidueTransform (sets i)) Dq Finset.univ ψ X (Real.exp Δ) hi)
        φ G (n + 2) r₀ m ν active (normalizedResidueFamily setsReg)
        Jleft Jright diagonal uG vG rG sG center‖ ≤
      (((2 ^ (n + 2) + 1) * (2 ^ (n + 2)) ^ (2 * 2 ^ (n + 2)) : ℕ) : ℝ) *
        Real.exp ((2 ^ (n + 2) : ℝ) * m *
          (-(3 / 4 : ℝ) * Real.log (2 ^ (n + 2) : ℕ) + 5 / 4)) *
        (Real.exp ((2 ^ (n + 2) : ℕ) * Δ +
          (Real.log 12 + 1) * (2 ^ (n + 2) : ℕ) * m + εdiag * m) +
            5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L))) +
        Real.exp (-gain * m) + 5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)) := by
  obtain ⟨ε, hε, hε1, primeCutoff, hpc, hgood⟩ :=
    P.moving_selected_template_half_log_good_correlation C hM ψ n r₀ k hk A Wwin Bφ Dφ c K gain
      hA hWwin hBφ hDφ hc hK Dlog hDlog hloglip
      ((2 ^ (n + 2) + 2 ^ (n + 2)) + (2 ^ (n + 2) + 2 ^ (n + 2))) (by omega)
  refine ⟨ε, hε, hε1, primeCutoff, hpc, ?_⟩
  filter_upwards [hgood, P.moving_selected_template_diagonal_energy C hM ψ (n + 2) r₀ k hk hn
    A Wwin Bφ Dφ c K εdiag hA hWwin hBφ hDφ hc hK hεdiag hdepth] with L hg hd
  intro b hsize
  rw [hsize] at hg hd
  dsimp only at hg hd ⊢
  intro tierB primes hprimes _ d r sl sr fallback childBound pivotBound V outside p _ Dq sets β
    primeLo cutoff tier X Δ hi φ G active global Qμ Qν setsReg Jleft Jright diagonal uG vG rG sG center cb cd
    hlen hV hcard hVn hV0 hΔ hhi hwindow huG hrG huvG hrsG hvG hsG hvcenter hB
    hm hp hsets hsetsp hpupper hdlo hdhi hβ hbias hφpos hφ hlip hφout hShell hdel hout hν hμP hνP hμmass hνmass
    hμrange hνrange hactive houtcover hinjp huBig hrBig hμtier hνtier hNlo hNcut hcutlo hloReal
    hupper hpband hdeleteμ hdeletep hdeleteν hdeletebulk hsetsReg
  let m := b + b
  let μ := fun j => primeSubsetPrior primes (Qμ j)
  let ν := fun j => primeSubsetPrior primes (Qν j)
  have hlocal := hμtier
  let f : ℤ → ℂ := fun s => if s = 0 then 0 else 1
  have hf0 : f 0 = 0 := by simp [f]
  have hfnorm (s : ℤ) : ‖f s‖ ≤ 1 := by simp only [f]; split_ifs <;> simp
  have hdiagonal := hd tierB primes hprimes childBound pivotBound V (movingCompactLeaf (V 0)) outside p Dq sets
    primeLo cutoff tier X Δ hi φ G active global Qμ Qν setsReg Jleft Jright diagonal uG vG rG sG center
    hV (movingCompactLeaf_zero _) (movingCompactLeaf_norm _) hcard hVn hV0 hΔ hhi hwindow huG hrG huvG hrsG hvG hsG hvcenter hB
    (by omega) (fun i => hpc.trans (hp i)) hsets hsetsp hpupper hφ hlip hφout hShell hdel hout hν hμP hνP hμmass hνmass
    hμrange hνrange hactive houtcover hinjp huBig hrBig hlocal hνtier hNlo hNcut hcutlo hloReal
    hupper hpband hdeleteμ hdeletep hdeleteν hsetsReg
  change ‖mixedExternalAverage ν (V (n + 2)) uG vG rG sG center
    (fun s y x z =>
      (‖movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V
        (movingOriginalLeaf Subtype.val p (fun _ => movingCompactLeaf (V 0))
          (fun i => normalizedResidueTransform (sets i)) Dq Finset.univ ψ X (Real.exp Δ) hi)
        φ G (n + 2) r₀ m s y ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊‖ ^ 2 : ℂ) *
        movingTemplateExternalMultiplier primes hprimes (n + 2) r₀ m active outside
          (normalizedResidueFamily setsReg) s φ Jleft Jright diagonal y x z)‖ ≤ _ at hdiagonal
  rw [← movingTemplate_compact_energy Subtype.val p outside μ childBound pivotBound V
    (fun i => normalizedResidueTransform (sets i)) Dq Finset.univ ψ X (Real.exp Δ) hi φ G
    (n + 2) r₀ m ν
    (fun s y x z => movingTemplateExternalMultiplier primes hprimes (n + 2) r₀ m active outside
      (normalizedResidueFamily setsReg) s φ Jleft Jright diagonal y x z)
    uG vG rG sG center] at hdiagonal
  let slot := movingTemplateBulk (n + 2) r₀ m
  let slots (perm : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m)) (side : Bool) :=
    if side then slot ∘ perm.symm else (slot : _ → _)
  have hpairs (perm : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m))
      (hperm : 4 * Fintype.card (arrangementGraph m perm).ConnectedComponent ≤
        3 * Fintype.card (TreeLeafIndex (n + 2))) :=
    hg tierB primes hprimes childBound pivotBound V f outside p Dq sets β
      primeLo cutoff tier X Δ hi φ G active perm global Qμ Qν setsReg Jleft Jright diagonal uG vG rG sG center cb (initialPairedHalfLogSlots (n + 2) b (slots perm))
      (fun j => (initialPairedHalfLogSlots_length _ _ _ j).trans (by omega)) hV hf0 hfnorm hcard hVn hΔ hhi hwindow huG hrG huvG hrsG hvG hsG hvcenter hB
      hm hp hsets hsetsp hpupper hperm hdlo hdhi hβ hbias hφ hlip hφout hShell hdel hout hν hμP hνP hμmass hνmass
      hμrange hνrange hactive houtcover hinjp huBig hrBig hlocal hνtier hNlo hNcut hcutlo hloReal
      hupper hpband hdeleteμ hdeletep hdeleteν hdeletebulk hsetsReg
  have h := movingTemplate_initial_symmetrized_energy_bound primes hprimes (n + 2) r₀ b d r hm hlen
    cb cd sl sr fallback outside μ ν (fun j q => primeSubsetPrior_nonneg primes (Qν j) q)
    (fun j l => by dsimp only [ν]; rw [hν j, hν l])
    p (fun i => normalizedResidueTransform (sets i)) Dq childBound pivotBound V ψ X (Real.exp Δ) hi
    φ hφpos G active hactive (normalizedResidueFamily setsReg) Jleft Jright diagonal uG vG rG sG center _ _
    (by positivity) (by positivity) hdiagonal hpairs
  simpa only [add_assoc] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateLiveHarmonic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingTemplate_harmonic_diagonal_live
    (P Pg : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPg : ∀ p ∈ Pg, p.Prime)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (F : MovingSlotState P → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (G : ℕ → ℝ)
    (cg : ℝ)
    (n r m : ℕ) (Q : MovingRegularSlot n r m → Finset ℕ)
    (u : TreeLeafIndex n × Fin 4 → P) (p : ℕ)
    (hvg : ∀ q : Pg, smoothGiantPrior Pg φ cg q ≠ 0 → V n < (q : ℕ)) (hvr : ∀ i (q : P), primeSubsetPrior P (Q i) q ≠ 0 → V n < (q : ℕ))
    (hsep : ∀ q : Pg, smoothGiantPrior Pg φ cg q ≠ 0 →
      ∀ i (a : P), primeSubsetPrior P (Q i) a ≠ 0 → (q : ℕ) ≠ (a : ℕ))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    let A := Pg × ((MovingRegularSlot n r m → P) × transferFrequencyRange (V n))
    let X := fun a : A => (a.1 : ℕ)
    let y := fun a : A => a.2.1
    let v := fun a : A => (a.2.2 : ℤ)
    let _ : ∀ a, Fact (X a).Prime := fun a => ⟨hPg _ a.1.property⟩
    let _ : ∀ a i, Fact (y a i : ℕ).Prime := fun a i => ⟨hP _ (y a i).property⟩
    let α := fun a : A => smoothGiantPrior Pg φ cg a.1 *
      ∏ i, primeSubsetPrior P (Q i) (y a i)
    let C := fun a : A => movingTemplateCoefficient (fun q : P => (q : ℕ)) outside μ
      childBound pivotBound V F φ G n (4 + r) m (v a)
        (movingRestoreSample n r m u (y a)) p (X a)
    let θ := fun a : A => (Real.exp (smoothGiantLogNormalizer Pg φ cg) / X a) *
      ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹) * ((∏ i, (y a i : ℕ)) : ℝ)⁻¹
    let D := p * (∏ i, (u i : ℕ)) * outside.prod
    (pivotDiagonal (fun a => X a * ∏ i, (y a i : ℕ)) v
      (fun a => (α a : ℂ) * C a *
        movingRegularTransform (movingOneGiantModuli (X a) (fun i => (y a i : ℕ)))
          (movingOneGiantFactors (X a) (fun i => (y a i : ℕ)) greg ggiant favorable) D (v a))).re ≤
      ∑ a, α a * θ a *
        ‖C a * primeProductTransform greg (D * X a) (∏ i, (y a i : ℕ)) (v a)‖ ^ 2 := by
  intro A X y v instX instY α C θ D
  let g := fun q : ℕ => Real.exp (smoothGiantLogNormalizer Pg φ cg) / q
  have hg q : 0 ≤ g q := div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _)
  have hα a : 0 ≤ α a :=
    mul_nonneg (smoothGiantPrior_nonneg Pg φ cg hφ0 a.1)
      (Finset.prod_nonneg (fun i _ => primeSubsetPrior_nonneg P (Q i) (y a i)))
  have hpoint a : α a ≤ g (X a) * ∏ i, primeSubsetPrior P (Q i) (y a i) := by
    apply mul_le_mul_of_nonneg_right _
      (Finset.prod_nonneg (fun i _ => primeSubsetPrior_nonneg P (Q i) (y a i)))
    change Real.exp (smoothGiantLogNormalizer Pg φ cg) * φ (Real.log (a.1 : ℕ) - cg) /
      (a.1 : ℕ) ≤ Real.exp (smoothGiantLogNormalizer Pg φ cg) / (a.1 : ℕ)
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (Real.exp_nonneg _) (hφ1 _)) (Nat.cast_nonneg _)
  have hrow (a b : A) (hx : X a = X b) (hy : y a = y b) (hv : v a = v b) : a = b :=
    Prod.ext (Subtype.ext hx) (Prod.ext hy (Subtype.ext hv))
  have hc a (ha : (α a : ℂ) * C a ≠ 0) : C a ≠ 0 := right_ne_zero_of_mul ha
  have hinj a (ha : (α a : ℂ) * C a ≠ 0) : Function.Injective (y a) := by
    have hs := movingTemplateCoefficient_restored_support (fun q : P => (q : ℕ)) outside μ
      childBound pivotBound V F φ G n r m (v a) u (y a) p (X a) (hc a ha)
    intro i j hij
    by_contra hne
    have hh := hs.2.2.1 (show (Sum.inr i : Unit ⊕ MovingRegularSlot n r m) ≠ .inr j from
      fun he => hne (Sum.inr.inj he))
    change (y a i : ℕ).Coprime (y a j : ℕ) at hh
    rw [hij] at hh
    exact (hP _ (y a j).property).ne_one (by simpa only [Nat.coprime_self] using hh)
  have hz a (ha : (α a : ℂ) * C a ≠ 0) : v a ≠ 0 := by
    intro he
    apply hc a ha
    simpa only [C, movingTemplateCoefficient, he] using
      movingFrequencyCoefficient_zero (fun q : P => (q : ℕ)) outside μ
        childBound pivotBound V F hF φ G n
        (treeLeafMap (List.map (movingRestoreSample n r m u (y a))) n
          (movingTemplateSmall n (4 + r) m))
        (treeLeafMap (List.map (movingRestoreSample n r m u (y a))) n
          (bulkSlotLeaves n m (movingTemplateBulk n (4 + r) m))) p (X a)
  have hsupp (a : A) (ha : (α a : ℂ) * C a ≠ 0) : smoothGiantPrior Pg φ cg a.1 ≠ 0 := by
    have ha' : α a ≠ 0 := by exact_mod_cast left_ne_zero_of_mul ha
    exact left_ne_zero_of_mul ha'
  have hregular (a : A) (ha : (α a : ℂ) * C a ≠ 0) (i) :
      primeSubsetPrior P (Q i) (y a i) ≠ 0 := by
    have ha' : α a ≠ 0 := by exact_mod_cast left_ne_zero_of_mul ha
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha') i (Finset.mem_univ i)
  have h := movingOneGiant_harmonic_diagonal_le P hP Q X
    (fun a => hPg _ a.1.property) y v α C hα g hg hrow hpoint hinj hz
    (fun a ha => ((mem_transferFrequencyRange _ _).mp a.2.2.property).trans_lt (hvg a.1 (hsupp a ha)))
    (fun a ha i => ((mem_transferFrequencyRange _ _).mp a.2.2.property).trans_lt
      (hvr i (y a i) (hregular a ha i)))
    (fun a b ha hb i => hsep a.1 (hsupp a ha) i (y b i) (hregular b hb i)) greg ggiant favorable D
  simpa only [g, θ, Nat.cast_prod] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingAmplitudeLiveHarmonic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingAmplitude_harmonic_diagonal_live
    (P Pg I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPg : ∀ p ∈ Pg, p.Prime)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (hμ : ∀ j a, 0 ≤ μ j a)
    (childBound pivotBound V : ℕ → ℕ)
    (F : MovingSlotState P → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (G : ℕ → ℝ)
    (n r m : ℕ) (Q : MovingRegularSlot n r m → Finset ℕ)
    (hvg : ∀ q : Pg, smoothGiantPrior Pg φ (G (n + 1)) q ≠ 0 → V n < (q : ℕ)) (hvr : ∀ i (q : P), primeSubsetPrior P (Q i) q ≠ 0 → V n < (q : ℕ))
    (hsep : ∀ q : Pg, smoothGiantPrior Pg φ (G (n + 1)) q ≠ 0 →
      ∀ i (a : P), primeSubsetPrior P (Q i) a ≠ 0 → (q : ℕ) ≠ (a : ℕ))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    let ρ := smoothGiantPrior Pg φ (G (n + 1))
    let ν := fun i => primeSubsetPrior P (Q i)
    let A := MovingAmplitudeIndex P Pg n r m V
    let α := fun a : A => movingAmplitudePrior Pg n r m V ρ ν a
    let θ := fun a : A =>
      (Real.exp (smoothGiantLogNormalizer Pg φ (G (n + 1))) / (a.1 : ℕ)) *
      ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹) * ((∏ i, (a.2.1 i : ℕ)) : ℝ)⁻¹
    movingAmplitudeDiagonal Subtype.val outside μ childBound pivotBound V F φ G n r m Pg I
      ρ ν greg ggiant favorable ≤
    ∑ u : TreeLeafIndex n × Fin 4 → P, (∏ i, μ n (u i)) * (∏ i, (u i : ℕ) : ℕ) *
      ∑ p ∈ I, φ (Real.log p - G (n + 1)) * ∑ a : A, α a * θ a *
        ‖movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V F φ G
          n (4 + r) m a.2.2.val (movingRestoreSample n r m u a.2.1) p a.1 *
          primeProductTransform greg (p * (∏ i, (u i : ℕ)) * outside.prod * (a.1 : ℕ))
            (∏ i, (a.2.1 i : ℕ)) a.2.2.val‖ ^ 2 := by
  intro ρ ν A α θ
  unfold movingAmplitudeDiagonal
  dsimp only
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (Finset.prod_nonneg (fun i _ => hμ n (u i))) (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (hφ0 _)
  have hd := movingTemplate_harmonic_diagonal_live P Pg hP hPg outside μ childBound pivotBound V
    F hF φ hφ0 hφ1 G (G (n + 1)) n r m Q u p hvg hvr hsep greg ggiant favorable
  dsimp only at hd
  let : ∀ a : A, Fact (a.1 : ℕ).Prime := fun a => ⟨hPg _ a.1.property⟩
  let : ∀ a : A, ∀ i, Fact (a.2.1 i : ℕ).Prime := fun a i => ⟨hP _ (a.2.1 i).property⟩
  simpa only [movingTemplateTransferWeight, movingAmplitudePrior, movingOneGiant_transform_tagged,
    ρ, ν, α, θ, Nat.cast_prod, Function.comp_def]
    using hd

end Ostmann

end OAI

end
