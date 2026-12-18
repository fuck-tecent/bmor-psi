import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternWeightedMatchedRanges
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternHalfLogGoodIdealIntegral
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingTemplateSymmetrizedDiagonal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPrimeHaarError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.IntervalArithmeticStep
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingIntegerRanges
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularOffDiagonal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkMajorant
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRestoredEnergy

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternHalfLogGoodArithmetic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.movingPattern_half_log_original_good_arithmetic_rate
    (P : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A Wwin Bφ Dφ F Cmass gain : ℝ)
    (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (hF : 0 ≤ F) (hCmass : 1 ≤ Cmass)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
    (Dlog : ℝ) (hDlog : 0 ≤ Dlog)
    (hloglip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ Dlog * |x - y|)
    (tlog : ℕ) (htlog : tlog ≤ 4 * 2 ^ (n + 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ primeCutoff : ℕ, 3 ≤ primeCutoff ∧
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (lo hi : ℝ) (_hlo : 1 ≤ lo) (_hhi : lo ≤ hi),
      hi - lo ≤ Real.exp (Wwin * m) →
      ∀ (Bidx Cidx : Type) [Fintype Bidx] [Fintype Cidx] (Cell : Type) [Fintype Cell] (N : ℕ)
        (e : Fin (N + 1) ≃ Bidx ⊕ Cidx) (tierB : Bidx → ℕ) (tierC : Cidx → ℕ)
        (t : Bool → FrequencyTree ℤ (n + 2))
        (Sfreq : Finset ℤ) (ft : FrequencyTree (Sfreq × Sfreq) (n + 2)) (Nfreq : ℕ)
        (small : TreeLeafTuple (List Bidx) (n + 2))
        (slot : (TreeLeafIndex (n + 2) × Fin m) ↪ Bidx)
        (perm : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m))
        (pattern : Bool × MovingSampleIndex (n + 2) → Cidx)
        (rep : ∀ c, {i : Bool × MovingSampleIndex (n + 2) // pattern i = c})
        (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime) [Nonempty primes]
        (childBound pivotBound : ℕ → ℕ)
        (_hfreq : ∀ b, ∀ s ∈ allFrequencyList (n + 2) (t b), s ≠ 0)
        (f : ℤ → ℂ)
        (outside : List ℕ) [NeZero ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2))]
        (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
        (_hc : Pairwise (fun i j => (bulkResidueModuli ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2)) p i).Coprime (bulkResidueModuli ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2)) p j)))
        [NeZero (∏ i, bulkResidueModuli ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2)) p i)]
        (Dq : ∀ i, (ZMod (p i))ˣ) (sets : ∀ i, Finset (ZMod (p i)))
        (β : Fin m → ℝ)
        (X : ℝ) (_j₀ : TreeLeafIndex (n + 2) × Fin m)
        (φ : ℝ → ℝ) (G : ℕ → ℝ)
        (u v : (TreeLeafIndex (n + 2) × Fin m) → Cell → ℝ)
        (deleted : (Fin (N + 1) → primes) →
          (TreeLeafIndex (n + 2) × Fin m) → Finset ℕ)
        (initial : (TreeLeafIndex (n + 2) × Fin m) → Finset ℕ)
        (μ : ℕ → primes → ℝ) (ν : Bidx → primes → ℝ)
        (logSlots : Fin tlog → List (Fin (N + 1))) (cb : ℝ)
        (active : Fin (movingPatternRegularSlots e (n + 2) m small slot).length → Bool)
        (sreg : ℤ) (setsReg : ∀ q : ℕ, Finset (ZMod q))
        (Jleft Jright : ℝ) (diagonal : Bool)
        (Eprior αall βint Vint Uall : ℝ) (uG vG rG sG center : ℝ),
      let reg := (movingPatternRegularSlots e (n + 2) m small slot).get
      let data := movingPatternFinBulkData e (n + 2) m t (fun _ => small) slot perm pattern
      let M := ∏ i, bulkResidueModuli ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2)) p i
      let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
        (fun c => u j c.1) (fun c => v j c.1)
      let amp := 2 * (‖movingDataWeight (fun {_} _ => f) ((fun _ _ _ _ _ => 1) false) (data false)‖ *
        ‖movingDataWeight (fun {_} _ => f) ((fun _ _ _ _ _ => 1) true) (data true)‖)
      let law := fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)
      let cost := (amp * ∏ i, (p i : ℝ) ^ (2 ^ ((n + 2) + 1))) *
        (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi (n + 2) *
          (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ (n + 2) - 1)) ^ 2
      (∀ j, (logSlots j).length ≤ 2 ^ (n + 2) * (r₀ + m + 4 * (n + 2))) →
      1 ≤ uG → 1 ≤ rG → uG ≤ vG → rG ≤ sG → vG ≤ uG + 1 → sG ≤ rG + 1 → vG ≤ center + 1 →
      (∀ i ∈ flattenMovingSlots (n + 2) small, i ∉ Set.range slot) →
      (∀ i, (n + 2) ≤ tierB i) → (∀ i, tierC (pattern i) = movingSampleTier i.2) →
      MovingLeafLengthLE (n + 2) small r₀ →
      t = (fun b => frequencyTreeMap Subtype.val (n + 2) (frequencyPairProjection Sfreq (n + 2) b ft)) →
      (∀ s ∈ Sfreq, s ≠ 0) → (∀ s ∈ Sfreq, s.natAbs ≤ Nfreq) →
      (∀ s, ‖f s‖ ≤ 1) →
      1 ≤ m → (∀ i, primeCutoff ≤ p i) →
      (∀ b, ∀ s ∈ allFrequencyList (n + 2) (t b), |(s : ℝ)| ≤ Real.exp (A * m)) →
      (∀ i, (sets i).Nonempty) → (∀ i, (sets i).card < p i) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      4 * Fintype.card (arrangementGraph m perm).ConnectedComponent ≤
        3 * Fintype.card (TreeLeafIndex (n + 2)) →
      (∀ i, (1 / 3 : ℝ) ≤ residueDensity (sets i)) →
      (∀ i, residueDensity (sets i) ≤ 2 / 3) →
      (∀ i, 2 * β i ≤ ε) →
      (∀ i (χ : MulChar (ZMod (p i)) ℂ), χ ≠ 1 → ∀ a : ZMod (p i),
        ‖((sets i).card : ℂ)⁻¹ * ∑ x ∈ sets i, χ⁻¹ (-a - x)‖ ≤ β i) →
      amp ≤ Real.exp (F * m) →
      M ≤ bulkProgressionCutoff L →
      pageAtModulus M (selectedPageZero P (bulkProgressionCutoff L)) =
        pageAtModulus ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2))
          (selectedPageZero P (bulkProgressionCutoff L)) →
      (∀ x, |φ x| ≤ Bφ) → (∀ x y, |φ x - φ y| ≤ Dφ * |x - y|) →
      (∀ x, 1 ≤ |x| → φ x = 0) →
      (Fintype.card Cell : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) →
      (∀ j c, 1 ≤ u j c) → (∀ j c, Real.exp ((39 / 10000 : ℝ) * L) ≤ u j c) →
      (∀ j c, u j c ≤ v j c) → (∀ j c, v j c ≤ u j c + 1) →
      (∀ j c d, c ≠ d → v j c ≤ u j d ∨ v j d ≤ u j c) →
      (∀ j c, (M : ℝ) ≤ Real.exp (u j c)) →
      (∀ j, S j ⊆ primes) →
      (∀ x, productPrior law x ≠ 0 →
        ∀ j, ((deleted x j).card : ℝ) ≤ Real.exp (Cmass * L)) →
      (∀ j, Real.exp (-Cmass * L) ≤ ∑ q ∈ S j, (q : ℝ)⁻¹) →
      (∀ x : Fin (N + 1) → primes, productPrior law x ≠ 0 →
        ∀ j i, i ∉ Set.range (movingPatternBulkEmbedding e slot) → (x i : ℕ) ∈ deleted x j) →
      (∀ q ∈ outside, q.Prime) →
      (∀ x, productPrior law x ≠ 0 → ∀ j q, q ∈ outside → q ∈ deleted x j) →
      ∀ _c₀ : Cell × (ZMod M)ˣ,
      (∀ j, initial j ⊆ S j) →
      (∀ x, productPrior law x ≠ 0 → ∀ j, S j \ deleted x j ⊆ initial j) →
      (∀ j, ν (slot j) = primeSubsetPrior primes (initial j)) →
      (∀ j q, 0 ≤ μ j q) → (∀ j q, 0 ≤ ν j q) →
      (∀ j, ∑ q, μ j q = 1) → (∀ j, ∑ q, ν j q = 1) →
      0 ≤ Eprior → 0 ≤ αall → 0 ≤ βint → 0 < Vint → 1 ≤ Uall →
      (∀ j (q : primes), (q : ℝ) * μ j q ≤ Eprior) →
      (∀ j q, μ j q ≤ αall) → (∀ j q, ν j q ≤ αall) →
      (∀ c q, μ (movingSampleTier (rep c).val.2) q ≤ βint) →
      (∀ c q, μ (movingSampleTier (rep c).val.2) q ≠ 0 → Real.exp Vint ≤ (q : ℝ)) →
      (∀ q : primes, (q : ℝ) ≤ Uall) →
      (∀ j, active j = false → reg j ∉ Set.range (movingPatternBulkEmbedding e slot)) →
      Function.Injective p →
      (∀ q ∈ outside, ∃ i, p i = q) →
      (Nfreq : ℝ) ≤ Real.exp (A * m) →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ center →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ rG →
      ∀ (tier : primes → ℕ) (lower cutoff : ℕ),
      Nfreq ≤ lower → Nfreq < cutoff → cutoff ≤ lower →
      (∀ j, j < (n + 2) → ∀ q, μ j q ≠ 0 → tier q = j) →
      (∀ j q, ν j q ≠ 0 → tier q = tierB j) →
      (∀ j q, μ j q ≠ 0 → lower < (q : ℕ)) →
      (∀ j q, ν j q ≠ 0 → lower < (q : ℕ)) →
      (∀ q : primes, (q : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      (∀ i, cutoff ≤ p i ∧ p i ≤ lower) →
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
      ‖∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) (n + 2) pattern
        (fun x => ((∏ j, bulkLogCutoffWeight (fun i => ((x i : ℕ) : ℝ)) cb (logSlots j) : ℝ) : ℂ) *
        movingOriginalPatternMatchedObservable e t small slot perm pattern primes hprimes
          p (fun i => normalizedResidueTransform (sets i)) Dq reg active sreg
          (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
            (movingPatternRegularSlots e (n + 2) m small slot))
          (normalizedResidueFamily setsReg) f outside childBound pivotBound ψ X lo hi φ G
          Jleft Jright diagonal uG vG rG sG center x) x‖ ≤
        (((2 : ℝ) ^ Fintype.card Cidx * Eprior ^ (4 * (n + 2) * 2 ^ (n + 2) - Fintype.card Cidx)) *
          Uall ^ Fintype.card Cidx) *
          (Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) +
            Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L))) +
      diagonalOuterMajorant Bφ Dφ diagonal * ((2 * Real.exp 1 * (((2 : ℝ) ^ Fintype.card Cidx * Eprior ^ (4 * (n + 2) * 2 ^ (n + 2) - Fintype.card Cidx)) *
        (cost * movingInternalArithmeticError (n + 2) (Fintype.card Cidx)
          (2 ^ (n + 2) * (r₀ + m + 4 * (n + 2) + 4)) (Real.exp (A * m)) Uall αall βint Vint +
        ((Real.exp (-gain * m)) + Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
          2 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)))))) / rG) := by
  obtain ⟨ε, hε, hε1, primeCutoff, hpc, hideal⟩ :=
    P.movingPattern_half_log_good_ideal_integral_rate_window ψ n r₀ k A Wwin Bφ Dφ F Cmass gain
      hA hWwin hF hCmass hBφ hDφ Dlog hDlog hloglip tlog htlog
  refine ⟨ε, hε, hε1, primeCutoff, hpc, ?_⟩
  filter_upwards [hideal,
    P.movingPattern_weighted_matched_prime_ranges ψ (n + 2) r₀ k A Wwin Bφ Dφ hA hWwin hBφ hDφ]
    with L hideal hcompare
  dsimp only
  intro lo hi hlo hhi hwindow Bidx Cidx _ _ Cell _ N e tierB tierC t Sfreq ft Nfreq
    small slot perm pattern rep primes hprimes _ childBound pivotBound hfreq f outside _ p _ hc _
    Dq sets β X j₀ φ G u v deleted initial μ ν logSlots cb active sreg setsReg Jleft Jright diagonal
    Eprior αall βint Vint Uall uG vG rG sG center
    hslots huG hrG huvG hrsG hvG hsG hcenter hsmall hB htier hsmallLen ht hS hN hf hm hp hV hsets hsetsp hpupper
    hgood hdlo hdhi hβ hbias hamp hMQ hpage hφ hlip hφout
    hcard hu hulow huv hshort hsep hMcell hSS hdel hmass hdelbase hout hdelout
    c₀ hsub hretain hν hμ0 hν0 hμmass hνmass hEprior hαall hβint hVint hUall
    hμbound hμall hνall hμmax hμmin hvalues hfixed
    hinjp houtp hNupper hcenterlow hrGlow tier lower cutoff hNlo hNcut hcutlo
    hμtier hνtier hμlo hνlo hupper hprange hdeleteμ hdeletep hdeleteν hsreg hsregN hsetsReg
  let m := spectatorBulkCount k L
  let R := frequencyModelBase Sfreq (n + 2) ft
  let r := R ^ ((n + 2) - 1 + 2)
  let slots := movingPatternRegularSlots e (n + 2) m small slot
  let reg := slots.get
  have hsmall' : ∀ b : Bool, ∀ i ∈ flattenMovingSlots (n + 2) small, i ∉ Set.range slot :=
    fun _ => hsmall
  have hsmallLen' : ∀ b : Bool, MovingLeafLengthLE (n + 2) small r₀ := fun _ => hsmallLen
  have hfreqN (b : Bool) (s : ℤ) (hs : s ∈ allFrequencyList (n + 2) (t b)) : s.natAbs ≤ Nfreq := by
    rw [ht] at hs
    exact hN s (allFrequencyList_subtype_mem Sfreq (n + 2) _ s hs)
  have hsupport (x : Fin (N + 1) → primes)
      (hx : productPrior (fun i => Sum.elim ν
        (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x ≠ 0) :=
    movingPattern_prior_arithmetic_support e μ ν (fun q : primes => (q : ℕ))
      Subtype.val_injective (fun q => hprimes _ q.property) pattern rep tier tierB tierC
      hμtier hνtier hB htier Sfreq Nfreq lower ft (fun s hs => ⟨hS s hs, hN s hs⟩)
      hNlo hμlo hνlo p (fun i => Fact.out) (fun i => (hprange i).2) t
      (fun _ => small) slot perm hfreq hfreqN x hx
  have hfreqp (i : Fin m) (b : Bool) (s : ℤ) (hs : s ∈ allFrequencyList (n + 2) (t b)) :
      s.natAbs < p i := (hfreqN b s hs).trans_lt (hNcut.trans_le (hprange i).1)
  have hR (b : Bool) :
      (movingPatternFinBulkData e (n + 2) m t (fun _ => small) slot perm pattern b).frequencyProduct ∣ (R : ℤ) := by
    simpa only [ht, R] using movingPattern_frequencyProduct_dvd e Sfreq ft (fun _ => small) slot perm pattern b
  have hIdeal := hideal lo hi hlo hhi hwindow Bidx Cidx Cell N e tierB tierC t
    (fun _ => small) slot perm pattern rep primes hprimes childBound pivotBound hfreq
    (fun _ {_} _ => f) (fun _ {_} _ _ _ _ => 1) outside (R : ℤ) r p hc (fun i _ => Dq i) sets β
    (giantProgressionCutoff L) X j₀ φ G u v deleted initial μ ν logSlots cb (Fin slots.length) reg active
    Jleft Jright diagonal Eprior αall βint Vint Uall uG vG rG sG center
    hslots huG hrG huvG hrsG hvG hsG hcenter hm hsmall' hB htier hsmallLen' hR
    (frequencyModelModulus_precision R (n + 2)) hV hp hfreqp
    (fun x hx i _ j _ => (hsupport x hx).2.1 i (e.symm (.inl j)))
    (fun x hx i c => (hsupport x hx).2.1 i (e.symm (.inr c)))
    hgood hdlo hdhi hsets hsetsp hβ hbias hamp hpupper hMQ hpage hφ hlip hφout
    hcard hu hulow huv hshort hsep hMcell hSS hdel hmass hdelbase hout hdelout
    c₀ hsub hretain hν hμ0 hν0 hμmass hνmass hEprior hαall hβint hVint hUall
    hμbound hμall hνall hμmax hμmin hvalues hfixed
    (fun _ _ _ _ x hx _ => (hsupport x hx).2.2.1)
    (fun _ _ _ _ x hx _ => (hsupport x hx).2.2.2.1)
    (fun _ _ _ _ x hx _ => (hsupport x hx).2.2.2.2)
  have hspect (i : Fin m) (z : ZMod (p i)) : ‖normalizedResidueTransform (sets i) z‖ ≤ (p i : ℝ) :=
    normalizedResidueTransform_norm_le_prime (sets i) (hsets i) (hsetsp i) z
  let wgt : (Fin (N + 1) → primes) → ℂ := fun x =>
    ((∏ j, bulkLogCutoffWeight (fun i => ((x i : ℕ) : ℝ)) cb (logSlots j) : ℝ) : ℂ)
  have hwgt (x : Fin (N + 1) → primes) : ‖wgt x‖ ≤ 1 := by
    dsimp only [wgt]
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.prod_nonneg (fun j _ => (bulkLogCutoffWeight_bounds _ _ _).1))]
    exact Finset.prod_le_one₀ (fun j _ => (bulkLogCutoffWeight_bounds _ _ _).1)
      (fun j _ => (bulkLogCutoffWeight_bounds _ _ _).2)
  have hCmp := hcompare Bidx Cidx N e tierB tierC t small slot perm pattern rep primes hprimes μ ν p
    hinjp (fun i => normalizedResidueTransform (sets i)) Dq active sreg setsReg f outside
    childBound pivotBound Sfreq ft Nfreq hfreq X lo hi hlo hhi φ G Jleft Jright diagonal
    Eprior Uall uG vG rG sG center wgt hwgt hμ0 hν0 hμmass hνmass hEprior (by linarith)
    hμbound hvalues hB htier hfreqN hf (fun i => normalizedResidueTransform_zero (sets i))
    hspect houtp hNupper hwindow hpupper hφ hlip hφout hcenterlow huvG hvG hcenter
    hrGlow hrsG hsG ht (fun s hs => ⟨hS s hs, hN s hs⟩) tier lower cutoff hNlo hNcut hcutlo
    hμtier hνtier hμlo hνlo hupper hprange hsmallLen hdeleteμ hdeletep hdeleteν hsreg hsregN hsetsReg
  have hmul (a b c d e : ℂ) : (a * (b * c)) * d / e = b * (a * c * d / e) := by ring
  simp_rw [movingPatternLogPrimeObservable_eq, hmul, integral_const_mul] at hIdeal
  exact hCmp.trans (add_le_add (le_refl _) hIdeal)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternHalfLogGoodSharp.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.movingPattern_half_log_original_good_sharp
    (P : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A Wwin Bφ Dφ F Cmass Cprior gain : ℝ)
    (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (hF : 0 ≤ F) (hCmass : 1 ≤ Cmass)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ) (hCprior : 1 ≤ Cprior)
    (Dlog : ℝ) (hDlog : 0 ≤ Dlog)
    (hloglip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ Dlog * |x - y|)
    (tlog : ℕ) (htlog : tlog ≤ 4 * 2 ^ (n + 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ primeCutoff : ℕ, 3 ≤ primeCutoff ∧
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (lo hi : ℝ) (_hlo : 1 ≤ lo) (_hhi : lo ≤ hi),
      hi - lo ≤ Real.exp (Wwin * m) →
      ∀ (Bidx Cidx : Type) [Fintype Bidx] [Fintype Cidx] (Cell : Type) [Fintype Cell] (N : ℕ)
        (e : Fin (N + 1) ≃ Bidx ⊕ Cidx) (tierB : Bidx → ℕ) (tierC : Cidx → ℕ)
        (t : Bool → FrequencyTree ℤ (n + 2))
        (Sfreq : Finset ℤ) (ft : FrequencyTree (Sfreq × Sfreq) (n + 2)) (Nfreq : ℕ)
        (small : TreeLeafTuple (List Bidx) (n + 2))
        (slot : (TreeLeafIndex (n + 2) × Fin m) ↪ Bidx)
        (perm : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m))
        (pattern : Bool × MovingSampleIndex (n + 2) → Cidx)
        (rep : ∀ c, {i : Bool × MovingSampleIndex (n + 2) // pattern i = c})
        (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime) [Nonempty primes]
        (childBound pivotBound : ℕ → ℕ)
        (_hfreq : ∀ b, ∀ s ∈ allFrequencyList (n + 2) (t b), s ≠ 0)
        (f : ℤ → ℂ)
        (outside : List ℕ) [NeZero ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2))]
        (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
        (_hc : Pairwise (fun i j => (bulkResidueModuli ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2)) p i).Coprime (bulkResidueModuli ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2)) p j)))
        [NeZero (∏ i, bulkResidueModuli ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2)) p i)]
        (Dq : ∀ i, (ZMod (p i))ˣ) (sets : ∀ i, Finset (ZMod (p i)))
        (β : Fin m → ℝ)
        (X : ℝ) (_j₀ : TreeLeafIndex (n + 2) × Fin m)
        (φ : ℝ → ℝ) (G : ℕ → ℝ)
        (u v : (TreeLeafIndex (n + 2) × Fin m) → Cell → ℝ)
        (deleted : (Fin (N + 1) → primes) →
          (TreeLeafIndex (n + 2) × Fin m) → Finset ℕ)
        (initial : (TreeLeafIndex (n + 2) × Fin m) → Finset ℕ)
        (μ : ℕ → primes → ℝ) (ν : Bidx → primes → ℝ)
        (logSlots : Fin tlog → List (Fin (N + 1))) (cb : ℝ)
        (active : Fin (movingPatternRegularSlots e (n + 2) m small slot).length → Bool)
        (sreg : ℤ) (setsReg : ∀ q : ℕ, Finset (ZMod q))
        (Jleft Jright : ℝ) (diagonal : Bool)
        (Eprior αall βint Vint Uall : ℝ) (uG vG rG sG center : ℝ),
      let reg := (movingPatternRegularSlots e (n + 2) m small slot).get
      let data := movingPatternFinBulkData e (n + 2) m t (fun _ => small) slot perm pattern
      let M := ∏ i, bulkResidueModuli ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2)) p i
      let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
        (fun c => u j c.1) (fun c => v j c.1)
      let amp := 2 * (‖movingDataWeight (fun {_} _ => f) ((fun _ _ _ _ _ => 1) false) (data false)‖ *
        ‖movingDataWeight (fun {_} _ => f) ((fun _ _ _ _ _ => 1) true) (data true)‖)
      let law := fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)
      (∀ j, (logSlots j).length ≤ 2 ^ (n + 2) * (r₀ + m + 4 * (n + 2))) →
      1 ≤ uG → 1 ≤ rG → uG ≤ vG → rG ≤ sG → vG ≤ uG + 1 → sG ≤ rG + 1 → vG ≤ center + 1 →
      (∀ i ∈ flattenMovingSlots (n + 2) small, i ∉ Set.range slot) →
      (∀ i, (n + 2) ≤ tierB i) → (∀ i, tierC (pattern i) = movingSampleTier i.2) →
      MovingLeafLengthLE (n + 2) small r₀ →
      t = (fun b => frequencyTreeMap Subtype.val (n + 2) (frequencyPairProjection Sfreq (n + 2) b ft)) →
      (∀ s ∈ Sfreq, s ≠ 0) → (∀ s ∈ Sfreq, s.natAbs ≤ Nfreq) →
      (∀ s, ‖f s‖ ≤ 1) →
      1 ≤ m → (∀ i, primeCutoff ≤ p i) →
      (∀ b, ∀ s ∈ allFrequencyList (n + 2) (t b), |(s : ℝ)| ≤ Real.exp (A * m)) →
      (∀ i, (sets i).Nonempty) → (∀ i, (sets i).card < p i) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      4 * Fintype.card (arrangementGraph m perm).ConnectedComponent ≤
        3 * Fintype.card (TreeLeafIndex (n + 2)) →
      (∀ i, (1 / 3 : ℝ) ≤ residueDensity (sets i)) →
      (∀ i, residueDensity (sets i) ≤ 2 / 3) →
      (∀ i, 2 * β i ≤ ε) →
      (∀ i (χ : MulChar (ZMod (p i)) ℂ), χ ≠ 1 → ∀ a : ZMod (p i),
        ‖((sets i).card : ℂ)⁻¹ * ∑ x ∈ sets i, χ⁻¹ (-a - x)‖ ≤ β i) →
      amp ≤ Real.exp (F * m) →
      M ≤ bulkProgressionCutoff L →
      pageAtModulus M (selectedPageZero P (bulkProgressionCutoff L)) =
        pageAtModulus ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2))
          (selectedPageZero P (bulkProgressionCutoff L)) →
      (∀ x, |φ x| ≤ Bφ) → (∀ x y, |φ x - φ y| ≤ Dφ * |x - y|) →
      (∀ x, 1 ≤ |x| → φ x = 0) →
      (Fintype.card Cell : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) →
      (∀ j c, 1 ≤ u j c) → (∀ j c, Real.exp ((39 / 10000 : ℝ) * L) ≤ u j c) →
      (∀ j c, u j c ≤ v j c) → (∀ j c, v j c ≤ u j c + 1) →
      (∀ j c d, c ≠ d → v j c ≤ u j d ∨ v j d ≤ u j c) →
      (∀ j c, (M : ℝ) ≤ Real.exp (u j c)) →
      (∀ j, S j ⊆ primes) →
      (∀ x, productPrior law x ≠ 0 →
        ∀ j, ((deleted x j).card : ℝ) ≤ Real.exp (Cmass * L)) →
      (∀ j, Real.exp (-Cmass * L) ≤ ∑ q ∈ S j, (q : ℝ)⁻¹) →
      (∀ x : Fin (N + 1) → primes, productPrior law x ≠ 0 →
        ∀ j i, i ∉ Set.range (movingPatternBulkEmbedding e slot) → (x i : ℕ) ∈ deleted x j) →
      (∀ q ∈ outside, q.Prime) →
      (∀ x, productPrior law x ≠ 0 → ∀ j q, q ∈ outside → q ∈ deleted x j) →
      ∀ _c₀ : Cell × (ZMod M)ˣ,
      (∀ j, initial j ⊆ S j) →
      (∀ x, productPrior law x ≠ 0 → ∀ j, S j \ deleted x j ⊆ initial j) →
      (∀ j, ν (slot j) = primeSubsetPrior primes (initial j)) →
      (∀ j q, 0 ≤ μ j q) → (∀ j q, 0 ≤ ν j q) →
      (∀ j, ∑ q, μ j q = 1) → (∀ j, ∑ q, ν j q = 1) →
      0 ≤ Eprior → 0 ≤ αall → 0 ≤ βint → 0 < Vint → 1 ≤ Uall →
      (∀ j (q : primes), (q : ℝ) * μ j q ≤ Eprior) →
      (∀ j q, μ j q ≤ αall) → (∀ j q, ν j q ≤ αall) →
      (∀ c q, μ (movingSampleTier (rep c).val.2) q ≤ βint) →
      (∀ c q, μ (movingSampleTier (rep c).val.2) q ≠ 0 → Real.exp Vint ≤ (q : ℝ)) →
      (∀ q : primes, (q : ℝ) ≤ Uall) →
      (∀ j, active j = false → reg j ∉ Set.range (movingPatternBulkEmbedding e slot)) →
      Function.Injective p →
      (∀ q ∈ outside, ∃ i, p i = q) →
      (Nfreq : ℝ) ≤ Real.exp (A * m) →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ center →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ rG →
      ∀ (tier : primes → ℕ) (lower cutoff : ℕ),
      Nfreq ≤ lower → Nfreq < cutoff → cutoff ≤ lower →
      (∀ j, j < (n + 2) → ∀ q, μ j q ≠ 0 → tier q = j) →
      (∀ j q, ν j q ≠ 0 → tier q = tierB j) →
      (∀ j q, μ j q ≠ 0 → lower < (q : ℕ)) →
      (∀ j q, ν j q ≠ 0 → lower < (q : ℕ)) →
      (∀ q : primes, (q : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      (∀ i, cutoff ≤ p i ∧ p i ≤ lower) →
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
      Eprior ≤ Real.exp (Cprior * L) →
      Real.log Uall ≤ Real.exp ((12 / 1000 : ℝ) * L) →
      αall ≤ Real.exp (Cmass * L - Real.exp ((39 / 10000 : ℝ) * L)) →
      βint ≤ Real.exp (Cmass * L - Real.exp ((1 / 100 : ℝ) * L)) →
      Vint = Real.exp ((1 / 100 : ℝ) * L) →
      ‖∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) (n + 2) pattern
        (fun x => ((∏ j, bulkLogCutoffWeight (fun i => ((x i : ℕ) : ℝ)) cb (logSlots j) : ℝ) : ℂ) *
        movingOriginalPatternMatchedObservable e t small slot perm pattern primes hprimes
          p (fun i => normalizedResidueTransform (sets i)) Dq reg active sreg
          (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
            (movingPatternRegularSlots e (n + 2) m small slot))
          (normalizedResidueFamily setsReg) f outside childBound pivotBound ψ X lo hi φ G
          Jleft Jright diagonal uG vG rG sG center x) x‖ ≤
      ((2 : ℝ) ^ Fintype.card Cidx *
        (Real.exp (Cprior * L)) ^ (4 * (n + 2) * 2 ^ (n + 2) - Fintype.card Cidx)) *
      (Real.exp (-gain * m) + Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
        4 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))) := by
  obtain ⟨ε, hε, hε1, primeCutoff, hpc, hmain⟩ :=
    P.movingPattern_half_log_original_good_arithmetic_rate ψ n r₀ k A Wwin Bφ Dφ F Cmass gain
      hA hWwin hF hCmass hBφ hDφ Dlog hDlog hloglip tlog htlog
  refine ⟨ε, hε, hε1, primeCutoff, hpc, ?_⟩
  filter_upwards [hmain,
    movingPattern_diagonal_pointwise_rate ψ (n + 2) r₀ k A Wwin Bφ Dφ Cprior Cmass
      hA hWwin hBφ hDφ hCprior (by linarith)] with L hmain hrate
  dsimp only
  intro lo hi hlo hhi hwindow Bidx Cidx _ _ Cell _ N e tierB tierC t Sfreq ft Nfreq
    small slot perm pattern rep primes hprimes _ childBound pivotBound hfreq f outside _ p _ hc _
    Dq sets β X j₀ φ G u v deleted initial μ ν logSlots cb active sreg setsReg Jleft Jright diagonal
    Eprior αall βint Vint Uall uG vG rG sG center
    hslots huG hrG huvG hrsG hvG hsG hcenter hsmall hB htier hsmallLen ht hS hN hf hm hp hV hsets hsetsp hpupper
    hgood hdlo hdhi hβ hbias hamp hMQ hpage hφ hlip hφout
    hcard hu hulow huv hshort hsep hMcell hSS hdel hmass hdelbase hout hdelout
    c₀ hsub hretain hν hμ0 hν0 hμmass hνmass hEprior hαall hβint hVint hUall
    hμbound hμall hνall hμmax hμmin hvalues hfixed
    hinjp houtp hNupper hcenterlow hrGlow tier lower cutoff hNlo hNcut hcutlo
    hμtier hνtier hμlo hνlo hupper hprange hdeleteμ hdeletep hdeleteν hsreg hsregN hsetsReg hEup hUlog hαup hβup hVeq
  let m := spectatorBulkCount k L
  let data := movingPatternFinBulkData e (n + 2) m t (fun _ => small) slot perm pattern
  let amp := 2 * (‖movingDataWeight (fun {_} _ => f) (fun _ _ _ _ => 1) (data false)‖ *
    ‖movingDataWeight (fun {_} _ => f) (fun _ _ _ _ => 1) (data true)‖)
  have hh := hmain lo hi hlo hhi hwindow Bidx Cidx Cell N e tierB tierC t Sfreq ft Nfreq
    small slot perm pattern rep primes hprimes childBound pivotBound hfreq f outside p hc Dq sets β X j₀ φ G
    u v deleted initial μ ν logSlots cb active sreg setsReg Jleft Jright diagonal Eprior αall βint Vint Uall
    uG vG rG sG center hslots huG hrG huvG hrsG hvG hsG hcenter hsmall hB htier hsmallLen ht hS hN hf
    hm hp hV hsets hsetsp hpupper hgood hdlo hdhi hβ hbias hamp hMQ hpage hφ hlip hφout
    hcard hu hulow huv hshort hsep hMcell hSS hdel hmass hdelbase hout hdelout c₀ hsub hretain hν
    hμ0 hν0 hμmass hνmass hEprior hαall hβint hVint hUall hμbound hμall hνall hμmax hμmin hvalues
    hfixed hinjp houtp hNupper hcenterlow hrGlow tier lower cutoff hNlo hNcut hcutlo
    hμtier hνtier hμlo hνlo hupper hprange hdeleteμ hdeletep hdeleteν hsreg hsregN hsetsReg
  have hone (b : Bool) : ‖movingDataWeight (fun {_} _ => f) (fun _ _ _ _ => 1) (data b)‖ ≤ 1 :=
    movingDataWeight_unit_norm_le_one (fun {_} _ => f) (fun s _ => hf s) (data b)
  have hamp0 : 0 ≤ amp := by dsimp only [amp]; positivity
  have hamp4 : amp ≤ 4 := by
    have h := mul_le_mul (hone false) (hone true) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    dsimp only [amp]
    linarith
  apply hrate p (Fintype.card Cidx) Eprior Uall αall βint amp lo hi rG (Real.exp (-gain * m)) _ diagonal
    (movingPattern_class_card_le (n + 2) pattern rep) hEprior hEup hUall hUlog hαall hαup hβint hβup
    hamp0 hamp4 hhi hwindow hpupper hrGlow (Real.exp_nonneg _)
  simpa only [hVeq, add_assoc] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingWeightedDiagonalEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingWeightedDiagonalEnergy {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (small bulk : TreeLeafTuple (List B) n)
    (W : ℤ → (B → σ) → ℝ → ℝ → ℂ) (u v r w center : ℝ) : ℂ :=
  ∑ s : transferFrequencyRange (V n), ∑ y : B → σ, ((∏ b, ν b (y b) : ℝ) : ℂ) *
    complexPrimeInterval 1 0 r w (fun z => complexIntegerInterval 1 0 u v center (fun x =>
      (‖movingFrequencyCoefficient value outside μ childBound pivotBound V
        (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G n s.val
        (treeLeafMap (List.map y) n small) (treeLeafMap (List.map y) n bulk)
        ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊‖ ^ 2 : ℂ) *
      W s.val y x z))

theorem movingWeightedDiagonalEnergy_eq {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (small bulk : TreeLeafTuple (List B) n)
    (W : ℤ → (B → σ) → ℝ → ℝ → ℂ) (u v r w center : ℝ) :
    movingWeightedDiagonalEnergy q value outside μ ν childBound pivotBound V f g Dq S
      ψ X lo hi φ G n small bulk W u v r w center =
    ∑ s : transferFrequencyRange (V n), ∑ a : MovingDescendantFrequencyIndex V n,
      ∑ b : MovingDescendantFrequencyIndex V n,
        movingWeightedDiagonalMean q value outside μ ν childBound pivotBound f g Dq S
          ψ X lo hi φ G n (fun side => if side then movingRootedFrequencyTree V n s.val b
            else movingRootedFrequencyTree V n s.val a)
          small bulk (W s.val) u v r w center := by
  unfold movingWeightedDiagonalEnergy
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

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingWeightedDiagonalHistories.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingWeightedDiagonalEnergy_history_bound {B : Type} [Fintype B]
    (primes : Finset ℕ) (outside : List ℕ)
    (n m : ℕ) (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (μ : ℕ → primes → ℝ) (ν : B → primes → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ) (hf : f 0 = 0)
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (small bulk : TreeLeafTuple (List B) n)
    (W : ℤ → (B → primes) → ℝ → ℝ → ℂ)
    (u v r w center : ℝ) (hV : Monotone V) :
    let Sfreq := (transferFrequencyRange (V n)).erase 0
    let trees := fun (t : FrequencyTree (Sfreq × Sfreq) n) side =>
      frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n side t)
    ‖movingWeightedDiagonalEnergy p Subtype.val outside μ ν childBound pivotBound V f g Dq
      Finset.univ ψ X lo hi φ G n small bulk W u v r w center‖ ≤
      ∑ t : FrequencyTree (Sfreq × Sfreq) n,
        ‖movingWeightedDiagonalMean p Subtype.val outside μ ν childBound pivotBound f g Dq
          Finset.univ ψ X lo hi φ G n (trees t) small bulk
          (W (frequencyRoot n (trees t false))) u v r w center‖ := by
  dsimp only
  let Sfreq := (transferFrequencyRange (V n)).erase 0
  let M := fun a b : FrequencyTree ℤ n =>
    movingWeightedDiagonalMean p (fun q : primes => (q : ℕ)) outside μ ν childBound pivotBound
      f g Dq Finset.univ ψ X lo hi φ G n (fun side => if side then b else a)
      small bulk (W (frequencyRoot n a)) u v r w center
  have hzL (a : ScheduledFrequencyIndex V n) (t : FrequencyTree ℤ n)
      (ha : ¬ ∀ s ∈ allFrequencyList n (scheduledFrequencyHistory V n a), s ≠ 0) :
      M (scheduledFrequencyHistory V n a) t = 0 :=
    movingWeightedDiagonalMean_zero_frequency p (fun q : primes => (q : ℕ)) outside μ ν
      childBound pivotBound f hf g Dq Finset.univ ψ X lo hi φ G n _ small
      bulk (W _) u v r w center false ha
  have hzR (t : FrequencyTree ℤ n) (a : ScheduledFrequencyIndex V n)
      (ha : ¬ ∀ s ∈ allFrequencyList n (scheduledFrequencyHistory V n a), s ≠ 0) :
      M t (scheduledFrequencyHistory V n a) = 0 :=
    movingWeightedDiagonalMean_zero_frequency p (fun q : primes => (q : ℕ)) outside μ ν
      childBound pivotBound f hf g Dq Finset.univ ψ X lo hi φ G n _ small
      bulk (W _) u v r w center true ha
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
  rw [movingWeightedDiagonalEnergy_eq]
  apply le_trans _ (hs.trans (he.trans ?_))
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro a _
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro b _
    have hb := norm_sum_le (Finset.univ : Finset (MovingDescendantFrequencyIndex V n))
      (fun c => movingWeightedDiagonalMean p (fun q : primes => (q : ℕ)) outside μ ν
        childBound pivotBound f g Dq Finset.univ ψ X lo hi φ G n
        (fun side => if side then movingRootedFrequencyTree V n a.val c
          else movingRootedFrequencyTree V n a.val b)
        small bulk (W a.val) u v r w center)
    simpa only [M, frequencyRoot_movingRootedFrequencyTree] using hb
  · apply Finset.sum_le_sum
    intro t _
    let trees := fun side => frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n side t)
    have htrees : (fun side => if side then trees true else trees false) = trees := by
      funext side
      cases side <;> rfl
    dsimp only [M]
    rw [htrees]
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingWeightedMatchedCorrelation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingWeightedMatchedCorrelation {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (small : TreeLeafTuple (List B) n) (bulk : Bool → TreeLeafTuple (List B) n)
    (W : ℤ → (B → σ) → ℝ → ℝ → ℂ) (u v r w center : ℝ) : ℂ :=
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
      W s.val y x z))

theorem movingWeightedMatchedCorrelation_eq {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (small : TreeLeafTuple (List B) n) (bulk : Bool → TreeLeafTuple (List B) n)
    (W : ℤ → (B → σ) → ℝ → ℝ → ℂ) (u v r w center : ℝ) :
    movingWeightedMatchedCorrelation q value outside μ ν childBound pivotBound V f g Dq S
      ψ X lo hi φ G n small bulk W u v r w center =
    ∑ s : transferFrequencyRange (V n), ∑ a : MovingDescendantFrequencyIndex V n,
      ∑ b : MovingDescendantFrequencyIndex V n,
        movingWeightedMatchedMean q value outside μ ν childBound pivotBound f g Dq S
          ψ X lo hi φ G n (fun side => if side then movingRootedFrequencyTree V n s.val b
            else movingRootedFrequencyTree V n s.val a)
          small bulk (W s.val) u v r w center := by
  unfold movingWeightedMatchedCorrelation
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

theorem movingWeightedMatchedMean_zero_frequency {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) (f : ℤ → ℂ) (hf : f 0 = 0)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small : TreeLeafTuple (List B) n) (bulk : Bool → TreeLeafTuple (List B) n)
    (W : (B → σ) → ℝ → ℝ → ℂ) (u v r w center : ℝ)
    (side : Bool) (hzero : ¬ ∀ s ∈ allFrequencyList n (t side), s ≠ 0) :
    movingWeightedMatchedMean q value outside μ ν childBound pivotBound f g Dq S
      ψ X lo hi φ G n t small bulk W u v r w center = 0 := by
  have hz := movingOriginalSampleAverage_zero_frequency q value outside μ childBound pivotBound
    (fun _ => f) (fun _ _ => hf) g Dq S ψ X lo hi φ G n (t side)
  unfold movingWeightedMatchedMean
  cases side <;>
    simp_rw [hz _ _ _ _ hzero] <;>
    simp only [star_zero, zero_mul, mul_zero, complexPrimeInterval, complexIntegerInterval,
      Finset.sum_const_zero, ite_self]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingWeightedMatchedHistories.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingWeightedMatchedCorrelation_history_bound {B : Type} [Fintype B]
    (primes : Finset ℕ) (outside : List ℕ)
    (n m : ℕ) (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (μ : ℕ → primes → ℝ) (ν : B → primes → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ) (hf : f 0 = 0)
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (small : TreeLeafTuple (List B) n) (bulk : Bool → TreeLeafTuple (List B) n)
    (W : ℤ → (B → primes) → ℝ → ℝ → ℂ)
    (u v r w center : ℝ) (hV : Monotone V) :
    let Sfreq := (transferFrequencyRange (V n)).erase 0
    let trees := fun (t : FrequencyTree (Sfreq × Sfreq) n) side =>
      frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n side t)
    ‖movingWeightedMatchedCorrelation p Subtype.val outside μ ν childBound pivotBound V f g Dq
      Finset.univ ψ X lo hi φ G n small bulk W u v r w center‖ ≤
      ∑ t : FrequencyTree (Sfreq × Sfreq) n,
        ‖movingWeightedMatchedMean p Subtype.val outside μ ν childBound pivotBound f g Dq
          Finset.univ ψ X lo hi φ G n (trees t) small bulk
          (W (frequencyRoot n (trees t false))) u v r w center‖ := by
  dsimp only
  let Sfreq := (transferFrequencyRange (V n)).erase 0
  let M := fun a b : FrequencyTree ℤ n =>
    movingWeightedMatchedMean p (fun q : primes => (q : ℕ)) outside μ ν childBound pivotBound
      f g Dq Finset.univ ψ X lo hi φ G n (fun side => if side then b else a)
      small bulk (W (frequencyRoot n a)) u v r w center
  have hzL (a : ScheduledFrequencyIndex V n) (t : FrequencyTree ℤ n)
      (ha : ¬ ∀ s ∈ allFrequencyList n (scheduledFrequencyHistory V n a), s ≠ 0) :
      M (scheduledFrequencyHistory V n a) t = 0 :=
    movingWeightedMatchedMean_zero_frequency p (fun q : primes => (q : ℕ)) outside μ ν
      childBound pivotBound f hf g Dq Finset.univ ψ X lo hi φ G n _ small
      bulk (W _) u v r w center false ha
  have hzR (t : FrequencyTree ℤ n) (a : ScheduledFrequencyIndex V n)
      (ha : ¬ ∀ s ∈ allFrequencyList n (scheduledFrequencyHistory V n a), s ≠ 0) :
      M t (scheduledFrequencyHistory V n a) = 0 :=
    movingWeightedMatchedMean_zero_frequency p (fun q : primes => (q : ℕ)) outside μ ν
      childBound pivotBound f hf g Dq Finset.univ ψ X lo hi φ G n _ small
      bulk (W _) u v r w center true ha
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
  rw [movingWeightedMatchedCorrelation_eq]
  apply le_trans _ (hs.trans (he.trans ?_))
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro a _
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro b _
    have hb := norm_sum_le (Finset.univ : Finset (MovingDescendantFrequencyIndex V n))
      (fun c => movingWeightedMatchedMean p (fun q : primes => (q : ℕ)) outside μ ν
        childBound pivotBound f g Dq Finset.univ ψ X lo hi φ G n
        (fun side => if side then movingRootedFrequencyTree V n a.val c
          else movingRootedFrequencyTree V n a.val b)
        small bulk (W a.val) u v r w center)
    simpa only [M, frequencyRoot_movingRootedFrequencyTree] using hb
  · apply Finset.sum_le_sum
    intro t _
    let trees := fun side => frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n side t)
    have htrees : (fun side => if side then trees true else trees false) = trees := by
      funext side
      cases side <;> rfl
    dsimp only [M]
    rw [htrees]
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRegularLiveOffDiagonal.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

local instance liveCopiedSum_neZero {H K : Type*} (L : H → ℕ) (R : K → ℕ)
    [∀ i, NeZero (L i)] [∀ i, NeZero (R i)] (i : H ⊕ K) :
    NeZero (Sum.elim L R i) := by
  cases i <;> dsimp only [Sum.elim] <;> infer_instance


theorem movingGiantOffDiagonal_regular_on_live {A H : Type*} [Fintype A] [Fintype H]
    (L : A → H → ℕ) [∀ a i, Fact (L a i).Prime]
    (g : ∀ a i, ZMod (L a i) → ℂ)
    (hg : ∀ a i x, g a i (-x) = conj (g a i x))
    (I : Finset ℕ) (V U D : ℕ) (v : A → ℤ) (w : ℕ → ℝ) (W : ℕ → A → ℂ)
    (hsupport : ∀ p ∈ I, ∀ a, W p a ≠ 0 →
      Pairwise (fun i j => (L a i).Coprime (L a j)) ∧
      (∏ i, L a i).Coprime (p * U) ∧ ∀ i, D.Coprime (L a i))
    (hlarge : ∀ p ∈ I, ∀ a, W p a ≠ 0 →
      ∀ q, q.Prime → q ∣ ∏ i, L a i → V < q) :
    movingGiantOffDiagonal I V U (fun a => ∏ i, L a i) v w
      (movingRegularCoefficient L g D U v W) =
    ∑ s ∈ transferFrequencyRange V, ∑ a, ∑ b,
      if validTransferredPivot I (v a * (∏ i, L b i) - v b * (∏ i, L a i)) (s * U) then
        let p := reconstructedPivot (v a * (∏ i, L b i) - v b * (∏ i, L a i)) (s * U)
        (w p : ℂ) * W p a * conj (W p b) *
          movingRegularTransform (Sum.elim (L a) (L b))
            (fun i => match i with | .inl j => g a j | .inr j => g b j) D s
      else 0 := by
  unfold movingGiantOffDiagonal
  apply Finset.sum_congr rfl
  intro s hsV
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs with hvalid
  · let p := reconstructedPivot (v a * (∏ i, L b i) - v b * (∏ i, L a i)) (s * U)
    change (w p : ℂ) * movingRegularCoefficient L g D U v W p a *
      conj (movingRegularCoefficient L g D U v W p b) =
        (w p : ℂ) * W p a * conj (W p b) * _
    by_cases ha : W p a = 0
    · simp only [movingRegularCoefficient, ha, zero_mul, mul_zero]
    by_cases hb : W p b = 0
    · simp only [movingRegularCoefficient, hb, zero_mul, map_zero, mul_zero]
    have hp : p ∈ I := hvalid.2.2.2
    obtain ⟨hpa, hMa, hDa⟩ := hsupport p hp a ha
    obtain ⟨hpb, hMb, hDb⟩ := hsupport p hp b hb
    have hs : s ≠ 0 := left_ne_zero_of_mul hvalid.1
    have hrel : v a * (∏ i, L b i) - v b * (∏ i, L a i) =
        s * ((p * U : ℕ) : ℤ) := by
      have he := validTransferredPivot_equation I _ _ hvalid
      calc
        _ = (s * (U : ℤ)) * (p : ℤ) := he
        _ = _ := by push_cast; ring
    have hAB := transferred_products_coprime (∏ i, L a i) (∏ i, L b i)
      (v a) (v b) s (p * U) hs hrel
      (fun q hq hqa _ => ((mem_transferFrequencyRange V s).mp hsV).trans_lt
        (hlarge p hp a ha q hq hqa))
      (common_prime_pivot_unit (p * U) _ _ hMa)
    have hcross (i j : H) : (L a i).Coprime (L b j) :=
      (hAB.coprime_dvd_left (Finset.dvd_prod_of_mem (L a) (Finset.mem_univ i))).coprime_dvd_right
        (Finset.dvd_prod_of_mem (L b) (Finset.mem_univ j))
    have hcop : Pairwise (fun i j =>
        (Sum.elim (L a) (L b) i).Coprime (Sum.elim (L a) (L b) j)) := by
      intro i j hij
      cases i with
      | inl i =>
        cases j with
        | inl j => exact hpa (fun he => hij (congrArg Sum.inl he))
        | inr j => exact hcross i j
      | inr i =>
        cases j with
        | inl j => exact (hcross j i).symm
        | inr j => exact hpb (fun he => hij (congrArg Sum.inr he))
    have hM : ∀ i, (p * U).Coprime (Sum.elim (L a) (L b) i) := by
      intro i
      cases i with
      | inl i => exact hMa.symm.coprime_dvd_right (Finset.dvd_prod_of_mem (L a) (Finset.mem_univ i))
      | inr i => exact hMb.symm.coprime_dvd_right (Finset.dvd_prod_of_mem (L b) (Finset.mem_univ i))
    have hD : ∀ i, D.Coprime (Sum.elim (L a) (L b) i) := by
      intro i
      cases i with
      | inl i => exact hDa i
      | inr i => exact hDb i
    have he := moving_regular_transform_transfer (L a) (L b) (g a) (g b) (hg b)
      (p * U) D (v a) (v b) s hcop hM hD hrel
    simp only [movingRegularCoefficient, map_mul (starRingEnd ℂ)]
    calc
      _ = ((w p : ℂ) * W p a * conj (W p b)) *
          (movingRegularTransform (L a) (g a) (p * U * D) (v a) *
            conj (movingRegularTransform (L b) (g b) (p * U * D) (v b))) := by ring
      _ = _ := by
        rw [he]
        congr 1
        unfold movingRegularTransform
        apply Finset.prod_congr rfl
        intro i _
        cases i <;> rfl
  · rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFullLiveTransformTransfer.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

local instance liveFullTransferSum_neZero {J H : Type*} (Q : J → ℕ) (L : H → ℕ)
    [∀ j, NeZero (Q j)] [∀ i, NeZero (L i)] (i : J ⊕ H) :
    NeZero (Sum.elim Q L i) := by
  cases i <;> dsimp only [Sum.elim] <;> infer_instance

theorem smoothGiantPrior_full_transform_transfer_on_live
    {Y A J H : Type*} [Fintype Y] [Fintype A] [Fintype J] [Fintype H]
    (P I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPI : P ⊆ I)
    (hI : ∀ p ∈ I, 0 < p)
    (φ : ℝ → ℝ) (G : ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (hpos : 0 < smoothGiantMass P φ G)
    (μ : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y) (hμmass : ∑ y, μ y = 1)
    (U : Y → ℕ) (hU : ∀ y, 0 < U y)
    (Q : Y → P → J → ℕ) [∀ y p j, Fact (Q y p j).Prime]
    (gQ : ∀ y p j, ZMod (Q y p j) → ℂ)
    (hQprod : ∀ y p, (∏ j, Q y p j) = (p : ℕ) * U y)
    (giant : J) (S : ∀ y p j, Finset (ZMod (Q y p j)))
    (hgQ : ∀ y p x, ‖gQ y p giant x‖ ≤ 1)
    (hregular : ∀ y p j, j ≠ giant → gQ y p j = normalizedResidueTransform (S y p j))
    (hS : ∀ y p j, j ≠ giant → (S y p j).Nonempty)
    (hSp : ∀ y p j, j ≠ giant → (S y p j).card < Q y p j)
    (L : Y → A → H → ℕ) [∀ y a i, Fact (L y a i).Prime]
    (gL : ∀ y a i, ZMod (L y a i) → ℂ)
    (hgL : ∀ y a i x, gL y a i (-x) = conj (gL y a i x))
    (D : Y → ℕ) (v : Y → A → ℤ) (W : Y → ℕ → A → ℂ)
    (hrowSupport : ∀ y (p : P) a, W y p a ≠ 0 →
      Pairwise (fun i j => (Q y p i).Coprime (Q y p j)) ∧
      ∀ j, (D y).Coprime (Q y p j))
    (hsupport : ∀ y p, p ∈ I → ∀ a, W y p a ≠ 0 →
      Pairwise (fun i j => (L y a i).Coprime (L y a j)) ∧
      (∏ i, L y a i).Coprime (p * U y) ∧ ∀ i, (D y).Coprime (L y a i))
    (N B V : ℕ)
    (hv : ∀ y p, p ∈ I → ∀ a, W y p a ≠ 0 → (v y a).natAbs ≤ N)
    (hL : ∀ y, μ y ≠ 0 → ∀ p, p ∈ I → ∀ a, W y p a ≠ 0 → (∏ i, L y a i) ≤ B)
    (hscale : ∀ y, μ y ≠ 0 → ∀ p, p ∈ I → 2 * N * B ≤ V * (p * U y))
    (hlarge : ∀ y p, p ∈ I → ∀ a, W y p a ≠ 0 →
      ∀ q, q.Prime → q ∣ ∏ i, L y a i → V < q) :
    Real.exp (-smoothGiantLogNormalizer P φ G) *
      ‖∑ y, (μ y : ℂ) * ∑ p : P, (smoothGiantPrior P φ G p : ℂ) *
        ∑ a, W y p a * movingRegularTransform (Sum.elim (Q y p) (L y a))
          (movingSumFactors (Q y p) (L y a) (gQ y p) (gL y a)) (D y) (v y a)‖ ^ 2 ≤
      (∑ y, μ y * (U y : ℝ) * ∑ p ∈ I, φ (Real.log p - G) *
        (pivotDiagonal (fun a => ∏ i, L y a i) (v y)
          (movingRegularCoefficient (L y) (gL y) (D y) (U y) (v y) (W y) p)).re) +
      ‖∑ y, ((μ y * (U y : ℝ) : ℝ) : ℂ) *
        ∑ s ∈ transferFrequencyRange V, ∑ a, ∑ b,
          if validTransferredPivot I
              (v y a * (∏ i, L y b i) - v y b * (∏ i, L y a i)) (s * U y) then
            let p := reconstructedPivot
              (v y a * (∏ i, L y b i) - v y b * (∏ i, L y a i)) (s * U y)
            (φ (Real.log p - G) : ℂ) * W y p a * conj (W y p b) *
              movingRegularTransform (Sum.elim (L y a) (L y b))
                (movingSumFactors (L y a) (L y b) (gL y a) (gL y b)) (D y) s
          else 0‖ := by
  let len (y : Y) (a : A) : ℕ := ∏ i, L y a i
  let c (y : Y) : ℕ → A → ℂ :=
    movingRegularCoefficient (L y) (gL y) (D y) (U y) (v y) (W y)
  let row (y : Y) (p : P) (t : Fin ((p : ℕ) * U y)) : ℂ :=
    movingGuardedRow (Q y p) (gQ y p) (D y) t
  let key (y : Y) (p : P) (a : A) : Fin ((p : ℕ) * U y) :=
    positiveIntegerPivotKey ((p : ℕ) * U y)
      (Nat.mul_pos (hP p p.property).pos (hU y)) (len y a) (v y a)
  have hc (y : Y) (p : ℕ) (a : A) (h : c y p a ≠ 0) : W y p a ≠ 0 := by
    intro hz
    apply h
    simp only [c, movingRegularCoefficient, hz, zero_mul]
  have hrow (y : Y) (p : P) : (∑ t, ‖row y p t‖ ^ 2) ≤ (p : ℕ) * (U y : ℝ) := by
    simpa only [row, Nat.cast_mul] using
      movingGuardedRow_energy (Q y p) (gQ y p) (D y) ((p : ℕ) * U y)
        (hQprod y p) giant (S y p) (hgQ y p) (hregular y p) (hS y p) (hSp y p)
  have ht := smoothGiantPrior_transfer_on_prior P I hP hPI hI φ G hφ hpos μ hμ hμmass U hU
    row hrow len v c
    (fun y p hp a h => (hsupport y p hp a (hc y p a h)).2.1) N B V
    (fun y p hp a h => hv y p hp a (hc y p a h))
    (fun y hy p hp a h => hL y hy p hp a (hc y p a h)) hscale
  have hweight (y : Y) (p : P) (a : A) :
      row y p (key y p a) * c y p a =
        W y p a * movingRegularTransform (Sum.elim (Q y p) (L y a))
          (movingSumFactors (Q y p) (L y a) (gQ y p) (gL y a)) (D y) (v y a) := by
    by_cases hz : W y p a = 0
    · simp only [c, movingRegularCoefficient, hz, zero_mul, mul_zero]
    · have hs := hrowSupport y p a hz
      have hf := moving_full_transform_guarded (Q y p) (L y a) (gQ y p) (gL y a)
        (D y) ((p : ℕ) * U y) (hQprod y p)
        (Nat.mul_pos (hP p p.property).pos (hU y)) (v y a) hs.1 hs.2
        (hsupport y p (hPI p.property) a hz).2.1
      calc
        _ = W y p a * (row y p (key y p a) *
            movingRegularTransform (L y a) (gL y a) ((p : ℕ) * U y * D y) (v y a)) :=
          mul_left_comm _ _ _
        _ = _ := congrArg (fun z : ℂ => W y p a * z) hf.symm
  have hsum : (∑ y, (μ y : ℂ) * ∑ p : P, (smoothGiantPrior P φ G p : ℂ) *
        ∑ a, row y p (key y p a) * c y p a) =
      ∑ y, (μ y : ℂ) * ∑ p : P, (smoothGiantPrior P φ G p : ℂ) *
        ∑ a, W y p a * movingRegularTransform (Sum.elim (Q y p) (L y a))
          (movingSumFactors (Q y p) (L y a) (gQ y p) (gL y a)) (D y) (v y a) := by
    refine Finset.sum_congr (rfl : (Finset.univ : Finset Y) = Finset.univ) ?_
    intro y _
    refine congrArg (fun z : ℂ => (μ y : ℂ) * z) ?_
    refine Finset.sum_congr (rfl : (Finset.univ : Finset P) = Finset.univ) ?_
    intro p _
    refine congrArg (fun z : ℂ => (smoothGiantPrior P φ G p : ℂ) * z) ?_
    exact Finset.sum_congr (rfl : (Finset.univ : Finset A) = Finset.univ)
      (fun a _ => hweight y p a)
  let w (p : ℕ) : ℝ := φ (Real.log p - G)
  let off (y : Y) (s : ℤ) (a b : A)
      (g : ∀ i, ZMod (Sum.elim (L y a) (L y b) i) → ℂ) : ℂ :=
    let d : ℤ := v y a * (len y b : ℤ) - v y b * (len y a : ℤ)
    if validTransferredPivot I d (s * U y) then
      let p := reconstructedPivot d (s * U y)
      (w p : ℂ) * W y p a * conj (W y p b) *
        movingRegularTransform (Sum.elim (L y a) (L y b)) g (D y) s
    else 0
  let live (y : Y) (s : ℤ) (a b : A) : ℂ :=
    off y s a b (movingSumFactors (L y a) (L y b) (gL y a) (gL y b))
  have hoff (y : Y) : movingGiantOffDiagonal I V (U y) (len y) (v y) w (c y) =
      ∑ s ∈ transferFrequencyRange V, ∑ a, ∑ b, live y s a b := by
    refine (movingGiantOffDiagonal_regular_on_live (L y) (gL y) (hgL y) I V (U y) (D y)
      (v y) w (W y) (hsupport y) (hlarge y)).trans ?_
    refine Finset.sum_congr (rfl : transferFrequencyRange V = transferFrequencyRange V) ?_
    intro s _
    refine Finset.sum_congr (rfl : (Finset.univ : Finset A) = Finset.univ) ?_
    intro a _
    refine Finset.sum_congr (rfl : (Finset.univ : Finset A) = Finset.univ) ?_
    intro b _
    let g : ∀ i, ZMod (Sum.elim (L y a) (L y b) i) → ℂ :=
      fun i => match i with | .inl j => gL y a j | .inr j => gL y b j
    have hg : g = movingSumFactors (L y a) (L y b) (gL y a) (gL y b) := by
      funext i
      cases i <;> rfl
    exact congrArg (off y s a b) hg
  have htotal :
      (∑ y, ((μ y * (U y : ℝ) : ℝ) : ℂ) *
        movingGiantOffDiagonal I V (U y) (len y) (v y) w (c y)) =
      ∑ y, ((μ y * (U y : ℝ) : ℝ) : ℂ) *
        ∑ s ∈ transferFrequencyRange V, ∑ a, ∑ b, live y s a b :=
    Finset.sum_congr (rfl : (Finset.univ : Finset Y) = Finset.univ)
      (fun y _ => congrArg (fun z : ℂ => ((μ y * (U y : ℝ) : ℝ) : ℂ) * z) (hoff y))
  let diag : ℝ := ∑ y, μ y * (U y : ℝ) *
    ∑ p ∈ I, w p * (pivotDiagonal (len y) (v y) (c y p)).re
  calc
    _ = _ := congrArg (fun z : ℂ => Real.exp (-smoothGiantLogNormalizer P φ G) * ‖z‖ ^ 2) hsum.symm
    _ ≤ _ := ht
    _ = _ := congrArg (fun z : ℂ => diag + ‖z‖) htotal

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateLiveRaw.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

local instance liveTemplateSum_prime {J I : Type*} (q : J → ℕ) (p : I → ℕ)
    [∀ j, Fact (q j).Prime] [∀ i, Fact (p i).Prime] (i : J ⊕ I) :
    Fact (Sum.elim q p i).Prime := by
  cases i <;> dsimp only [Sum.elim] <;> infer_instance

local instance liveTemplateSum_neZero {J I : Type*} (q : J → ℕ) (p : I → ℕ)
    [∀ j, NeZero (q j)] [∀ i, NeZero (p i)] (i : J ⊕ I) :
    NeZero (Sum.elim q p i) := by
  cases i <;> dsimp only [Sum.elim] <;> infer_instance


theorem movingTemplate_prior_transfer_raw_on_live {σ A : Type} [Fintype σ] [Fintype A]
    (value : σ → ℕ) (hvalue : ∀ a, (value a).Prime)
    (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (P I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPI : P ⊆ I)
    (hI : ∀ p ∈ I, 0 < p) (hφ : ∀ x, 0 ≤ φ x)
    (hpos : 0 < smoothGiantMass P φ (G (n + 1)))
    (hμ : ∀ a, 0 ≤ μ n a) (hμmass : ∑ a, μ n a = 1)
    (X : A → ℕ) (hX : ∀ a, (X a).Prime)
    (y : A → MovingRegularSlot n r m → σ) (v : A → ℤ) (α : A → ℂ)
    (sets : ∀ q : ℕ, Finset (ZMod q))
    (hsets : ∀ a, (sets (value a)).Nonempty)
    (hcard : ∀ a, (sets (value a)).card < value a)
    (ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (hgiant : ∀ a x, ggiant (X a) (-x) = conj (ggiant (X a) x))
    (N H T : ℕ) (hv : ∀ a, (v a).natAbs ≤ N)
    (hH : ∀ (u : TreeLeafIndex n × Fin 4 → σ), (∏ i, μ n (u i)) ≠ 0 →
      ∀ (p : ℕ), p ∈ I → ∀ a,
      movingTemplateTransferWeight value outside μ childBound pivotBound V F φ G
        n r m v α X y u p a ≠ 0 → X a * (∏ i, value (y a i)) ≤ H)
    (hscale : ∀ (u : TreeLeafIndex n × Fin 4 → σ), (∏ i, μ n (u i)) ≠ 0 → ∀ p, p ∈ I →
      2 * N * H ≤ T * (p * ∏ i, value (u i)))
    (hlarge : ∀ a, α a ≠ 0 → ∀ q, q.Prime →
      q ∣ X a * (∏ i, value (y a i)) → T < q) :
    let _ : ∀ a, Fact (X a).Prime := fun a => ⟨hX a⟩
    let _ : ∀ a i, Fact (((value ∘ y a) i)).Prime := fun a i => ⟨hvalue (y a i)⟩
    let greg := normalizedResidueFamily sets
    let U := fun u : TreeLeafIndex n × Fin 4 → σ => ∏ i, value (u i)
    let L := fun a => movingOneGiantModuli (X a) (value ∘ y a)
    let _ : ∀ a i, NeZero (L a i) := fun a i => by
      cases i with
      | inl _ => exact ⟨(hX a).ne_zero⟩
      | inr j => exact ⟨(hvalue (y a j)).ne_zero⟩
    let gL := fun a => movingOneGiantFactors (X a) (value ∘ y a) greg ggiant favorable
    let Q := fun (u : TreeLeafIndex n × Fin 4 → σ) (p : P) =>
      movingOneGiantModuli (p : ℕ) (value ∘ u)
    let _ : ∀ u p i, NeZero (Q u p i) := fun u p i => by
      cases i with
      | inl _ => exact ⟨(hP p p.property).ne_zero⟩
      | inr j => exact ⟨(hvalue (u j)).ne_zero⟩
    let gQ := fun (u : TreeLeafIndex n × Fin 4 → σ) (p : P) =>
      movingOneGiantFactors (p : ℕ) (value ∘ u) greg ggiant favorable
    let W := movingTemplateTransferWeight value outside μ childBound pivotBound V F φ G n r m v α X y
    Real.exp (-smoothGiantLogNormalizer P φ (G (n + 1))) *
      ‖∑ u : TreeLeafIndex n × Fin 4 → σ, ((∏ i, μ n (u i) : ℝ) : ℂ) *
        ∑ p : P, (smoothGiantPrior P φ (G (n + 1)) p : ℂ) *
          ∑ a, W u p a * movingRegularTransform (Sum.elim (Q u p) (L a))
            (movingSumFactors (Q u p) (L a) (gQ u p) (gL a)) outside.prod (v a)‖ ^ 2 ≤
      (∑ u : TreeLeafIndex n × Fin 4 → σ, (∏ i, μ n (u i)) * (U u : ℝ) *
        ∑ p ∈ I, φ (Real.log p - G (n + 1)) *
          (pivotDiagonal (fun a => ∏ i, L a i) v
            (movingRegularCoefficient L gL outside.prod (U u) v (W u) p)).re) +
      ‖∑ u : TreeLeafIndex n × Fin 4 → σ, (((∏ i, μ n (u i)) * (U u : ℝ) : ℝ) : ℂ) *
        ∑ s ∈ transferFrequencyRange T, ∑ a, ∑ b,
          if validTransferredPivot I
              (v a * (∏ i, L b i) - v b * (∏ i, L a i)) (s * U u) then
            let p := reconstructedPivot
              (v a * (∏ i, L b i) - v b * (∏ i, L a i)) (s * U u)
            (φ (Real.log p - G (n + 1)) : ℂ) * W u p a * conj (W u p b) *
              movingRegularTransform (Sum.elim (L a) (L b))
                (movingSumFactors (L a) (L b) (gL a) (gL b)) outside.prod s
          else 0‖ := by
  let : ∀ a, Fact (X a).Prime := fun a => ⟨hX a⟩
  let : ∀ a, Fact (value a).Prime := fun a => ⟨hvalue a⟩
  let : ∀ a i, Fact (((value ∘ y a) i)).Prime := fun a i => ⟨hvalue (y a i)⟩
  let greg := normalizedResidueFamily sets
  let U := fun u : TreeLeafIndex n × Fin 4 → σ => ∏ i, value (u i)
  let Q := fun (u : TreeLeafIndex n × Fin 4 → σ) (p : P) =>
    movingOneGiantModuli (p : ℕ) (value ∘ u)
  let L := fun a => movingOneGiantModuli (X a) (value ∘ y a)
  let : ∀ (u : TreeLeafIndex n × Fin 4 → σ) (p : P) i, Fact (Q u p i).Prime := by
    intro u p i
    cases i with
    | inl _ => exact ⟨hP p p.property⟩
    | inr j => exact ⟨hvalue (u j)⟩
  let gQ := fun (u : TreeLeafIndex n × Fin 4 → σ) (p : P) =>
    movingOneGiantFactors (p : ℕ) (value ∘ u) greg ggiant favorable
  let : ∀ a i, Fact (L a i).Prime := fun a i => by
    cases i <;> dsimp only [L, movingOneGiantModuli, Sum.elim, Function.comp_apply] <;> infer_instance
  let : ∀ a i, NeZero (L a i) := fun a i => by infer_instance
  let gL := fun a => movingOneGiantFactors (X a) (value ∘ y a) greg ggiant favorable
  let W := movingTemplateTransferWeight value outside μ childBound pivotBound V F φ G n r m v α X y
  have hprod (a : A) : (∏ i, L a i) = X a * ∏ i, value (y a i) :=
    movingOneGiantModuli_product (X a) (value ∘ y a)
  have hQprod u p : (∏ i, Q u p i) = (p : ℕ) * U u :=
    movingOneGiantModuli_product (p : ℕ) (value ∘ u)
  have hs u p a (h : W u p a ≠ 0) :=
    movingTemplateTransferWeight_support value outside μ childBound pivotBound V F φ G
      n r m v α X y u p a h
  have hgL a i x : gL a i (-x) = conj (gL a i x) :=
    movingOneGiantFactors_neg (X a) (value ∘ y a) greg ggiant favorable
      (hgiant a) (fun j x => by
        dsimp only [greg]
        rw [normalizedResidueFamily_eq]
        exact normalizedResidueTransform_neg _ x) i x
  have ht := smoothGiantPrior_full_transform_transfer_on_live
    (Y := TreeLeafIndex n × Fin 4 → σ) (A := A)
    (J := Unit ⊕ (TreeLeafIndex n × Fin 4)) (H := Unit ⊕ MovingRegularSlot n r m) P I hP hPI hI φ (G (n + 1)) hφ hpos
    (fun u : TreeLeafIndex n × Fin 4 → σ => ∏ i, μ n (u i))
    (fun u => Finset.prod_nonneg (fun i _ => hμ (u i)))
    (by rw [← Fintype.prod_sum]; simp only [hμmass, Finset.prod_const_one]) U
    (fun u => Finset.prod_pos (fun i _ => (hvalue (u i)).pos)) Q gQ hQprod (.inl ())
    (fun u p i => match i with | .inl _ => ∅ | .inr j => sets (value (u j)))
    (fun u p x => by
      change ‖if favorable (p : ℕ) then complexUnitPhase (ggiant p x) else 0‖ ≤ 1
      split_ifs
      · exact complexUnitPhase_norm_le _
      · simp)
    (fun u p i hi => by
      cases i with
      | inl i => cases i; exact (hi rfl).elim
      | inr j => exact normalizedResidueFamily_eq sets (value (u j)))
    (fun u p i hi => by
      cases i with
      | inl i => cases i; exact (hi rfl).elim
      | inr j => exact hsets (u j))
    (fun u p i hi => by
      cases i with
      | inl i => cases i; exact (hi rfl).elim
      | inr j => exact hcard (u j)) (fun _ => L) (fun _ => gL) (fun _ => hgL) (fun _ => outside.prod) (fun _ => v) W
    (fun u p a hw => ⟨(hs u p a hw).1, (hs u p a hw).2.1⟩)
    (fun u p _ a hw => by
      have h := hs u p a hw
      refine ⟨h.2.2.1, ?_, h.2.2.2.2⟩
      have hc := h.2.2.2.1
      change (∏ i, L a i).Coprime (∏ i, movingOneGiantModuli p (value ∘ u) i) at hc
      simpa only [L, U, movingOneGiantModuli_product, Function.comp_apply] using hc)
    N H T (fun _ _ _ a _ => hv a) (fun u hu p hp a ha => (hprod a).trans_le (hH u hu p hp a ha))
    hscale (fun _ _ _ a hw q hq hd =>
      hlarge a (left_ne_zero_of_mul hw) q hq ((hprod a) ▸ hd))
  with_reducible exact ht

end Ostmann

end OAI

end
