import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingTemplateLiveRaw
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingHarmonicMassBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopConditions
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FrequencyBulkSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogIntegrand
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPrimeHaarError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedExternalSupportedEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingIntegerRanges
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RangedComplexityBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkMajorant
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingTemplateSymmetrizedDiagonal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBadEventRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternHalfLogGoodIdealIntegral

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternHalfLogGoodMaskedShell.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.movingPattern_half_log_good_masked_whole_shell_rate
    (P : PublishedProgressionInput) (C : ℝ) (hM : MertensEstimate C) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A Wwin Bφ Dφ Cmass gain : ℝ)
    (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (hCmass : 1 ≤ Cmass)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
    (Dlog : ℝ) (hDlog : 0 ≤ Dlog)
    (hloglip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ Dlog * |x - y|)
    (tlog : ℕ) (htlog : tlog ≤ 4 * 2 ^ (n + 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ primeCutoff : ℕ, 3 ≤ primeCutoff ∧
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (lo hi : ℝ) (_hlo : 1 ≤ lo) (_hhi : lo ≤ hi),
      hi - lo ≤ Real.exp (Wwin * m) →
      ∀ (Bidx Cidx : Type) [Fintype Bidx] [Fintype Cidx] (N : ℕ)
        (e : Fin (N + 1) ≃ Bidx ⊕ Cidx) (tierB : Bidx → ℕ) (tierC : Cidx → ℕ)
        (t : Bool → FrequencyTree ℤ (n + 2))
        (Sfreq : Finset ℤ) (ft : FrequencyTree (Sfreq × Sfreq) (n + 2)) (Nfreq : ℕ)
        (small : TreeLeafTuple (List Bidx) (n + 2))
        (slot : (TreeLeafIndex (n + 2) × Fin m) ↪ Bidx)
        (perm : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m))
        (pattern : Bool × MovingSampleIndex (n + 2) → Cidx)
        (rep : ∀ c, {i : Bool × MovingSampleIndex (n + 2) // pattern i = c})
        (primes : Finset ℕ) (_hprimes : ∀ p ∈ primes, p.Prime) [Nonempty primes]
        (childBound pivotBound : ℕ → ℕ)
        (f : ℤ → ℂ)
        (outside : List ℕ) [NeZero ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2))]
        (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
        (_hc : Pairwise (fun i j => (bulkResidueModuli ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2)) p i).Coprime (bulkResidueModuli ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2)) p j)))
        [NeZero (∏ i, bulkResidueModuli ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2)) p i)]
        (Dq : ∀ i, (ZMod (p i))ˣ) (sets : ∀ i, Finset (ZMod (p i)))
        (β : Fin m → ℝ)
        (primeLo cutoff : ℕ) (tier : primes → ℕ) (X : ℝ) (_j₀ : TreeLeafIndex (n + 2) × Fin m)
        (φ : ℝ → ℝ) (G : ℕ → ℝ)
        (global : Finset ℕ)
        (μ : ℕ → primes → ℝ) (ν : Bidx → primes → ℝ)
        (logSlots : Fin tlog → List (Fin (N + 1))) (cb : ℝ)
        (active : Fin (movingPatternRegularSlots e (n + 2) m small slot).length → Bool)
        (Eprior αall βint Vint Uall : ℝ)
        (sreg : ℤ) (setsReg : ∀ q : ℕ, Finset (ZMod q))
        (Jleft Jright : ℝ) (diagonal : Bool) (uG vG rG sG center : ℝ),
      let M := ∏ i, bulkResidueModuli ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2)) p i
      let S := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
        (Real.exp ((6 / 1000 : ℝ) * L))
      (∀ j, (logSlots j).length ≤ 2 ^ (n + 2) * (r₀ + m + 4 * (n + 2))) →
      1 ≤ uG → 1 ≤ rG → uG ≤ vG → rG ≤ sG → vG ≤ uG + 1 → sG ≤ rG + 1 → vG ≤ center + 1 →
      (∀ b : Bool, ∀ i ∈ flattenMovingSlots (n + 2) ((fun _ => small) b), i ∉ Set.range slot) →
      (∀ i, (n + 2) ≤ tierB i) → (∀ i, tierC (pattern i) = movingSampleTier i.2) →
      (∀ b : Bool, MovingLeafLengthLE (n + 2) ((fun _ => small) b) r₀) →
      t = (fun b => frequencyTreeMap Subtype.val (n + 2) (frequencyPairProjection Sfreq (n + 2) b ft)) →
      (∀ s ∈ Sfreq, s ≠ 0) → (∀ s ∈ Sfreq, s.natAbs ≤ Nfreq) →
      (∀ s, ‖f s‖ ≤ 1) →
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
      M ≤ bulkProgressionCutoff L →
      pageAtModulus M (selectedPageZero P (bulkProgressionCutoff L)) =
        pageAtModulus ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2))
          (selectedPageZero P (bulkProgressionCutoff L)) →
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
        (movingPatternRegularSlots e (n + 2) m small slot).get j ∉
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
      (∀ j, j < (n + 2) → ∀ a, μ j a ≠ 0 → tier a = j) →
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
      ‖∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) (n + 2) pattern
        (fun x => ((∏ j, bulkLogCutoffWeight (fun i => ((x i : ℕ) : ℝ)) cb (logSlots j) : ℝ) : ℂ) *
        movingOriginalPatternMatchedObservable e t small slot perm pattern primes _hprimes
          p (fun i => normalizedResidueTransform (sets i)) Dq
          (movingPatternRegularSlots e (n + 2) m small slot).get active sreg
          (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
            (movingPatternRegularSlots e (n + 2) m small slot))
          (normalizedResidueFamily setsReg) f outside childBound pivotBound ψ X lo hi φ G
          Jleft Jright diagonal uG vG rG sG center x) x‖ ≤
        ((2 : ℝ) ^ Fintype.card Cidx *
          (Real.exp (Cmass * L)) ^ (4 * (n + 2) * 2 ^ (n + 2) - Fintype.card Cidx)) *
          (Real.exp (-gain * m) +
            Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
            4 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))) := by
  obtain ⟨ε, hε, hε1, primeCutoff, hpc, hmain⟩ :=
    P.movingPattern_half_log_original_good_sharp ψ n r₀ k A Wwin Bφ Dφ 1 Cmass Cmass gain
      hA hWwin (by norm_num) hCmass hBφ hDφ hCmass Dlog hDlog hloglip tlog htlog
  refine ⟨ε, hε, hε1, primeCutoff, hpc, ?_⟩
  filter_upwards [hmain, whole_shell_arithmetic_cells C Cmass hM hCmass] with L hrate hcells
  dsimp only
  intro lo hi hlo hhi hwindow Bidx Cidx _ _ N e tierB tierC t Sfreq ft Nfreq small slot perm pattern rep
    primes hprimes _ childBound pivotBound f outside _ p _ hc _ Dq sets β
    primeLo cutoff tier X j₀ φ G global μ ν logSlots cb active Eprior αall βint Vint Uall sreg setsReg Jleft Jright diagonal uG vG rG sG center
    hslots huG hrG huvG hrsG hvG hsG hvcenter hsmall hB htier hsmallLen ht hS hN hf hm hp
    hsets hsetsp hpupper hgood hdlo hdhi hβ hbias hMQ hpage hφ hlip hφout hShell hdel hout hν
    hμ0 hν0 hμmass hνmass hEprior hαall hβint hVint hUall
    hμbound hμall hνall hμmax hμmin hvalues hactive houtcover hinjp huBig hrBig
    hNfreq hEup hαup hβup hVeq hUlog _hUup hμtier hνtier hNlo hNcut hcutlo hμlo hνlo
    hupper hpband hdeleteμ hdeletep hdeleteν hsreg hsregN hsetsReg
  let m := spectatorBulkCount k L
  let a : ℝ := (4 / 1000) * L
  let b : ℝ := (6 / 1000) * L
  let u := fun (_ : TreeLeafIndex (n + 2) × Fin m) => wholeShellLower a b
  let v := fun (_ : TreeLeafIndex (n + 2) × Fin m) => wholeShellUpper a b
  let M := ∏ i, bulkResidueModuli ((frequencyModelBase Sfreq (n + 2) ft) ^ ((n + 2) - 1 + 2)) p i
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
  have hmem (b : Bool) (s : ℤ) (hs : s ∈ allFrequencyList (n + 2) (t b)) : s ∈ Sfreq := by
    rw [ht] at hs
    exact allFrequencyList_subtype_mem Sfreq (n + 2) (frequencyPairProjection Sfreq (n + 2) b ft) s hs
  have hfreq (b : Bool) (s : ℤ) (hs : s ∈ allFrequencyList (n + 2) (t b)) : s ≠ 0 :=
    hS s (hmem b s hs)
  have hV (b : Bool) (s : ℤ) (hs : s ∈ allFrequencyList (n + 2) (t b)) :
      |(s : ℝ)| ≤ Real.exp (A * m) := by
    have hn : (s.natAbs : ℝ) ≤ Nfreq := by exact_mod_cast hN s (hmem b s hs)
    exact (show |(s : ℝ)| ≤ Nfreq by simpa only [Nat.cast_natAbs, Int.cast_abs] using hn).trans hNfreq
  have hone (side : Bool) :
      ‖movingDataWeight (fun {_} _ => f) (fun _ _ _ _ => 1)
        (movingPatternFinBulkData e (n + 2) m t (fun _ => small) slot perm pattern side)‖ ≤ 1 :=
    movingDataWeight_unit_norm_le_one _ (fun s _ => hf s) _
  have hamp : 2 * (‖movingDataWeight (fun {_} _ => f) (fun _ _ _ _ => 1)
      (movingPatternFinBulkData e (n + 2) m t (fun _ => small) slot perm pattern false)‖ *
    ‖movingDataWeight (fun {_} _ => f) (fun _ _ _ _ => 1)
      (movingPatternFinBulkData e (n + 2) m t (fun _ => small) slot perm pattern true)‖) ≤
      Real.exp (1 * (m : ℝ)) := by
    have hn := mul_le_mul (hone false) (hone true) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have he := Real.add_one_le_exp (1 * (m : ℝ))
    nlinarith only [hn, hmR, he]
  exact hrate lo hi hlo hhi hwindow Bidx Cidx (Fin (wholePrimeGridCount b)) N e tierB tierC
    t Sfreq ft Nfreq small slot perm pattern rep primes hprimes childBound pivotBound hfreq f
    outside p hc Dq sets β X j₀ φ G u v (fun x _ => deleted x) (fun _ => S \ global)
    μ ν logSlots cb active sreg setsReg Jleft Jright diagonal
    Eprior αall βint Vint Uall uG vG rG sG center
    hslots huG hrG huvG hrsG hvG hsG hvcenter (hsmall false) hB htier (hsmallLen false)
    ht hS hN hf hm hp hV
    hsets hsetsp hpupper hgood hdlo hdhi hβ hbias hamp hMQ hpage hφ hlip hφout hcard (fun _ => hunit) (fun _ => hlow)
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
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternHalfLogGoodMaskedPriors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.movingPattern_half_log_good_selected_masked_priors_rate
    (P : PublishedProgressionInput) (C : ℝ) (hM : MertensEstimate C) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A Wwin Bφ Dφ c K gain : ℝ)
    (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (hc : 0 < c) (hK : 0 ≤ K)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
    (Dlog : ℝ) (hDlog : 0 ≤ Dlog)
    (hloglip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ Dlog * |x - y|)
    (tlog : ℕ) (htlog : tlog ≤ 4 * 2 ^ (n + 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ primeCutoff : ℕ, 3 ≤ primeCutoff ∧
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      let Cmass := K + 1
      ∀ (lo hi : ℝ) (_hlo : 1 ≤ lo) (_hhi : lo ≤ hi),
      hi - lo ≤ Real.exp (Wwin * m) →
      ∀ (Bidx Cidx : Type) [Fintype Bidx] [Fintype Cidx] (N : ℕ)
        (e : Fin (N + 1) ≃ Bidx ⊕ Cidx) (tierB : Bidx → ℕ)
        (t : Bool → FrequencyTree ℤ (n + 2))
        (Sfreq : Finset ℤ) (ft : FrequencyTree (Sfreq × Sfreq) (n + 2)) (Nfreq : ℕ)
        (small : TreeLeafTuple (List Bidx) (n + 2))
        (slot : (TreeLeafIndex (n + 2) × Fin m) ↪ Bidx)
        (perm : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m))
        (pattern : Bool × MovingSampleIndex (n + 2) → Cidx)
        (_rep : ∀ c, {i : Bool × MovingSampleIndex (n + 2) // pattern i = c})
        (primes : Finset ℕ) (_hprimes : ∀ p ∈ primes, p.Prime) [Nonempty primes]
        (childBound pivotBound : ℕ → ℕ)
        (f : ℤ → ℂ)
        (outside : List ℕ)
        (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
        (Dq : ∀ i, (ZMod (p i))ˣ) (sets : ∀ i, Finset (ZMod (p i)))
        (β : Fin m → ℝ)
        (primeLo cutoff : ℕ) (tier : primes → ℕ) (X : ℝ) (_j₀ : TreeLeafIndex (n + 2) × Fin m)
        (φ : ℝ → ℝ) (G : ℕ → ℝ)
        (global : Finset ℕ)
        (Qμ : ℕ → Finset ℕ) (Qν : Bidx → Finset ℕ)
        (logSlots : Fin tlog → List (Fin (N + 1))) (cb : ℝ)
        (active : Fin (movingPatternRegularSlots e (n + 2) m small slot).length → Bool)
        (sreg : ℤ) (setsReg : ∀ q : ℕ, Finset (ZMod q))
        (Jleft Jright : ℝ) (diagonal : Bool) (uG vG rG sG center : ℝ),
      let μ := fun j => primeSubsetPrior primes (Qμ j)
      let ν := fun j => primeSubsetPrior primes (Qν j)
      let Eprior := Real.exp (Cmass * L)
      let S := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
        (Real.exp ((6 / 1000 : ℝ) * L))
      (∀ j, (logSlots j).length ≤ 2 ^ (n + 2) * (r₀ + m + 4 * (n + 2))) →
      1 ≤ uG → 1 ≤ rG → uG ≤ vG → rG ≤ sG → vG ≤ uG + 1 → sG ≤ rG + 1 → vG ≤ center + 1 →
      (∀ b : Bool, ∀ i ∈ flattenMovingSlots (n + 2) ((fun _ => small) b), i ∉ Set.range slot) →
      (∀ i, (n + 2) ≤ tierB i) →
      (∀ b : Bool, MovingLeafLengthLE (n + 2) ((fun _ => small) b) r₀) →
      t = (fun b => frequencyTreeMap Subtype.val (n + 2) (frequencyPairProjection Sfreq (n + 2) b ft)) →
      (∀ s ∈ Sfreq, s ≠ 0) → (∀ s ∈ Sfreq, s.natAbs ≤ Nfreq) →
      (∀ s, ‖f s‖ ≤ 1) →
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
        (movingPatternRegularSlots e (n + 2) m small slot).get j ∉
          Set.range (movingPatternBulkEmbedding e slot)) →
      (∀ q ∈ outside, ∃ i, p i = q) →
      Function.Injective p →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ center →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ rG →
      (Nfreq : ℝ) ≤ Real.exp (A * m) →
      (∀ j, j < (n + 2) → ∀ q : primes, (q : ℕ) ∈ Qμ j → tier q = j) →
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
      (∀ z, selectedPageZero P (bulkProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ i, p i ≠ q) →
      sreg ≠ 0 → sreg.natAbs ≤ Nfreq →
      (∀ q, q.Prime → (setsReg q).Nonempty ∧ (setsReg q).card < q) →
      ‖∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) (n + 2) pattern
        (fun x => ((∏ j, bulkLogCutoffWeight (fun i => ((x i : ℕ) : ℝ)) cb (logSlots j) : ℝ) : ℂ) *
        movingOriginalPatternMatchedObservable e t small slot perm pattern primes _hprimes
          p (fun i => normalizedResidueTransform (sets i)) Dq
          (movingPatternRegularSlots e (n + 2) m small slot).get active sreg
          (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
            (movingPatternRegularSlots e (n + 2) m small slot))
          (normalizedResidueFamily setsReg) f outside childBound pivotBound ψ X lo hi φ G
          Jleft Jright diagonal uG vG rG sG center x) x‖ ≤
        ((2 : ℝ) ^ Fintype.card Cidx *
          Eprior ^ (4 * (n + 2) * 2 ^ (n + 2) - Fintype.card Cidx)) *
          (Real.exp (-gain * m) +
            Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
            4 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))) := by
  have hfamily := selected_harmonic_family_bounds c K hc hK
  let Cmass := K + 1
  have hCmass : 1 ≤ Cmass := hfamily.1
  obtain ⟨ε, hε, hε1, primeCutoff, hpc, hmain⟩ :=
    P.movingPattern_half_log_good_masked_whole_shell_rate C hM ψ n r₀ k A Wwin Bφ Dφ Cmass gain
      hA hWwin hCmass hBφ hDφ Dlog hDlog hloglip tlog htlog
  refine ⟨ε, hε, hε1, primeCutoff, hpc, ?_⟩
  filter_upwards [hmain, movingFrequencyModel_bulk_range (n + 2) k A hA,
    eventually_ge_atTop (max 1 (-Real.log c))] with L hrate hmod hL
  dsimp only
  intro lo hi hlo hhi hwindow Bidx Cidx _ _ N e tierB t Sfreq ft Nfreq small slot perm pattern rep
    primes hprimes _ childBound pivotBound f outside p _ Dq sets β
    primeLo cutoff tier X j₀ φ G global Qμ Qν logSlots cb active sreg setsReg Jleft Jright diagonal uG vG rG sG center
    hslots huG hrG huvG hrsG hvG hsG hvcenter hsmall hB hsmallLen ht hS hN hf hm hp
    hsets hsetsp hpupper hgood hdlo hdhi hβ hbias hφ hlip hφout hShell hdel hout hν
    hμP hνP hμmass hνmass hμrange hνrange hactive houtcover hinjp huBig hrBig
    hNfreq hμtier hνtier hNlo hNcut hcutlo hloReal hupper hpband hdeleteμ hdeletep hdeleteν hdeletebulk hsreg hsregN hsetsReg
  let μ := fun j => primeSubsetPrior primes (Qμ j)
  let ν := fun j => primeSubsetPrior primes (Qν j)
  let α := Real.exp (Cmass * L - Real.exp ((39 / 10000 : ℝ) * L))
  let βint := Real.exp (Cmass * L - Real.exp ((1 / 100 : ℝ) * L))
  let Vint := Real.exp ((1 / 100 : ℝ) * L)
  let Uall := Real.exp (Real.exp ((11 / 1000 : ℝ) * L))
  obtain ⟨hμ0, hν0, hμsum, hνsum, hμbound, hμα, hνα, hμβ, hμmin⟩ :=
    hfamily.2 L hL primes Bidx Qμ Qν hμP hνP hμmass hνmass hμrange hνrange
  have htiers := selected_harmonic_family_tiers primes Bidx (n + 2) Qμ Qν tier tierB hμtier hνtier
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
  let : NeZero (frequencyModelBase Sfreq (n + 2) ft ^ ((n + 2) - 1 + 2)) := ⟨Nat.ne_of_gt hrpos⟩
  let : NeZero (∏ i, bulkResidueModuli (frequencyModelBase Sfreq (n + 2) ft ^ ((n + 2) - 1 + 2)) p i) :=
    ⟨Nat.ne_of_gt hMpos⟩
  have hpage := frequencyModel_bulk_page_projection Sfreq (n + 2) Nfreq cutoff ft
    (fun s hs => ⟨hS s hs, hN s hs⟩) hNcut p (selectedPageZero P (bulkProgressionCutoff L))
    (fun i => ⟨Fact.out, (hpband i).1⟩)
    (fun z hz q hq i => (hdeletebulk z hz q hq i).symm)
  by_cases htier : ∀ i, movingSampleTier (rep (pattern i)).val.2 = movingSampleTier i.2
  ·
    exact hrate lo hi hlo hhi hwindow Bidx Cidx N e tierB (fun c => movingSampleTier (rep c).val.2) t Sfreq ft Nfreq
      small slot perm pattern rep primes hprimes childBound pivotBound f outside p hcop Dq sets β
      primeLo cutoff tier X j₀ φ G global μ ν logSlots cb active (Real.exp (Cmass * L)) α βint Vint Uall sreg setsReg Jleft Jright diagonal uG vG rG sG center
      hslots huG hrG huvG hrsG hvG hsG hvcenter hsmall hB htier hsmallLen ht hS hN hf hm hp
      hsets hsetsp hpupper hgood hdlo hdhi hβ hbias hMQ hpage hφ hlip hφout hShell hdel hout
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
        movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) (n + 2) pattern H x = 0 :=
      movingPattern_zero_of_inconsistent_tiers e μ ν (fun q : primes => (q : ℕ))
        pattern rep tier htiers.1 htier H x
    dsimp only [μ, ν] at hz
    simp only [hz, Finset.sum_const_zero, norm_zero]
    positivity

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingScheduledLeafCongruence.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem recursiveTransferWeight_scheduled_leaf_congr {State : Type*}
    (sys : TransferHistorySystem State) (F H : State → ℤ → ℂ)
    (cutoff : State → ℤ → ℤ → ℤ → ℝ) (V : ℕ → ℕ)
    (hF : ∀ x s, s.natAbs ≤ V 0 → F x s = H x s)
    (n : ℕ) (x : State) (t : ScheduledFrequencyIndex V n) :
    recursiveTransferWeight sys F cutoff n x (scheduledFrequencyHistory V n t) =
      recursiveTransferWeight sys H cutoff n x (scheduledFrequencyHistory V n t) := by
  induction n generalizing x with
  | zero => exact hF x t.val ((mem_transferFrequencyRange _ _).mp t.property)
  | succ n ih =>
    simp only [scheduledFrequencyHistory, recursiveTransferWeight]
    rw [ih _ t.2.1, ih _ t.2.2]

theorem recursiveTransferWeight_rooted_leaf_congr {State : Type*}
    (sys : TransferHistorySystem State) (F H : State → ℤ → ℂ)
    (cutoff : State → ℤ → ℤ → ℤ → ℝ) (V : ℕ → ℕ)
    (hF : ∀ x s, s.natAbs ≤ V 0 → F x s = H x s)
    (n : ℕ) (s : ℤ) (hs : s.natAbs ≤ V n) (x : State)
    (t : MovingDescendantFrequencyIndex V n) :
    recursiveTransferWeight sys F cutoff n x (movingRootedFrequencyTree V n s t) =
      recursiveTransferWeight sys H cutoff n x (movingRootedFrequencyTree V n s t) := by
  let root : transferFrequencyRange (V n) := ⟨s, (mem_transferFrequencyRange _ _).mpr hs⟩
  let d := (scheduledFrequencyRootEquiv V n).symm (root, t)
  have he : scheduledFrequencyHistory V n d = movingRootedFrequencyTree V n s t := by
    rw [scheduledFrequencyRootEquiv_history]
    simp only [d, Equiv.apply_symm_apply, root]
  rw [← he]
  exact recursiveTransferWeight_scheduled_leaf_congr sys F H cutoff V hF n x d

theorem movingFrequencyCoefficient_leaf_congr {P : Type} [Fintype P]
    (value : P → ℕ) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F H : MovingSlotState P → ℤ → ℂ)
    (hF : ∀ x s, s.natAbs ≤ V 0 → F x s = H x s)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ) (s : ℤ) (hs : s.natAbs ≤ V n)
    (small bulk : TreeLeafTuple (List P) n) (XL XR : ℕ) :
    movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G n s small bulk XL XR =
      movingFrequencyCoefficient value outside μ childBound pivotBound V H φ G n s small bulk XL XR := by
  unfold movingFrequencyCoefficient
  apply Finset.sum_congr rfl
  intro t _
  rw [movingSupportedSampledWeight_eq, movingSupportedSampledWeight_eq]
  unfold movingCompensatedAverage
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  unfold movingSupportedSampleTerm
  rw [recursiveTransferWeight_rooted_leaf_congr _ F H _ V hF n s hs]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingCompactLeaf.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingCompactLeaf (V : ℕ) (s : ℤ) : ℂ :=
  if s.natAbs ≤ V then if s = 0 then 0 else 1 else 0

theorem movingCompactLeaf_zero (V : ℕ) : movingCompactLeaf V 0 = 0 := by
  simp [movingCompactLeaf]

theorem movingCompactLeaf_norm (V : ℕ) (s : ℤ) :
    ‖movingCompactLeaf V s‖ ≤ if s.natAbs ≤ V then 1 else 0 := by
  unfold movingCompactLeaf
  split_ifs <;> simp

theorem movingOriginalLeaf_congr {σ I : Type*}
    (value : σ → ℕ) (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (f h : ℤ → ℂ) (s : ℤ) (hs : f s = h s)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (x : MovingSlotState σ) :
    movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi x s =
      movingOriginalLeaf value q (fun _ => h) g Dq S ψ X lo hi x s := by
  simp only [movingOriginalLeaf, movingWindowLeaf, movingDataLeaf, hs]

theorem movingFrequencyCoefficient_original_leaf_congr {σ I : Type} [Fintype σ]
    (value : σ → ℕ) (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (outside : List ℕ) (μ : ℕ → σ → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (f h : ℤ → ℂ) (hf : ∀ s, s.natAbs ≤ V 0 → f s = h s)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (s : ℤ) (hs : s.natAbs ≤ V n)
    (small bulk : TreeLeafTuple (List σ) n) (XL XR : ℕ) :
    movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G n s small bulk XL XR =
    movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (fun _ => h) g Dq S ψ X lo hi) φ G n s small bulk XL XR := by
  apply movingFrequencyCoefficient_leaf_congr value outside μ childBound pivotBound V
    _ _ _ φ G n s hs small bulk XL XR
  intro x z hz
  exact movingOriginalLeaf_congr value q f h z (hf z hz) g Dq S ψ X lo hi x

theorem movingWeightedMatchedCorrelation_leaf_congr {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ)
    (f h : ℤ → ℂ) (hf : ∀ s, s.natAbs ≤ V 0 → f s = h s)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (small : TreeLeafTuple (List B) n) (bulk : Bool → TreeLeafTuple (List B) n)
    (W : ℤ → (B → σ) → ℝ → ℝ → ℂ) (u v r w center : ℝ) :
    movingWeightedMatchedCorrelation q value outside μ ν childBound pivotBound V f g Dq S
      ψ X lo hi φ G n small bulk W u v r w center =
    movingWeightedMatchedCorrelation q value outside μ ν childBound pivotBound V h g Dq S
      ψ X lo hi φ G n small bulk W u v r w center := by
  unfold movingWeightedMatchedCorrelation
  apply Finset.sum_congr rfl
  intro s _
  have he := movingFrequencyCoefficient_original_leaf_congr value q outside μ
    childBound pivotBound V f h hf g Dq S ψ X lo hi φ G n s.val
    ((mem_transferFrequencyRange _ _).mp s.property)
  simp_rw [he]

theorem movingTemplateCoefficient_original_leaf_congr {σ I : Type} [Fintype σ]
    (value : σ → ℕ) (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (outside : List ℕ) (μ : ℕ → σ → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (f h : ℤ → ℂ) (hf : ∀ s, s.natAbs ≤ V 0 → f s = h s)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n r m : ℕ) (s : ℤ) (hs : s.natAbs ≤ V n)
    (y : MovingRegularSlot n r m → σ) (XL XR : ℕ) :
    movingTemplateCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G n r m s y XL XR =
    movingTemplateCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (fun _ => h) g Dq S ψ X lo hi) φ G n r m s y XL XR :=
  movingFrequencyCoefficient_original_leaf_congr value q outside μ childBound pivotBound V
    f h hf g Dq S ψ X lo hi φ G n s hs _ _ XL XR

theorem movingWeightedMatchedCorrelation_compact {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (small : TreeLeafTuple (List B) n) (bulk : Bool → TreeLeafTuple (List B) n)
    (W : ℤ → (B → σ) → ℝ → ℝ → ℂ) (u v r w center : ℝ) :
    movingWeightedMatchedCorrelation q value outside μ ν childBound pivotBound V
      (fun s => if s = 0 then 0 else 1) g Dq S ψ X lo hi φ G n small bulk W u v r w center =
    movingWeightedMatchedCorrelation q value outside μ ν childBound pivotBound V
      (movingCompactLeaf (V 0)) g Dq S ψ X lo hi φ G n small bulk W u v r w center := by
  apply movingWeightedMatchedCorrelation_leaf_congr
  intro s hs
  simp only [movingCompactLeaf, hs, ite_true]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingCompactEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem mixedExternalAverage_frequency_congr {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (N : ℕ) (u v r w center : ℝ)
    (F H : ℤ → (B → A) → ℝ → ℝ → ℂ)
    (h : ∀ s, s.natAbs ≤ N → ∀ y x z, F s y x z = H s y x z) :
    mixedExternalAverage ν N u v r w center F =
      mixedExternalAverage ν N u v r w center H := by
  rw [mixedExternalAverage_finite, mixedExternalAverage_finite]
  apply Finset.sum_congr rfl
  intro x _
  rw [h x.1.val ((mem_transferFrequencyRange _ _).mp x.1.property)]

theorem movingTemplate_compact_energy {σ I : Type} [Fintype σ]
    (value : σ → ℕ) (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n r m : ℕ) (law : MovingRegularSlot n r m → σ → ℝ)
    (W : ℤ → (MovingRegularSlot n r m → σ) → ℝ → ℝ → ℂ)
    (u v a b center : ℝ) :
    mixedExternalAverage law (V n) u v a b center (fun s y x z =>
      (‖movingTemplateCoefficient value outside μ childBound pivotBound V
        (movingOriginalLeaf value q (fun _ s => if s = 0 then 0 else 1)
          g Dq S ψ X lo hi) φ G n r m s y ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊‖ ^ 2 : ℂ) * W s y x z) =
    mixedExternalAverage law (V n) u v a b center (fun s y x z =>
      (‖movingTemplateCoefficient value outside μ childBound pivotBound V
        (movingOriginalLeaf value q (fun _ => movingCompactLeaf (V 0))
          g Dq S ψ X lo hi) φ G n r m s y ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊‖ ^ 2 : ℂ) * W s y x z) := by
  apply mixedExternalAverage_frequency_congr
  intro s hs y x z
  rw [movingTemplateCoefficient_original_leaf_congr value q outside μ childBound pivotBound V
    (fun s => if s = 0 then 0 else 1) (movingCompactLeaf (V 0))
    (fun s hs => by simp only [movingCompactLeaf, hs, ite_true])
    g Dq S ψ X lo hi φ G n r m s hs]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateLogCorrelation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem mixedExternalAverage_support_const_mul {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (N : ℕ) (u v a b center : ℝ) (c : ℂ)
    (F H : ℤ → (B → A) → ℝ → ℝ → ℂ)
    (h : ∀ y, (∏ j, ν j (y j)) ≠ 0 → ∀ s x z, F s y x z = c * H s y x z) :
    mixedExternalAverage ν N u v a b center F =
      c * mixedExternalAverage ν N u v a b center H := by
  unfold mixedExternalAverage
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : (∏ j, ν j (y j)) = 0
  · simp only [hy, Complex.ofReal_zero, zero_mul, mul_zero]
  · simp_rw [h y hy, complexIntegerInterval_const_mul, complexPrimeInterval_const_mul]
    ring

theorem movingTemplate_log_correlation_eq
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n r m k : ℕ) (hn : n ≤ k)
    (tier : P → ℕ) (outside : List ℕ) (cb cd : ℝ)
    (μ : ℕ → P → ℝ) (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (ν : MovingRegularSlot n r m → P → ℝ)
    (hsmall : ∀ y : MovingRegularSlot n r m → P, (∏ j, ν j (y j)) ≠ 0 → ∀ j : TreeLeafIndex n × Fin r,
      tier (y (j.1, .inl j.2)) ≠ k)
    (hbulk : ∀ y : MovingRegularSlot n r m → P, (∏ j, ν j (y j)) ≠ 0 → ∀ j : TreeLeafIndex n × Fin m,
      tier (y (j.1, .inr j.2)) = k)
    (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (active : MovingRegularSlot n r m → Bool) (greg : ∀ q : ℕ, ZMod q → ℂ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v a b center : ℝ)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m)) :
    let slot := movingTemplateBulk n r m
    let bulk := movingPatternBulkLeaves n m slot perm
    let leaf := movingOriginalLeaf Subtype.val p
      (fun T s => (movingBulkLeafLogWeight Subtype.val tier k outside cb cd T : ℂ) * f s)
      g Dq Finset.univ ψ X lo hi
    let coeff := fun s y x z => movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V
      leaf φ G n r m s y ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
    let W := fun s => movingTemplateExternalMultiplier P hP n r m active outside greg s φ Jleft Jright diagonal
    let wgt := fun y => ((∏ j, bulkLogCutoffWeight (fun i => ((y i : ℕ) : ℝ)) cb
      (movingBulkPairedCutoffSlots n bulk j) : ℝ) : ℂ)
    mixedExternalAverage ν (V n) u v a b center (fun s y x z =>
      (coeff s y x z * star (coeff s (selectedBulkSample slot perm y) x z)) * W s y x z) =
    (logCellProfile ((outside.map (fun p => Real.log (p : ℝ))).sum - cd) ^ (2 ^ n + 2 ^ n) : ℝ) *
      movingWeightedMatchedCorrelation p Subtype.val outside μ ν childBound pivotBound V f g Dq Finset.univ
        ψ X lo hi φ G n (movingTemplateSmall n r m) bulk
        (fun s y x z => wgt y * W s y x z) u v a b center := by
  intro slot bulk leaf coeff W wgt
  let plain := fun side (s : ℤ) (y : MovingRegularSlot n r m → P) (x z : ℝ) =>
    movingFrequencyCoefficient Subtype.val outside μ childBound pivotBound V
      (movingOriginalLeaf Subtype.val p (fun _ => f) g Dq Finset.univ ψ X lo hi) φ G n s
      (treeLeafMap (List.map y) n (movingTemplateSmall n r m))
      (treeLeafMap (List.map y) n (bulk side)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
  change mixedExternalAverage ν (V n) u v a b center
    (fun s y x z => (coeff s y x z * star (coeff s (selectedBulkSample slot perm y) x z)) * W s y x z) =
    (logCellProfile ((outside.map (fun p => Real.log (p : ℝ))).sum - cd) ^ (2 ^ n + 2 ^ n) : ℝ) *
      mixedExternalAverage ν (V n) u v a b center
        (fun s y x z => (plain false s y x z * star (plain true s y x z)) * (wgt y * W s y x z))
  apply mixedExternalAverage_support_const_mul
  intro y hy s x z
  have hs : ∀ i ∈ flattenMovingSlots n
      (treeLeafMap (List.map y) n (movingTemplateSmall n r m)), tier i ≠ k := by
    intro i hi
    rw [flattenMovingSlots_map] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    obtain ⟨j, rfl⟩ := (mem_flatten_bulkSlotLeaves n r _ j).mp hj
    exact hsmall y hy j
  have hb : ∀ side i, i ∈ flattenMovingSlots n
      (treeLeafMap (List.map y) n (movingPatternBulkLeaves n m (movingTemplateBulk n r m) perm side)) → tier i = k := by
    intro side i hi
    rw [flattenMovingSlots_map] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    cases side
    · obtain ⟨j, rfl⟩ := (mem_flatten_bulkSlotLeaves n m _ j).mp hj
      exact hbulk y hy j
    · obtain ⟨j, rfl⟩ := (mem_flatten_bulkSlotLeaves n m _ j).mp hj
      exact hbulk y hy (perm.symm j)
  have hp := movingOriginalCoefficientPair_bulk_log Subtype.val tier
    (fun q : P => (hP _ q.property).pos) k outside cb cd μ hμ p (fun _ => f) g Dq Finset.univ
    ψ X lo hi childBound pivotBound V φ G n s
    (treeLeafMap (List.map y) n (movingTemplateSmall n r m))
    (fun side => treeLeafMap (List.map y) n (movingPatternBulkLeaves n m (movingTemplateBulk n r m) perm side))
    hn hs hb ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
  dsimp only [coeff, leaf, plain, W, wgt, slot, bulk]
  unfold movingTemplateCoefficient
  rw [movingFrequencyCoefficient_bulk_action Subtype.val outside μ childBound pivotBound V _ φ G
    n m s (movingTemplateSmall n r m) (movingTemplateBulk n r m) perm y
    ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ (movingTemplateSmall_not_bulk n r m)]
  dsimp only at hp
  have hfalse : movingPatternBulkLeaves n m (movingTemplateBulk n r m) perm false =
      bulkSlotLeaves n m (movingTemplateBulk n r m) := rfl
  have htrue : movingPatternBulkLeaves n m (movingTemplateBulk n r m) perm true =
      bulkSlotLeaves n m (movingTemplateBulk n r m ∘ perm.symm) := rfl
  rw [hfalse, htrue] at hp ⊢
  rw [hp]
  simp only [movingBulkPairedCutoffSlots_map, bulkLogCutoffWeight_map, Function.comp_def]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingAmplitudeSymmetrizedDiagonal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingAmplitude_symmetrized_harmonic_diagonal_le
    (P Pg I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPg : ∀ p ∈ Pg, p.Prime)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (hμ : ∀ j a, 0 ≤ μ j a)
    (childBound pivotBound V : ℕ → ℕ)
    (F : MovingSlotState P → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (G : ℕ → ℝ)
    (n r m : ℕ) (Q : MovingRegularSlot n r m → Finset ℕ)
    (hν : ∀ j k : TreeLeafIndex n × Fin m,
      primeSubsetPrior P (Q (movingTemplateBulk n r m j)) =
        primeSubsetPrior P (Q (movingTemplateBulk n r m k)))
    (hvg : ∀ q : Pg, V n < (q : ℕ)) (hvr : ∀ q : P, V n < (q : ℕ))
    (hsep : ∀ q : Pg, ∀ a : P, (q : ℕ) ≠ (a : ℕ))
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
        ‖movingSymmetrizedTemplateCoefficient Subtype.val outside μ childBound pivotBound V F φ G
          n r m a.2.2.val u a.2.1 p a.1 *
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
  have hd := movingTemplate_symmetrized_harmonic_diagonal_le P Pg hP hPg outside μ childBound pivotBound V
    F hF φ hφ0 hφ1 G (G (n + 1)) n r m Q hν u p hvg hvr hsep greg ggiant favorable
  dsimp only at hd
  let : ∀ a : A, Fact (a.1 : ℕ).Prime := fun a => ⟨hPg _ a.1.property⟩
  let : ∀ a : A, ∀ i, Fact (a.2.1 i : ℕ).Prime := fun a i => ⟨hP _ (a.2.1 i).property⟩
  simpa only [movingSymmetrizedTemplateCoefficient, movingTemplateTransferWeight, movingAmplitudePrior, movingOneGiant_transform_tagged,
    ρ, ν, α, θ, Nat.cast_prod, Function.comp_def]
    using hd

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingAmplitudeSymmetrizedCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingAmplitudeSymmetrizedRegularEnergy
    (P Pg I : Finset ℕ) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (Q : MovingRegularSlot n r m → Finset ℕ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) : ℝ :=
  let ρ := smoothGiantPrior Pg φ (G (n + 1))
  let ν := fun i => primeSubsetPrior P (Q i)
  ∑ u : TreeLeafIndex n × Fin 4 → P, (∏ i, μ n (u i)) * (∏ i, (u i : ℕ) : ℕ) *
    ∑ p ∈ I, φ (Real.log p - G (n + 1)) *
      ∑ a : MovingAmplitudeIndex P Pg n r m V,
        movingAmplitudePrior Pg n r m V ρ ν a *
          ‖movingSymmetrizedTemplateCoefficient Subtype.val outside μ childBound pivotBound V F φ G
            n r m a.2.2.val u a.2.1 p a.1 *
            primeProductTransform greg (p * (∏ i, (u i : ℕ)) * outside.prod * (a.1 : ℕ))
              (∏ i, (a.2.1 i : ℕ)) a.2.2.val‖ ^ 2

theorem movingAmplitude_symmetrized_full_harmonic_cost_le
    (P Pg I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPg : ∀ p ∈ Pg, p.Prime)
    (tier : P → ℕ) (k : ℕ) (outside : List ℕ) (cb cd : ℝ)
    (μ : ℕ → P → ℝ) (hμ0 : ∀ j a, 0 ≤ μ j a)
    (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (G : ℕ → ℝ)
    (n r m : ℕ) (hn : n < k) (Q : MovingRegularSlot n r m → Finset ℕ)
    (hidentical : ∀ j k : TreeLeafIndex n × Fin m,
      primeSubsetPrior P (Q (movingTemplateBulk n r m j)) =
        primeSubsetPrior P (Q (movingTemplateBulk n r m k)))
    (hsmall : ∀ j : TreeLeafIndex n × Fin r, ∀ q : P,
      primeSubsetPrior P (Q (j.1, .inl j.2)) q ≠ 0 → tier q ≠ k)
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, ∀ q : P,
      primeSubsetPrior P (Q (j.1, .inr j.2)) q ≠ 0 → tier q = k)
    (lower : TreeLeafIndex n × Fin r → ℝ)
    (hlower : ∀ j : TreeLeafIndex n × Fin r, ∀ q : P,
      primeSubsetPrior P (Q (j.1, .inl j.2)) q ≠ 0 → Real.exp (lower j) ≤ (q : ℝ))
    (hvg : ∀ q : Pg, V n < (q : ℕ)) (hvr : ∀ q : P, V n < (q : ℕ))
    (hsep : ∀ q : Pg, ∀ a : P, (q : ℕ) ≠ (a : ℕ))
    (Gmin : ℝ) (hX : ∀ q : Pg, Real.exp Gmin ≤ (q : ℝ))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    let Fw := fun x s =>
      (movingBulkLeafLogWeight Subtype.val tier k outside cb cd x.data : ℂ) * F x s
    let K := Real.exp (smoothGiantLogNormalizer Pg φ (G (n + 1)) - Gmin -
      ((∑ j, lower j) + (2 ^ n : ℕ) * (cb - 1))) * ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹)
    movingAmplitudeDiagonal Subtype.val outside μ childBound pivotBound V Fw φ G n r m Pg I
      (smoothGiantPrior Pg φ (G (n + 1))) (fun i => primeSubsetPrior P (Q i)) greg ggiant favorable ≤
      K * movingAmplitudeSymmetrizedRegularEnergy P Pg I outside μ childBound pivotBound V Fw φ G n r m Q greg := by
  intro Fw K
  have hFw x : Fw x 0 = 0 := by simp only [Fw, hF, mul_zero]
  have hdiag := movingAmplitude_symmetrized_harmonic_diagonal_le P Pg I hP hPg outside μ hμ0
    childBound pivotBound V Fw hFw φ hφ0 hφ1 G n r m Q hidentical hvg hvr hsep greg ggiant favorable
  apply hdiag.trans
  dsimp only at hdiag ⊢
  unfold movingAmplitudeSymmetrizedRegularEnergy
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
  by_cases hc : movingSymmetrizedTemplateCoefficient Subtype.val outside μ childBound pivotBound V Fw φ G
      n r m a.2.2.val u a.2.1 p a.1 = 0
  · simp only [hc, zero_mul, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, le_refl]
  have hcost := movingSymmetrizedTemplateCoefficient_full_harmonic_cost_le Subtype.val tier
    (fun q => (hP q q.property).pos) k outside cb cd μ hμ childBound pivotBound V F φ G
    n r m a.2.2.val u hu a.2.1 hn (fun j => hsmall j _ (hν _))
    (fun j => hbulk j _ (hν _)) lower (fun j => hlower j _ (hν _)) p a.1 Q (smoothGiantLogNormalizer Pg φ (G (n + 1)))
    Gmin (hX a.1) hc
  have hpos := mul_nonneg hU (hφ0 (Real.log p - G (n + 1)))
  have hcost' := mul_le_mul_of_nonneg_left hcost
    (mul_nonneg (mul_nonneg hpos hα) (sq_nonneg
      ‖movingSymmetrizedTemplateCoefficient Subtype.val outside μ childBound pivotBound V Fw φ G
        n r m a.2.2.val u a.2.1 p a.1 *
        primeProductTransform greg (p * (∏ i, (u i : ℕ)) * outside.prod * (a.1 : ℕ))
          (∏ i, (a.2.1 i : ℕ)) a.2.2.val‖))
  dsimp only [α] at hcost'
  simp only [Nat.cast_prod] at hcost'
  dsimp only [K]
  simp only [Nat.cast_prod]
  convert hcost' using 1 <;> ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingBadHarmonicBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

noncomputable def movingNonbulkCost (n s : ℕ) : ℝ :=
  (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) *
    (2 : ℝ) ^ (2 ^ n * s) * ((2 ^ n * s).factorial : ℝ)

theorem moving_bad_full_harmonic_bound (n s m : ℕ)
    (mass : MovingRegularSlot n s m → ℝ) (L z C : ℝ) (hL : 0 < L) (hz : 0 < z)
    (hm : (m : ℝ) ≤ z * L)
    (hsmall : ∀ j : TreeLeafIndex n × Fin s, Real.exp (-C * L) ≤ mass (j.1, .inl j.2))
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, L ≤ mass (j.1, .inr j.2)) :
    ((((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) *
      Real.exp ((2 ^ n : ℝ) * m * (-(3 / 4 : ℝ) * Real.log (2 ^ n : ℕ) + 5 / 4))) *
        (((Fintype.card (MovingRegularSlot n s m)).factorial : ℝ) * (∏ i, (mass i)⁻¹)) ≤
      movingNonbulkCost n s * Real.exp (C * L * (2 ^ n * s : ℕ)) *
        Real.exp ((Real.log 2 + Real.log z + Real.log (2 ^ n : ℕ) / 4 + 5 / 4) * (2 ^ n * m : ℕ)) := by
  have h := mul_le_mul_of_nonneg_left
    (movingRegular_factorial_harmonic_bound n s m mass L z C hL hz hm hsmall hbulk)
    (show 0 ≤ (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) *
      Real.exp ((2 ^ n : ℝ) * m * (-(3 / 4 : ℝ) * Real.log (2 ^ n : ℕ) + 5 / 4)) by positivity)
  apply h.trans_eq
  unfold movingNonbulkCost
  rw [show ((2 ^ n : ℝ) * m * (-(3 / 4 : ℝ) * Real.log (2 ^ n : ℕ) + 5 / 4)) =
    ((2 ^ n * m : ℕ) : ℝ) * (-(3 / 4 : ℝ) * Real.log (2 ^ n : ℕ) + 5 / 4) by push_cast; ring]
  have he : Real.exp (((2 ^ n * m : ℕ) : ℝ) * (-(3 / 4 : ℝ) * Real.log (2 ^ n : ℕ) + 5 / 4)) *
      Real.exp ((Real.log 2 + Real.log z + Real.log (2 ^ n : ℕ)) * (2 ^ n * m : ℕ)) =
      Real.exp ((Real.log 2 + Real.log z + Real.log (2 ^ n : ℕ) / 4 + 5 / 4) * (2 ^ n * m : ℕ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = movingNonbulkCost n s * Real.exp (C * L * (2 ^ n * s : ℕ)) *
        (Real.exp (((2 ^ n * m : ℕ) : ℝ) * (-(3 / 4 : ℝ) * Real.log (2 ^ n : ℕ) + 5 / 4)) *
        Real.exp ((Real.log 2 + Real.log z + Real.log (2 ^ n : ℕ)) * (2 ^ n * m : ℕ))) := by
      unfold movingNonbulkCost
      ring
    _ = _ := by rw [he]; rfl

theorem eventual_moving_nonbulk_cost (n s k : ℕ) (hk : 0 < k) (C ε : ℝ)
    (hε : 0 < ε) (hbudget : 4 * C * s ≤ ε * (k : ℝ) ^ 4) :
    ∀ᶠ L : ℝ in atTop,
      movingNonbulkCost n s * Real.exp (C * L * (2 ^ n * s : ℕ)) ≤
        Real.exp (ε * (2 ^ n : ℕ) * (spectatorBulkCount k L : ℝ)) := by
  let F := movingNonbulkCost n s
  let r : ℝ := (2 ^ n : ℕ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hF : 0 < F := by dsimp [F, movingNonbulkCost]; positivity
  have hk4 : 0 < (k : ℝ) ^ 4 := by positivity
  have ht := (spectatorBulkCount_tendsto k hk).eventually
    (eventually_ge_atTop (2 * Real.log F / (ε * r)))
  filter_upwards [ht, eventually_ge_atTop (4 / (k : ℝ) ^ 4), eventually_ge_atTop (0 : ℝ)]
    with L hL hscale hL0
  have hscale' : 4 ≤ (k : ℝ) ^ 4 * L := by
    simpa only [mul_comm L] using (div_le_iff₀ hk4).mp hscale
  have hhalf := spectatorBulkCount_half k L hscale'
  have hc : C * L * (2 ^ n * s : ℕ) ≤ ε / 2 * r * (spectatorBulkCount k L : ℝ) := by
    have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbudget hL0) hr.le
    have hm := mul_le_mul_of_nonneg_left hhalf (mul_nonneg hε.le hr.le)
    dsimp only [r] at hm hb ⊢
    push_cast at hm hb ⊢
    nlinarith
  have hlog : Real.log F ≤ ε / 2 * r * (spectatorBulkCount k L : ℝ) := by
    have hh := (div_le_iff₀ (mul_pos hε hr)).mp hL
    nlinarith
  change F * _ ≤ _
  rw [← Real.exp_log hF, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingBadHarmonicScale.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem eventual_moving_bad_harmonic_scale (n s k : ℕ) (hk : 0 < k)
    (C a ε : ℝ) (ha : 0 < a) (hε : 0 < ε)
    (hbudget : 4 * C * s ≤ ε * (k : ℝ) ^ 4) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ mass : MovingRegularSlot n s m → ℝ,
      (∀ j : TreeLeafIndex n × Fin s, Real.exp (-C * L) ≤ mass (j.1, .inl j.2)) →
      (∀ j : TreeLeafIndex n × Fin m, a * L ≤ mass (j.1, .inr j.2)) →
      ((((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) *
        Real.exp ((2 ^ n : ℝ) * m * (-(3 / 4 : ℝ) * Real.log (2 ^ n : ℕ) + 5 / 4))) *
          (((Fintype.card (MovingRegularSlot n s m)).factorial : ℝ) * (∏ i, (mass i)⁻¹)) ≤
        Real.exp ((Real.log 2 + Real.log ((k : ℝ) ^ 4 / a) +
          Real.log (2 ^ n : ℕ) / 4 + 5 / 4 + ε) * (2 ^ n * m : ℕ)) := by
  filter_upwards [eventual_moving_nonbulk_cost n s k hk C ε hε hbudget,
    eventually_gt_atTop (0 : ℝ)] with L hcost hL
  dsimp only
  intro mass hsmall hbulk
  have hscale : (spectatorBulkCount k L : ℝ) ≤ ((k : ℝ) ^ 4 / a) * (a * L) := by
    convert spectatorBulkCount_upper k L hL.le using 1; field_simp
  have hid : -(C / a) * (a * L) = -C * L := by field_simp
  have he := moving_bad_full_harmonic_bound n s (spectatorBulkCount k L) mass
    (a * L) ((k : ℝ) ^ 4 / a) (C / a) (mul_pos ha hL) (by positivity) hscale
    (by simpa only [hid] using hsmall) hbulk
  have hid' : (C / a) * (a * L) = C * L := by field_simp
  rw [hid'] at he
  apply he.trans
  apply (mul_le_mul_of_nonneg_right hcost (Real.exp_nonneg _)).trans_eq
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingBadDiagonalRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem eventual_moving_bad_diagonal_rate (n s k : ℕ) (hk : 0 < k)
    (Bs BD Bz B C a ε εdiag : ℝ) (ha : 0 < a) (hε : 0 < ε) (hεdiag : 0 ≤ εdiag)
    (hbudget : 4 * C * s ≤ ε * (k : ℝ) ^ 4) (hBz : 9 ≤ Bz)
    (hBD : Bs + 2 * B + (Real.log 2 - Real.log a + 5 / 4 + ε + Real.log 12 + 1 + εdiag) + 6 ≤ BD) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      let z := (k : ℝ) ^ 4
      let r : ℝ := (2 ^ n : ℕ)
      let Δ := spectatorBaseGap Bs z m
      ∀ mass : MovingRegularSlot n s m → ℝ,
      (∀ j : TreeLeafIndex n × Fin s, Real.exp (-C * L) ≤ mass (j.1, .inl j.2)) →
      (∀ j : TreeLeafIndex n × Fin m, a * L ≤ mass (j.1, .inr j.2)) →
      ∀ arch : ℝ, arch ≤ Real.exp (-spectatorStepGap BD Bz z r m) →
      arch *
        (((((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) *
          Real.exp (r * m * (-(3 / 4 : ℝ) * Real.log r + 5 / 4))) *
            (((Fintype.card (MovingRegularSlot n s m)).factorial : ℝ) * (∏ i, (mass i)⁻¹))) *
        Real.exp (r * Δ + (Real.log 12 + 1) * r * m + εdiag * m) ≤
          Real.exp (-(2 * B + 6) * r * m) := by
  filter_upwards [eventual_moving_bad_harmonic_scale n s k hk C a ε ha hε hbudget,
    eventually_gt_atTop (0 : ℝ)] with L hmass hL
  dsimp only at hmass ⊢
  intro mass hsmall hbulk arch harch
  let m := spectatorBulkCount k L
  let z := (k : ℝ) ^ 4
  let r : ℝ := (2 ^ n : ℕ)
  have hr : 1 ≤ r := by dsimp [r]; exact_mod_cast (Nat.one_le_two_pow)
  have hz : 1 ≤ z := by
    dsimp [z]
    exact one_le_pow₀ (by exact_mod_cast hk)
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hlog : Real.log ((k : ℝ) ^ 4 / a) = Real.log z - Real.log a :=
    Real.log_div (by positivity) ha.ne'
  have hnorm := hmass mass hsmall hbulk
  rw [hlog] at hnorm
  have hp : (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) := by simp
  rw [hp] at hnorm
  have hmass0 : 0 ≤ ∏ i, (mass i)⁻¹ := by
    apply Finset.prod_nonneg
    rintro ⟨j, i | i⟩ _
    · exact inv_nonneg.mpr ((Real.exp_pos _).le.trans (hsmall (j, i)))
    · exact inv_nonneg.mpr ((mul_pos ha hL).le.trans (hbulk (j, i)))
  have hdiag : r * spectatorBaseGap Bs z m + (Real.log 12 + 1) * r * m + εdiag * m ≤
      r * spectatorBaseGap Bs z m + (Real.log 12 + 1 + εdiag) * r * m := by
    nlinarith [mul_le_mul_of_nonneg_right hr (mul_nonneg hεdiag hm)]
  have hgap := spectator_diagonal_exponent_bound Bs BD Bz z r m
    (Real.log 2 - Real.log a + 5 / 4 + ε + Real.log 12 + 1 + εdiag) B
    hz hr hm hBz hBD
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul harch hnorm (mul_nonneg (by positivity)
      (mul_nonneg (Nat.cast_nonneg _) hmass0)) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp only [r] at hdiag hgap ⊢
  push_cast at hdiag hgap ⊢
  nlinarith only [hdiag, hgap]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalPrimeStatisticBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingOriginalPrimeStatistic_upper {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (Bφ Dφ : ℝ) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
    (hφnorm : ∀ x, |φ x| ≤ Bφ) (hlip : ∀ x y, |φ x - φ y| ≤ Dφ * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (G : ℕ → ℝ)
    (n m : ℕ) (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, i ∉ Set.range slot)
    (hν : ∀ b a, 0 ≤ ν b a) (hmass : ∀ b, ∑ a, ν b a = 1) (hidentical : ∀ j k, ν (slot j) = ν (slot k))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ)
    (hshort : w ≤ r + 1) (hvcenter : v ≤ center + 1) (E : ℝ) (hE : 0 ≤ E)
    (henergy : (movingOriginalSymmetrizedEnergy q value outside μ ν childBound pivotBound V f g Dq S
      ψ X lo hi φ G n m small slot greg Jleft Jright diagonal u v r w center).re ≤ E) :
    ‖movingOriginalPrimeStatistic q value outside μ ν childBound pivotBound V f g Dq S
      ψ X lo hi φ G n m small slot greg ggiant favorable Jleft Jright diagonal u v r w‖ ^ 2 ≤
      Real.exp (center - u) ^ 2 * diagonalOuterMajorant Bφ Dφ diagonal *
        (2 * V n + 1 : ℕ) * Real.exp 2 * E := by
  let W := fun (_ : ℤ) (_ : B → σ) (x z : ℝ) =>
    giantOuterWeight φ Jleft Jright diagonal ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
  have hC := (diagonalOuterMajorant_pos Bφ Dφ diagonal).le
  have hW (s y x z) : 0 ≤ (W s y x z).re := by
    obtain ⟨a, ha, heq⟩ := giantOuterWeight_positive φ hφ Jleft Jright diagonal
      ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
    change W s y x z = (a : ℂ) at heq
    rw [heq]
    exact ha
  have hWupper (s y x z) : (W s y x z).re ≤ diagonalOuterMajorant Bφ Dφ diagonal := by
    apply (Complex.re_le_norm _).trans
    exact (giantOuterWeight_norm φ Jleft Jright Bφ Dφ hBφ hDφ hφnorm hlip hout diagonal _ _).trans
      (by unfold diagonalOuterMajorant; linarith)
  have hm0 := mixedExternalAverage_re_nonneg ν hν (V n) u v r w center W hW
  have hmb := mixedExternalAverage_mass_bound ν hν hmass (V n) u v r w center
    (diagonalOuterMajorant Bφ Dφ diagonal) hC W hWupper
  have hmupper : (mixedExternalAverage ν (V n) u v r w center W).re ≤
      diagonalOuterMajorant Bφ Dφ diagonal * (2 * V n + 1 : ℕ) * Real.exp 2 := by
    apply hmb.trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (mul_nonneg hC (Nat.cast_nonneg _))
  have hc := movingOriginalPrimeStatistic_cauchy q value outside μ ν childBound pivotBound V f g Dq S
    ψ X lo hi φ hφ G n m small slot hsmall hν hidentical greg ggiant favorable
    Jleft Jright diagonal u v r w center
  have hstep := mul_le_mul_of_nonneg_left henergy
    (mul_nonneg (sq_nonneg (Real.exp (center - u))) hm0)
  have hnext := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmupper (sq_nonneg (Real.exp (center - u)))) hE
  exact hc.trans ((hstep.trans hnext).trans_eq (by ring))

end Ostmann

end OAI

end
