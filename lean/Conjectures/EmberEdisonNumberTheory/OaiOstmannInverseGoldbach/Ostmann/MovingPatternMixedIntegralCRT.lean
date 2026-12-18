import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogPrimeBulk
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternPrimeNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPrimePointwiseNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RegularMultiplierNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkMajorant
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternGiantSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPairSquareLoss
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternMixedPrimeSelectedNormRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkMean
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTemplate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedAverages
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPolynomialRelabel

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternLogPrimeNorm.lean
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
  {tlog : ℕ} (logSlots : Fin tlog → List (Fin (N + 1))) (cb : ℝ)

include hB htier hV hBφ hDφ hφ hlip hφout j₀ in

theorem movingPatternLogPrimeBulkHaar_norm
    (hy : 0 ≤ y) (Kspec : I → ℝ) (hKspec : ∀ i, 0 ≤ Kspec i)
    (hgnorm : ∀ i z, ‖g i z‖ ≤ Kspec i)
    (x : (TreeLeafIndex n × Fin m) → primes) :
    let data := movingPatternFinBulkData e n m t small slot perm pattern
    let amp := 2 * (‖movingDataWeight (F false) (E false) (data false)‖ *
      ‖movingDataWeight (F true) (E true) (data true)‖)
    let W := (movingFourierVariationBudget ψ V lo hi n *
      (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
    ‖movingPatternLogPrimeBulkHaar e t small slot perm pattern base primes hprimes hbase
      childBound pivotBound hfreq F E outside R r p g twist P Q y ψ X lo hi hlo hhi φ G L U logSlots cb x‖ ≤
        (amp * ∏ i, Kspec i ^ (2 ^ (n + 1))) * W := by
  intro data amp W
  let value := primeBulkValues base (movingPatternBulkEmbedding e slot) x
  have hn : 0 ≤ ∏ j, bulkLogCutoffWeight (fun i => (value i : ℝ)) cb (logSlots j) :=
    Finset.prod_nonneg (fun j _ => (bulkLogCutoffWeight_bounds _ _ _).1)
  have hle : (∏ j, bulkLogCutoffWeight (fun i => (value i : ℝ)) cb (logSlots j)) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => (bulkLogCutoffWeight_bounds _ _ _).1)
      (fun j _ => (bulkLogCutoffWeight_bounds _ _ _).2)
  change ‖((_ : ℝ) : ℂ) * movingPatternPrimeBulkHaar e t small slot perm pattern base
    primes hprimes hbase childBound pivotBound hfreq F E outside R r p g twist P Q y
    ψ X lo hi hlo hhi φ G L U x‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hn]
  apply (mul_le_of_le_one_left (norm_nonneg _) hle).trans
  exact movingPatternPrimeBulkHaar_norm e tierB tierC t small slot perm pattern hB htier
    base primes hprimes hbase childBound pivotBound hfreq F E outside R r p g twist P Q y
    j₀ ψ X lo hi V hlo hhi hV φ G Bφ Dφ hBφ hDφ hφ hlip hφout L U hy Kspec hKspec hgnorm x

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternHalfLogWindowInitialRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.movingPattern_half_log_initial_prime_rate_window
    (P : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A H Bφ Dφ F Cmass gain : ℝ)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hF : 0 ≤ F) (hCmass : 1 ≤ Cmass)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
    (Dlog : ℝ) (hDlog : 0 ≤ Dlog)
    (hloglip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ Dlog * |x - y|)
    (tlog : ℕ) (htlog : tlog ≤ 4 * 2 ^ (n + 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ cutoff : ℕ, 3 ≤ cutoff ∧
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi), hi - lo ≤ Real.exp (H * m) →
      ∀ (Bidx Cidx Cell : Type) [Fintype Cell] (N : ℕ)
        (e : Fin (N + 1) ≃ Bidx ⊕ Cidx) (tierB : Bidx → ℕ) (tierC : Cidx → ℕ)
        (t : Bool → FrequencyTree ℤ (n + 2))
        (small : Bool → TreeLeafTuple (List Bidx) (n + 2))
        (slot : (TreeLeafIndex (n + 2) × Fin m) ↪ Bidx)
        (perm : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m))
        (pattern : Bool × MovingSampleIndex (n + 2) → Cidx)
        (base : Fin (N + 1) → ℕ) (primes : Finset ℕ)
        (hprimes : ∀ p ∈ primes, p.Prime)
        (hbase : ∀ i ∉ Set.range (movingPatternBulkEmbedding e slot), (base i).Prime)
        (childBound pivotBound : ℕ → ℕ)
        (hfreq : ∀ b, ∀ s ∈ allFrequencyList (n + 2) (t b), s ≠ 0)
        (Fw : Bool → {d : ℕ} → MovingSlotData (Fin (N + 1)) d → ℤ → ℂ)
        (Ew : Bool → {d : ℕ} → MovingSlotData (Fin (N + 1)) d → ℤ → ℤ → ℤ → ℝ)
        (outside : List ℕ) (R : ℤ) (r : ℕ) [NeZero r]
        (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
        (_hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
        [NeZero (∏ i, bulkResidueModuli r p i)]
        (twist : ∀ i, Bool → (ZMod (p i))ˣ) (sets : ∀ i, Finset (ZMod (p i)))
        (β : Fin m → ℝ) (Qfreq : ℕ) (y X : ℝ) (_j₀ : TreeLeafIndex (n + 2) × Fin m)
        (φ : ℝ → ℝ) (G : ℕ → ℝ) (XL U : ℝ)
        (u v : (TreeLeafIndex (n + 2) × Fin m) → Cell → ℝ)
        (deleted : (TreeLeafIndex (n + 2) × Fin m) → Finset ℕ)
        (logSlots : Fin tlog → List (Fin (N + 1))) (cb : ℝ),
      let data := movingPatternFinBulkData e (n + 2) m t small slot perm pattern
      let M := ∏ i, bulkResidueModuli r p i
      let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
        (fun c => u j c.1) (fun c => v j c.1)
      let amp := 2 * (‖movingDataWeight (Fw false) (Ew false) (data false)‖ *
        ‖movingDataWeight (Fw true) (Ew true) (data true)‖)
      (∀ j, (logSlots j).length ≤ 2 ^ (n + 2) * (r₀ + m + 4 * (n + 2))) →
      1 ≤ m →
      (∀ b, ∀ i ∈ flattenMovingSlots (n + 2) (small b), i ∉ Set.range slot) →
      (∀ i, n + 2 ≤ tierB i) → (∀ i, tierC (pattern i) = movingSampleTier i.2) →
      (∀ b, MovingLeafLengthLE (n + 2) (small b) r₀) →
      (∀ b, (data b).frequencyProduct ∣ R) → R ^ (n + 2 + 1) ∣ (r : ℤ) →
      (∀ b, ∀ s ∈ allFrequencyList (n + 2) (t b), |(s : ℝ)| ≤ Real.exp (A * m)) →
      (∀ i, cutoff ≤ p i) →
      (∀ i b, ∀ s ∈ allFrequencyList (n + 2) (t b), s.natAbs < p i) →
      (∀ i b, ∀ j ∈ flattenMovingSlots (n + 2) (small b),
        (base (e.symm (.inl j)) : ZMod (p i)) ≠ 0) →
      (∀ i c, (base (e.symm (.inr c)) : ZMod (p i)) ≠ 0) →
      4 * Fintype.card (arrangementGraph m perm).ConnectedComponent ≤
        3 * Fintype.card (TreeLeafIndex (n + 2)) →
      (∀ i, (1 / 3 : ℝ) ≤ residueDensity (sets i)) →
      (∀ i, residueDensity (sets i) ≤ 2 / 3) →
      (∀ i, (sets i).Nonempty) → (∀ i, (sets i).card < p i) →
      (∀ i, 2 * β i ≤ ε) →
      (∀ i (χ : MulChar (ZMod (p i)) ℂ), χ ≠ 1 → ∀ a : ZMod (p i),
        ‖((sets i).card : ℂ)⁻¹ * ∑ x ∈ sets i, χ⁻¹ (-a - x)‖ ≤ β i) →
      amp ≤ Real.exp (F * m) → 0 ≤ y →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      M ≤ bulkProgressionCutoff L →
      pageAtModulus M (selectedPageZero P (bulkProgressionCutoff L)) =
        pageAtModulus r (selectedPageZero P (bulkProgressionCutoff L)) →
      (∀ x, |φ x| ≤ Bφ) → (∀ x y, |φ x - φ y| ≤ Dφ * |x - y|) →
      (∀ x, 1 ≤ |x| → φ x = 0) →
      (Fintype.card Cell : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) →
      (∀ j c, 1 ≤ u j c) → (∀ j c, Real.exp ((39 / 10000 : ℝ) * L) ≤ u j c) →
      (∀ j c, u j c ≤ v j c) → (∀ j c, v j c ≤ u j c + 1) →
      (∀ j c d, c ≠ d → v j c ≤ u j d ∨ v j d ≤ u j c) →
      (∀ j c, (M : ℝ) ≤ Real.exp (u j c)) →
      (∀ j, S j ⊆ primes) →
      (∀ j, ((deleted j).card : ℝ) ≤ Real.exp (Cmass * L)) →
      (∀ j, Real.exp (-Cmass * L) ≤ ∑ q ∈ S j, (q : ℝ)⁻¹) →
      (∀ j i, i ∉ Set.range (movingPatternBulkEmbedding e slot) → base i ∈ deleted j) →
      (∀ q ∈ outside, q.Prime) → (∀ j q, q ∈ outside → q ∈ deleted j) →
      ∀ _c₀ : Cell × (ZMod M)ˣ,
      ∀ initial : (TreeLeafIndex (n + 2) × Fin m) → Finset ℕ,
      (∀ j, initial j ⊆ S j) → (∀ j, S j \ deleted j ⊆ initial j) →
      ‖∑ x : (TreeLeafIndex (n + 2) × Fin m) → primes,
        ((∏ j, primeSubsetPrior primes (initial j) (x j) : ℝ) : ℂ) *
          movingPatternLogPrimeBulkHaar e t small slot perm pattern base primes hprimes hbase
            childBound pivotBound hfreq Fw Ew outside R r p
            (fun i => normalizedResidueTransform (sets i)) twist P Qfreq
            y ψ X lo hi hlo hhi φ G XL U logSlots cb x‖ ≤
        Real.exp (-gain * m) + Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
          2 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)) := by
  obtain ⟨ε, hε, hε1, cutoff, hcutoff, hconditional⟩ :=
    P.movingPattern_half_log_original_prime_rate_window ψ n r₀ k A H Bφ Dφ F Cmass gain
      hA hH hF hCmass hBφ hDφ Dlog hDlog hloglip tlog htlog
  refine ⟨ε, hε, hε1, cutoff, hcutoff, ?_⟩
  filter_upwards [hconditional, movingPattern_bad_event_rate_window ψ (n + 2) r₀ k
    A H Bφ Dφ F (Cmass + 1) hA hH hF,
    P.original_harmonic_box_rate Cmass hCmass, eventually_ge_atTop (2000 : ℝ)]
    with L hconditional hbad hnormal hL
  dsimp only
  intro lo hi hlo hhi hwidth Bidx Cidx Cell _ N e tierB tierC t small slot perm pattern base primes hprimes hbase
    childBound pivotBound hfreq Fw Ew outside R r _ p _ hc _ twist sets β Qfreq y X j₀ φ G XL U u v deleted logSlots cb
    hslots hm hsmall hB htier hsmallLen hR hr hV hp hfreqp hsmallp hsamplesp hgood
    hdlo hdhi hsets hsetsp hβ hbias hamp hy hpupper hMQ hpage hφ hlip hφout
    hcard hu hulow huv hshort hsep hMcell hS hdel hmass hdelbase hout hdelout c₀ initial hsub hretain
  let m := spectatorBulkCount k L
  let data := movingPatternFinBulkData e (n + 2) m t small slot perm pattern
  let M := ∏ i, bulkResidueModuli r p i
  let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
    (fun c => u j c.1) (fun c => v j c.1)
  let amp := 2 * (‖movingDataWeight (Fw false) (Ew false) (data false)‖ *
    ‖movingDataWeight (Fw true) (Ew true) (data true)‖)
  let Z := fun j => (∑ q ∈ S j \ deleted j, (q : ℝ)⁻¹)⁻¹
  let W := (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi (n + 2) *
    (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ (n + 2) - 1)) ^ 2
  have hQ := bulkProgressionCutoff_bounds L hL
  have hnorm (j) : 0 < (∑ q ∈ S j \ deleted j, (q : ℝ)⁻¹) ∧
      Z j ≤ Real.exp ((Cmass + 1) * L) ∧
      Z j * (∑ c, ∫ x in Set.Ioc (u j c) (v j c), (x : ℝ)⁻¹) ≤ 2 := by
    have heq := unitPrimeCellSupport_eq M (u j) (v j) (hMcell j)
    have hh := hnormal Cell (bulkProgressionCutoff L) hQ.1 hQ.2 hcard
      (u j) (v j) (deleted j) (hu j) (hulow j) (huv j) (hshort j) (hsep j) (hdel j)
    simpa only [← heq, S, Z] using hh (by simpa only [← heq, S] using hmass j)
  have hlow (j) (q : ℕ) (hq : q ∈ S j) :
      Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (q : ℝ) := by
    obtain ⟨c, _, hqc⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, _, hql, _⟩ := mem_primeLogCellSet_iff.mp hqc
    exact (Real.le_log_iff_exp_le (by exact_mod_cast hqp.pos)).mp ((hulow j c.1).trans hql.le)
  have hZ0 (j) : 0 ≤ Z j := inv_nonneg.mpr (hnorm j).1.le
  have hamp0 : 0 ≤ amp := by dsimp only [amp]; positivity
  have hbd := hbad lo hi hhi hwidth p S deleted Z amp ((Cmass + 1) * L)
    (Real.exp ((39 / 10000 : ℝ) * L)) hpupper hZ0 (fun j => (hnorm j).2.1)
    (fun j => (hdel j).trans (Real.exp_le_exp.mpr (by nlinarith))) le_rfl hamp0 hamp le_rfl hlow
  have hdeletedBound := hconditional lo hi hlo hhi hwidth Bidx Cidx Cell N e tierB tierC t small slot perm pattern
    base primes hprimes hbase childBound pivotBound hfreq Fw Ew outside R r p hc twist sets β Qfreq y X
    j₀ φ G XL U u v deleted logSlots cb hslots hm hsmall hB htier hsmallLen hR hr hV hp hfreqp hsmallp hsamplesp
    hgood hdlo hdhi hsets hsetsp hβ hbias hamp hy hpupper hMQ hpage hφ hlip hφout
    hcard hu hulow huv hshort hsep hMcell hS hdel hmass hdelbase hout hdelout c₀
  let cost := (amp * ∏ i, (p i : ℝ) ^ (2 ^ (n + 2 + 1))) * W
  have hpoint (x : (TreeLeafIndex (n + 2) × Fin m) → primes) :
      ‖movingPatternLogPrimeBulkHaar e t small slot perm pattern base primes hprimes hbase
        childBound pivotBound hfreq Fw Ew outside R r p
        (fun i => normalizedResidueTransform (sets i)) twist P Qfreq
        y ψ X lo hi hlo hhi φ G XL U logSlots cb x‖ ≤ cost :=
    movingPatternLogPrimeBulkHaar_norm e tierB tierC t small slot perm pattern hB htier
      base primes hprimes hbase childBound pivotBound hfreq Fw Ew outside R r p
      (fun i => normalizedResidueTransform (sets i)) twist P Qfreq y
      j₀ ψ X lo hi (Real.exp (A * m)) hlo hhi hV φ G Bφ Dφ hBφ hDφ hφ hlip hφout XL U logSlots cb
      hy (fun i => (p i : ℝ)) (fun i => Nat.cast_nonneg _)
      (fun i z => normalizedResidueTransform_norm_le_prime (sets i) (hsets i) (hsetsp i) z) x
  have hcollision : 0 ≤ cost * (Fintype.card (TreeLeafIndex (n + 2) × Fin m) : ℝ) ^ 2 *
      Real.exp ((Cmass + 1) * L - Real.exp ((39 / 10000 : ℝ) * L)) := by
    dsimp only [cost, W, amp]
    positivity
  have hreturnCost := (le_add_of_nonneg_left hcollision).trans hbd
  have hcost0 : 0 ≤ cost := by dsimp only [cost, W, amp]; positivity
  have hfinal := @nested_prime_prior_three_errors (TreeLeafIndex (n + 2) × Fin m)
    inferInstance primes S initial deleted hS hsub hretain (fun j => (hnorm j).1)
    (fun x => movingPatternLogPrimeBulkHaar e t small slot perm pattern base primes hprimes hbase
      childBound pivotBound hfreq Fw Ew outside R r p
      (fun i => normalizedResidueTransform (sets i)) twist P Qfreq
      y ψ X lo hi hlo hhi φ G XL U logSlots cb x)
    cost (Real.exp (-gain * m)) (Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)))
    (Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))) hcost0 hpoint
    (by simpa only [finite_univ_canonical, m, S, M] using hdeletedBound)
    (by simpa only [finite_univ_canonical, cost, W, m, Z] using hreturnCost)
  simpa only [finite_univ_canonical, m, S, M] using hfinal

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternSupportedMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingPattern_signed_bulk_mean_on_support {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ) (prime : A → ℕ)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) (E : ℝ) (hE : 0 ≤ E)
    (hprime : ∀ a, (prime a).Prime) (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hmass : ∀ j, ∑ a, μ j a = 1) (hnmass : ∀ j, ∑ a, ν j a = 1)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (G : (Fin (N + 1) → A) → ℂ) (D : ℝ)
    (hG : ∀ x, productPrior
      (fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x ≠ 0 →
      ‖movingPatternBulkMean e ν slot G x‖ ≤ D)
    (seed : TreeLeafIndex n × Fin m → A) :
    ‖∑ x, movingOriginalPatternWeight e μ ν prime n pattern G x *
      movingPatternFlagProduct e prime n t small (movingPatternBulkLeaves n m slot perm) pattern rep x‖ ≤
      ((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)) * D := by
  let law := fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)
  let minor := fun x => if productPrior law x = 0 then ‖movingPatternBulkMean e ν slot G x‖ else D
  have hminor (x) : ‖movingPatternBulkMean e ν slot G x‖ ≤ minor x := by
    dsimp only [minor]
    split_ifs with h
    · exact le_rfl
    · exact hG x h
  have hlaw (i) : ∑ a, law i a = 1 := by
    dsimp only [law]
    cases e i with
    | inl b => exact hnmass b
    | inr c => exact hmass _
  have hmean : (∑ x, productPrior law x * minor x) = D := by
    calc
      _ = ∑ x, productPrior law x * D := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp only [minor]
        split_ifs with h
        · simp only [h, zero_mul]
        · rfl
      _ = D := by rw [← Finset.sum_mul, productPrior_mass law hlaw, one_mul]
  have hh := movingPattern_signed_bulk_majorant e μ ν prime t small slot perm pattern rep E hE
    hprime hμ hν hnmass hbound G minor hminor seed
  dsimp only at hh
  dsimp only [law] at hmean
  rw [hmean] at hh
  exact hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternSupportedArithmetic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingPattern_signed_arithmetic_on_support {A B C : Type*}
    [Fintype A] [Nonempty A] [Fintype B] [Fintype C] {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ)
    (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (tierB : B → ℕ) (tierC : C → ℕ) (t : Bool → FrequencyTree ℤ n)
    (small bulk : Bool → TreeLeafTuple (List B) n) (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (hsmall : ∀ b, ∀ i ∈ flattenMovingSlots n (small b), n ≤ tierB i)
    (hbulk : ∀ b, ∀ i ∈ flattenMovingSlots n (bulk b), n ≤ tierB i)
    (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (d : ℕ) (F U : ℝ) (hF : 1 ≤ F) (hU : 1 ≤ U)
    (hsize : ∀ b, (movingPatternFinData e n t small bulk pattern b).SizeLE d)
    (hfreq : ∀ b, (movingPatternFinData e n t small bulk pattern b).Frequencies (fun s => |(s : ℝ)| ≤ F))
    (hvalues : ∀ a, |((prime a : ℤ) : ℝ)| ≤ U)
    (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hmass : ∀ j, ∑ a, μ j a = 1) (hnmass : ∀ j, ∑ a, ν j a = 1)
    (E α β V : ℝ) (hE : 0 ≤ E) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hV : 0 < V)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (hmax : ∀ j a, μ j a ≤ α) (hnmax : ∀ j a, ν j a ≤ α)
    (hpmax : ∀ c a, μ (movingSampleTier (rep c).val.2) a ≤ β)
    (hprimeSize : ∀ c a, μ (movingSampleTier (rep c).val.2) a ≠ 0 →
      Real.exp V ≤ prime a)
    (G : (Fin (N + 1) → A) → ℂ) (D : ℝ) (hD : 0 ≤ D) (hG : ∀ x, ‖G x‖ ≤ D)
    (hdisjoint : ∀ x, productPrior
      (fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x ≠ 0 →
      G x ≠ 0 → ∀ i j,
      (Sum.elim tierB tierC) (e i) ≠ (Sum.elim tierB tierC) (e j) → prime (x i) ≠ prime (x j))
    (hcross : ∀ x, productPrior
      (fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x ≠ 0 →
      G x ≠ 0 → ∀ b c,
      prime (x (e.symm (.inl b))) ≠ prime (x (e.symm (.inr c))))
    (hfmod : ∀ x, productPrior
      (fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x ≠ 0 →
      G x ≠ 0 → ∀ c b,
      (movingPatternFinData e n t small bulk pattern b).Frequencies
        (fun s => (s : ZMod (prime (x (e.symm (.inr c))))) ≠ 0))
    (m : ℕ) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (hbulkEq : bulk = movingPatternBulkLeaves n m slot perm)
    (Dminor : ℝ)
    (hminor : ∀ x, productPrior
      (fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x ≠ 0 →
      ‖movingPatternBulkMean e ν slot G x‖ ≤ Dminor)
    (seed : TreeLeafIndex n × Fin m → A) :
    let κ := (2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)
    ‖∑ x, movingOriginalPatternWeight e μ ν prime n pattern G x *
      movingPatternHaarProduct e prime hprime n t small bulk pattern x‖ ≤
      κ * (D * (((2 * (2 ^ n - 1 : ℕ)) * Fintype.card C * Real.exp (-V)) +
        2 * ((Fintype.card C * (2 + 2 * (2 ^ n - 1)) : ℕ) : ℝ) *
          ((2 * ((n + 1) * d) : ℕ) * α +
            (Real.log (2 * ((2 * (F * U ^ d)) ^ (n + 1)) ^ 2) / V) * β)) + Dminor) := by
  have ha := movingPattern_arithmetic_comparison_on_support e prime hpInj hprime tierB tierC t small bulk pattern rep
    hsmall hbulk htier d F U hF hU hsize hfreq hvalues μ ν hμ hν hmass hnmass
    E α β V hE hα hβ hV hbound hmax hnmax hpmax hprimeSize G D hD hG hdisjoint hcross hfmod
  have hb : ‖∑ x, movingOriginalPatternWeight e μ ν prime n pattern G x *
      movingPatternFlagProduct e prime n t small bulk pattern rep x‖ ≤
      Dminor * ((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)) := by
    rw [hbulkEq]
    simpa only [mul_comm] using
      movingPattern_signed_bulk_mean_on_support e μ ν prime t small slot perm pattern rep E hE
        hprime hμ hν hmass hnmass hbound G Dminor hminor seed
  dsimp only at ha ⊢
  let X := ∑ x, movingOriginalPatternWeight e μ ν prime n pattern G x *
    movingPatternHaarProduct e prime hprime n t small bulk pattern x
  let Y := ∑ x, movingOriginalPatternWeight e μ ν prime n pattern G x *
    movingPatternFlagProduct e prime n t small bulk pattern rep x
  have heq : X - Y = ∑ x, movingOriginalPatternWeight e μ ν prime n pattern G x *
      (movingPatternHaarProduct e prime hprime n t small bulk pattern x -
        movingPatternFlagProduct e prime n t small bulk pattern rep x) := by
    dsimp only [X, Y]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have htriangle : ‖X‖ ≤ ‖X - Y‖ + ‖Y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (X - Y) Y
  rw [heq] at htriangle
  exact htriangle.trans ((add_le_add ha hb).trans_eq (by ring))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeIndexedProbability.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingInternalPrimeProbability_representative {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (rep : σ)
    [Fact (value rep).Prime] (hunique : ∀ i, value i = value rep → i = rep) :
    internalLineProbability false
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingPrimeOccurrenceLine value T (value rep) j).a)
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingPrimeOccurrenceLine value T (value rep) j).b) =
    internalLineProbability false
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingRepresentativeLine T rep j).a)
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingRepresentativeLine T rep j).b) := by
  unfold internalLineProbability
  simp only [Bool.false_eq_true, ite_false, ← Nat.card_eq_fintype_card]
  apply congrArg (fun k : ℕ => (k : ℝ) / Nat.card ((ZMod (value rep))ˣ × (ZMod (value rep))ˣ))
  exact Nat.card_congr (Equiv.subtypeEquivRight
    (fun z : (ZMod (value rep))ˣ × (ZMod (value rep))ˣ =>
      movingPrimeLineSystem_representative_iff value T rep hunique z.1 z.2))

theorem movingInternalPrimeProbability_indexed {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (rep : σ)
    [Fact (value rep).Prime] (hunique : ∀ i, value i = value rep → i = rep)
    (base : MovingPairRepresentativeOccurrences T rep) :
    internalLineProbability false
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingPrimeOccurrenceLine value T (value rep) j).a)
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingPrimeOccurrenceLine value T (value rep) j).b) =
    internalLineProbability false
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingIndexedLine T rep base j).a)
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingIndexedLine T rep base j).b) := by
  rw [movingInternalPrimeProbability_representative value T rep hunique]
  have he (x y : ZMod (value rep)) :
      (∀ j : MovingPairRepresentativeOccurrences T rep,
        let φ := MovingSlotReversal.naturalReduction (value rep) value
        let L := movingRepresentativeLine T rep j
        φ L.a * x + φ L.b * y = 0) ↔
      (∀ o : MovingPairOccurrenceIndex T,
        let φ := MovingSlotReversal.naturalReduction (value rep) value
        let L := movingIndexedLine T rep base o
        φ L.a * x + φ L.b * y = 0) :=
    (movingRepresentativeIndex_surjective T rep base).forall
  unfold internalLineProbability
  simp only [Bool.false_eq_true, ite_false, ← Nat.card_eq_fintype_card]
  apply congrArg (fun k : ℕ => (k : ℝ) / Nat.card ((ZMod (value rep))ˣ × (ZMod (value rep))ˣ))
  exact Nat.card_congr (Equiv.subtypeEquivRight
    (fun z : (ZMod (value rep))ˣ × (ZMod (value rep))ˣ => he z.1 z.2))

theorem unitLineProbability_normalized {σ J : Type*} {p : ℕ} [Fact p.Prime]
    (L : J → PolynomialGiantLine σ) (φ : MvPolynomial σ ℤ →+* ZMod p)
    (hd : ∀ j, φ (L j).denominator ≠ 0) :
    internalLineProbability false (fun j => φ (L j).a) (fun j => φ (L j).b) =
      internalLineProbability false (fun j => ((L j).normalized φ).1)
        (fun j => ((L j).normalized φ).2) := by
  have he (x y : ZMod p) : (∀ j, φ (L j).a * x + φ (L j).b * y = 0) ↔
      (∀ j, ((L j).normalized φ).1 * x + ((L j).normalized φ).2 * y = 0) := by
    apply forall_congr'
    intro j
    simp only [PolynomialGiantLine.normalized]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff, or_iff_left (hd j)]
  unfold internalLineProbability
  simp only [Bool.false_eq_true, ite_false, ← Nat.card_eq_fintype_card]
  apply congrArg (fun k : ℕ => (k : ℝ) / Nat.card ((ZMod p)ˣ × (ZMod p)ˣ))
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun z : (ZMod p)ˣ × (ZMod p)ˣ => he z.1 z.2))

theorem movingInternalPrimeProbability_indexed_normalized {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (hlevels : ∀ side, (T side).Levels tier)
    (rep : σ) [Fact (value rep).Prime] (base : MovingPairRepresentativeOccurrences T rep)
    (hunique : ∀ i, value i = value rep → i = rep)
    (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod (value rep)) ≠ 0)) :
    internalLineProbability false
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingPrimeOccurrenceLine value T (value rep) j).a)
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingPrimeOccurrenceLine value T (value rep) j).b) =
      internalLineProbability false
        (fun j => ((movingIndexedLine T rep base j).normalized
          (MovingSlotReversal.naturalReduction (value rep) value)).1)
        (fun j => ((movingIndexedLine T rep base j).normalized
          (MovingSlotReversal.naturalReduction (value rep) value)).2) := by
  rw [movingInternalPrimeProbability_indexed value T rep hunique base]
  exact unitLineProbability_normalized (movingIndexedLine T rep base)
    (MovingSlotReversal.naturalReduction (value rep) value)
    (movingIndexedLine_denominator_ne_zero T tier value hprime hdisjoint hlevels rep base hf)

noncomputable def movingSampledInternalPrimeProbability {A : Type*} {N n : ℕ}
    (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (T : Bool → MovingSlotData (Fin N) n) (x : Fin N → A) (rep : Fin N) : ℝ :=
  letI : Fact (prime (x rep)).Prime := ⟨hprime (x rep)⟩
  internalLineProbability false
    (fun j => MovingSlotReversal.naturalReduction (prime (x rep)) (fun i => prime (x i))
      (movingPrimeOccurrenceLine (fun i => prime (x i)) T (prime (x rep)) j).a)
    (fun j => MovingSlotReversal.naturalReduction (prime (x rep)) (fun i => prime (x i))
      (movingPrimeOccurrenceLine (fun i => prime (x i)) T (prime (x rep)) j).b)

theorem movingSampledIndexedPrimeProbability {A : Type*} {N n : ℕ}
    (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime) (x : Fin N → A)
    (T : Bool → MovingSlotData (Fin N) n) (tier : Fin N → ℕ)
    (hdisjoint : ∀ i j, tier i ≠ tier j → prime (x i) ≠ prime (x j))
    (hlevels : ∀ side, (T side).Levels tier)
    (rep : Fin N) (base : MovingPairRepresentativeOccurrences T rep)
    (hunique : ∀ i, prime (x i) = prime (x rep) → i = rep)
    (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod (prime (x rep))) ≠ 0)) :
    letI : Fact (prime (x rep)).Prime := ⟨hprime (x rep)⟩
    internalLineProbability false
      (fun j => MovingSlotReversal.naturalReduction (prime (x rep)) (fun i => prime (x i))
        (movingPrimeOccurrenceLine (fun i => prime (x i)) T (prime (x rep)) j).a)
      (fun j => MovingSlotReversal.naturalReduction (prime (x rep)) (fun i => prime (x i))
        (movingPrimeOccurrenceLine (fun i => prime (x i)) T (prime (x rep)) j).b) =
      movingSlotLineProbability (fun a => (prime a : ℤ)) prime hprime
        (fun o => (movingIndexedOccurrence T rep base o).path)
        (fun o => (movingIndexedOccurrence T rep base o).current) false x (x rep) := by
  let : Fact (prime (x rep)).Prime := ⟨hprime (x rep)⟩
  have h := movingInternalPrimeProbability_indexed_normalized T tier (fun i => prime (x i))
    (fun i => hprime (x i)) hdisjoint hlevels rep base hunique hf
  simpa only [movingSlotLineProbability, integerLineReduction,
    MovingSlotReversal.naturalReduction, Int.cast_natCast, movingIndexedLine] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeInternalProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingInternalPrimeLineProbability {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) [Fact p.Prime] : ℝ :=
  internalLineProbability false
    (fun j => MovingSlotReversal.naturalReduction p value
      (movingPrimeOccurrenceLine value T p j).a)
    (fun j => MovingSlotReversal.naturalReduction p value
      (movingPrimeOccurrenceLine value T p j).b)

theorem movingInternalPrimeLineProbability_nonneg {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) [Fact p.Prime] :
    0 ≤ movingInternalPrimeLineProbability value T p := internalLineProbability_nonneg _ _ _

theorem movingInternalPrimeLineProbability_le_scalar {σ : Type*} {n : ℕ}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (T : Bool → MovingSlotData σ n) (hlevels : ∀ side, (T side).Levels tier)
    (p : ℕ) [Fact p.Prime]
    (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod p) ≠ 0))
    (base : MovingPrimeOccurrences value T p) :
    movingInternalPrimeLineProbability value T p ≤ internalLineScalar false p := by
  unfold movingInternalPrimeLineProbability
  rw [movingInternalPrimeProbability_eq_flags tier value hprime hdisjoint T hlevels p hf base]
  exact internalLineFlagWeight_le_scalar _ _ _

theorem movingPrimeRepresentativeProduct_error {σ C : Type*} [Fintype C]
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hlevels : ∀ b, (T b).Levels tier)
    (rep : C → σ) (base : ∀ c, MovingPairRepresentativeOccurrences T (rep c))
    (hf : ∀ c b, (T b).Frequencies (fun s => (s : ZMod (value (rep c))) ≠ 0))
    (V : ℝ) (hsize : ∀ c, Real.exp V ≤ value (rep c)) :
    letI : ∀ c, Fact (value (rep c)).Prime := fun _ => ⟨hprime _⟩
    ‖(∏ c, movingInternalPrimeAverage value T (value (rep c))) -
      ∏ c, (movingInternalPrimeLineProbability value T (value (rep c)) : ℂ)‖ ≤
        ((2 * (2 ^ n - 1 : ℕ)) * Fintype.card C * Real.exp (-V)) *
          ∏ c, internalLineScalar false (value (rep c)) := by
  let _ : ∀ c, Fact (value (rep c)).Prime := fun _ => ⟨hprime _⟩
  have hprob (c) : 0 ≤ movingInternalPrimeLineProbability value T (value (rep c)) :=
    movingInternalPrimeLineProbability_nonneg value T _
  have hline (c) : movingInternalPrimeLineProbability value T (value (rep c)) ≤
      internalLineScalar false (value (rep c)) := by
    let j : MovingPrimeOccurrences value T (value (rep c)) :=
      ⟨(base c).1, ⟨(base c).2.val, ⟨rep c, (base c).2.property, rfl⟩⟩⟩
    exact movingInternalPrimeLineProbability_le_scalar tier value hprime hdisjoint T hlevels _ (hf c) j
  have hs : (∑ c, (value (rep c) : ℝ)⁻¹) ≤ (Fintype.card C : ℝ) * Real.exp (-V) := by
    calc
      _ ≤ ∑ _c : C, Real.exp (-V) := by
        apply Finset.sum_le_sum
        intro c _
        simpa only [Real.exp_neg] using inv_anti₀ (Real.exp_pos V) (hsize c)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := finite_relative_product_error (Finset.univ : Finset C)
    (fun c => movingInternalPrimeAverage value T (value (rep c)))
    (fun c => (movingInternalPrimeLineProbability value T (value (rep c)) : ℂ))
    (fun c => movingInternalPrimeLineProbability value T (value (rep c)))
    (fun c => 2 * (2 ^ n - 1 : ℕ) / (value (rep c) : ℝ))
    (fun c _ => hprob c) (fun c _ => by positivity)
    (fun c _ => movingInternalPrimeAverage_probability_norm_le value T _)
    (fun c _ => by rw [Complex.norm_real, Real.norm_of_nonneg (hprob c)])
    (fun c _ => movingInternalPrimeAverage_probability_error tier value hprime hdisjoint T hlevels _ (hf c))
  have hp : (∏ c, movingInternalPrimeLineProbability value T (value (rep c))) ≤
      ∏ c, internalLineScalar false (value (rep c)) :=
    Finset.prod_le_prod₀ (fun c _ => hprob c) (fun c _ => hline c)
  have hk : (∑ c, 2 * (2 ^ n - 1 : ℕ) / (value (rep c) : ℝ)) ≤
      (2 * (2 ^ n - 1 : ℕ)) * Fintype.card C * Real.exp (-V) := by
    simp only [div_eq_mul_inv, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
  exact h.trans (mul_le_mul hk hp (Finset.prod_nonneg (fun c _ => hprob c)) (by positivity))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimePatternProducts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingPatternPrimeLineProduct {A B C : Type*} [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C) (x : Fin (N + 1) → A) : ℂ :=
  ∏ c, (movingSampledInternalPrimeProbability prime hprime
    (movingPatternFinData e n t small bulk pattern) x (e.symm (.inr c)) : ℂ)

noncomputable def movingPatternPrimeHaarProduct {A B C : Type*} [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C) (x : Fin (N + 1) → A) : ℂ :=
  let T := movingPatternFinData e n t small bulk pattern
  letI : ∀ c : C, Fact (prime (x (e.symm (.inr c)))).Prime := fun _ => ⟨hprime _⟩
  ∏ c, movingInternalPrimeAverage (fun i => prime (x i)) T (prime (x (e.symm (.inr c))))

noncomputable def movingPatternPrimeFlagProduct {A B C : Type*} [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (x : Fin (N + 1) → A) : ℂ :=
  let T := movingPatternFinData e n t small bulk pattern
  let base := movingPatternFinRepresentative e n t small bulk pattern rep
  ∏ c, (internalLineFlagWeight false (prime (x (e.symm (.inr c))))
    (fun s => arithmeticTestFlag (lineTestPolynomials
      (movingIndexedLine T (e.symm (.inr c)) (base c))
      ⟨(base c).1, (base c).2.val⟩ s = 0)) : ℂ)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternBulkMultiplier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingPatternBulkMean_weight {A B C : Type*} [Fintype A] {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (ν : B → A → ℝ)
    (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (W G : (Fin (N + 1) → A) → ℂ)
    (hW : ∀ x z, W (joinBulkNonbulk (movingPatternBulkEmbedding e slot) z (fun i => x i)) = W x)
    (x : Fin (N + 1) → A) :
    movingPatternBulkMean e ν slot (fun x => W x * G x) x =
      W x * movingPatternBulkMean e ν slot G x := by
  unfold movingPatternBulkMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only
  rw [hW x z]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternLogPrimeObservable.lean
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
  {tlog : ℕ} (logSlots : Fin tlog → List (Fin (N + 1))) (cb : ℝ)


noncomputable def movingPatternLogPrimeObservable (x : Fin (N + 1) → primes) : ℂ :=
  let value := fun i => (x i : ℕ)
  let data := movingPatternFinBulkData e n m t small slot perm pattern
  let nodes := fun b => (data b).formulaNodes value
    (fun i => (hprimes _ (x i).property).ne_zero) childBound pivotBound
    (movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hfreq b)
    (.prime false) (.prime true)
  ((∏ j, bulkLogCutoffWeight (fun i => (value i : ℝ)) cb (logSlots j) : ℝ) : ℂ) *
    (movingRealKernelPair value data nodes ψ X lo hi hlo hhi φ G L U *
    (movingFrequencyPageAverage value outside F E data nodes R r P Q y *
      ∏ i, movingSpectatorHaarAverage value (p i) (g i) (twist i) data))


theorem movingPatternLogPrimeObservable_eq (x : Fin (N + 1) → primes) :
    movingPatternLogPrimeObservable e t small slot perm pattern primes hprimes
      childBound pivotBound hfreq F E outside R r p g twist P Q y
      ψ X lo hi hlo hhi φ G L U logSlots cb x =
    ((∏ j, bulkLogCutoffWeight (fun i => ((x i : ℕ) : ℝ)) cb (logSlots j) : ℝ) : ℂ) *
      movingPatternPrimeObservable e t small slot perm pattern primes hprimes
        childBound pivotBound hfreq F E outside R r p g twist P Q y
        ψ X lo hi hlo hhi φ G L U x := rfl

theorem movingPatternLogPrimeObservable_join (base : Fin (N + 1) → primes)
    (z : TreeLeafIndex n × Fin m → primes) :
    movingPatternLogPrimeObservable e t small slot perm pattern primes hprimes
      childBound pivotBound hfreq F E outside R r p g twist P Q y ψ X lo hi hlo hhi φ G L U logSlots cb
      (joinBulkNonbulk (movingPatternBulkEmbedding e slot) z (fun i => base i)) =
    movingPatternLogPrimeBulkHaar e t small slot perm pattern (fun i => (base i : ℕ)) primes
      hprimes (fun i _ => hprimes _ (base i).property) childBound pivotBound hfreq F E outside
      R r p g twist P Q y ψ X lo hi hlo hhi φ G L U logSlots cb z := by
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
    ((∏ j, bulkLogCutoffWeight (fun i => (v.val i : ℝ)) cb (logSlots j) : ℝ) : ℂ) *
      (movingRealKernelPair v.val data nodes ψ X lo hi hlo hhi φ G L U *
      (movingFrequencyPageAverage v.val outside F E data nodes R r P Q y *
        ∏ i, movingSpectatorHaarAverage v.val (p i) (g i) (twist i) data))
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


theorem movingPatternBulkMean_logPrimeObservable (base : Fin (N + 1) → primes)
    (ν : B → primes → ℝ) (initial : (TreeLeafIndex n × Fin m) → Finset ℕ)
    (hν : ∀ j, ν (slot j) = primeSubsetPrior primes (initial j)) :
    movingPatternBulkMean e ν slot
      (movingPatternLogPrimeObservable e t small slot perm pattern primes hprimes
        childBound pivotBound hfreq F E outside R r p g twist P Q y ψ X lo hi hlo hhi φ G L U logSlots cb) base =
    ∑ z : TreeLeafIndex n × Fin m → primes,
      ((∏ j, primeSubsetPrior primes (initial j) (z j) : ℝ) : ℂ) *
        movingPatternLogPrimeBulkHaar e t small slot perm pattern (fun i => (base i : ℕ)) primes
          hprimes (fun i _ => hprimes _ (base i).property) childBound pivotBound hfreq F E outside
          R r p g twist P Q y ψ X lo hi hlo hhi φ G L U logSlots cb z := by
  unfold movingPatternBulkMean
  apply Finset.sum_congr rfl
  intro z _
  rw [movingPatternLogPrimeObservable_join]
  simp only [hν]

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternHalfLogWindowSelectedRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.movingPattern_half_log_selected_prime_rate_window
    (P : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A H Bφ Dφ F Cmass gain : ℝ)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hF : 0 ≤ F) (hCmass : 1 ≤ Cmass)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
    (Dlog : ℝ) (hDlog : 0 ≤ Dlog)
    (hloglip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ Dlog * |x - y|)
    (tlog : ℕ) (htlog : tlog ≤ 4 * 2 ^ (n + 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ cutoff : ℕ, 3 ≤ cutoff ∧
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi), hi - lo ≤ Real.exp (H * m) →
      ∀ (Bidx Cidx Cell : Type) [Fintype Cell] (N : ℕ)
        (e : Fin (N + 1) ≃ Bidx ⊕ Cidx) (tierB : Bidx → ℕ) (tierC : Cidx → ℕ)
        (t : Bool → FrequencyTree ℤ (n + 2))
        (small : Bool → TreeLeafTuple (List Bidx) (n + 2))
        (slot : (TreeLeafIndex (n + 2) × Fin m) ↪ Bidx)
        (perm : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m))
        (pattern : Bool × MovingSampleIndex (n + 2) → Cidx)
        (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
        (base : Fin (N + 1) → primes)
        (childBound pivotBound : ℕ → ℕ)
        (hfreq : ∀ b, ∀ s ∈ allFrequencyList (n + 2) (t b), s ≠ 0)
        (Fw : Bool → {d : ℕ} → MovingSlotData (Fin (N + 1)) d → ℤ → ℂ)
        (Ew : Bool → {d : ℕ} → MovingSlotData (Fin (N + 1)) d → ℤ → ℤ → ℤ → ℝ)
        (outside : List ℕ) (R : ℤ) (r : ℕ) [NeZero r]
        (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
        (_hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
        [NeZero (∏ i, bulkResidueModuli r p i)]
        (twist : ∀ i, Bool → (ZMod (p i))ˣ) (sets : ∀ i, Finset (ZMod (p i)))
        (β : Fin m → ℝ) (Qfreq : ℕ) (y X : ℝ) (_j₀ : TreeLeafIndex (n + 2) × Fin m)
        (φ : ℝ → ℝ) (G : ℕ → ℝ) (XL U : ℝ)
        (u v : (TreeLeafIndex (n + 2) × Fin m) → Cell → ℝ)
        (deleted : (TreeLeafIndex (n + 2) × Fin m) → Finset ℕ)
        (logSlots : Fin tlog → List (Fin (N + 1))) (cb : ℝ),
      let data := movingPatternFinBulkData e (n + 2) m t small slot perm pattern
      let M := ∏ i, bulkResidueModuli r p i
      let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
        (fun c => u j c.1) (fun c => v j c.1)
      let amp := 2 * (‖movingDataWeight (Fw false) (Ew false) (data false)‖ *
        ‖movingDataWeight (Fw true) (Ew true) (data true)‖)
      (∀ j, (logSlots j).length ≤ 2 ^ (n + 2) * (r₀ + m + 4 * (n + 2))) →
      1 ≤ m →
      (∀ b, ∀ i ∈ flattenMovingSlots (n + 2) (small b), i ∉ Set.range slot) →
      (∀ i, n + 2 ≤ tierB i) → (∀ i, tierC (pattern i) = movingSampleTier i.2) →
      (∀ b, MovingLeafLengthLE (n + 2) (small b) r₀) →
      (∀ b, (data b).frequencyProduct ∣ R) → R ^ (n + 2 + 1) ∣ (r : ℤ) →
      (∀ b, ∀ s ∈ allFrequencyList (n + 2) (t b), |(s : ℝ)| ≤ Real.exp (A * m)) →
      (∀ i, cutoff ≤ p i) →
      (∀ i b, ∀ s ∈ allFrequencyList (n + 2) (t b), s.natAbs < p i) →
      (∀ i b, ∀ j ∈ flattenMovingSlots (n + 2) (small b),
        ((base (e.symm (.inl j)) : ℕ) : ZMod (p i)) ≠ 0) →
      (∀ i c, ((base (e.symm (.inr c)) : ℕ) : ZMod (p i)) ≠ 0) →
      4 * Fintype.card (arrangementGraph m perm).ConnectedComponent ≤
        3 * Fintype.card (TreeLeafIndex (n + 2)) →
      (∀ i, (1 / 3 : ℝ) ≤ residueDensity (sets i)) →
      (∀ i, residueDensity (sets i) ≤ 2 / 3) →
      (∀ i, (sets i).Nonempty) → (∀ i, (sets i).card < p i) →
      (∀ i, 2 * β i ≤ ε) →
      (∀ i (χ : MulChar (ZMod (p i)) ℂ), χ ≠ 1 → ∀ a : ZMod (p i),
        ‖((sets i).card : ℂ)⁻¹ * ∑ x ∈ sets i, χ⁻¹ (-a - x)‖ ≤ β i) →
      amp ≤ Real.exp (F * m) → 0 ≤ y →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      M ≤ bulkProgressionCutoff L →
      pageAtModulus M (selectedPageZero P (bulkProgressionCutoff L)) =
        pageAtModulus r (selectedPageZero P (bulkProgressionCutoff L)) →
      (∀ x, |φ x| ≤ Bφ) → (∀ x y, |φ x - φ y| ≤ Dφ * |x - y|) →
      (∀ x, 1 ≤ |x| → φ x = 0) →
      (Fintype.card Cell : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) →
      (∀ j c, 1 ≤ u j c) → (∀ j c, Real.exp ((39 / 10000 : ℝ) * L) ≤ u j c) →
      (∀ j c, u j c ≤ v j c) → (∀ j c, v j c ≤ u j c + 1) →
      (∀ j c d, c ≠ d → v j c ≤ u j d ∨ v j d ≤ u j c) →
      (∀ j c, (M : ℝ) ≤ Real.exp (u j c)) →
      (∀ j, S j ⊆ primes) →
      (∀ j, ((deleted j).card : ℝ) ≤ Real.exp (Cmass * L)) →
      (∀ j, Real.exp (-Cmass * L) ≤ ∑ q ∈ S j, (q : ℝ)⁻¹) →
      (∀ j i, i ∉ Set.range (movingPatternBulkEmbedding e slot) → (base i : ℕ) ∈ deleted j) →
      (∀ q ∈ outside, q.Prime) → (∀ j q, q ∈ outside → q ∈ deleted j) →
      ∀ _c₀ : Cell × (ZMod M)ˣ,
      ∀ initial : (TreeLeafIndex (n + 2) × Fin m) → Finset ℕ,
      (∀ j, initial j ⊆ S j) → (∀ j, S j \ deleted j ⊆ initial j) →
      ∀ ν : Bidx → primes → ℝ,
      (∀ j, ν (slot j) = primeSubsetPrior primes (initial j)) →
      ‖movingPatternBulkMean e ν slot
        (movingPatternLogPrimeObservable e t small slot perm pattern primes hprimes
          childBound pivotBound hfreq Fw Ew outside R r p
          (fun i => normalizedResidueTransform (sets i)) twist P Qfreq
          y ψ X lo hi hlo hhi φ G XL U logSlots cb) base‖ ≤
        Real.exp (-gain * m) + Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
          2 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)) := by
  obtain ⟨ε, hε, hε1, cutoff, hcutoff, hrate⟩ :=
    P.movingPattern_half_log_initial_prime_rate_window ψ n r₀ k A H Bφ Dφ F Cmass gain
      hA hH hF hCmass hBφ hDφ Dlog hDlog hloglip tlog htlog
  refine ⟨ε, hε, hε1, cutoff, hcutoff, ?_⟩
  filter_upwards [hrate] with L hrate
  dsimp only
  intro lo hi hlo hhi hwidth Bidx Cidx Cell _ N e tierB tierC t small slot perm pattern primes hprimes base
    childBound pivotBound hfreq Fw Ew outside R r _ p _ hc _ twist sets β Qfreq y X j₀ φ G XL U u v deleted logSlots cb
    hslots hm hsmall hB htier hsmallLen hR hr hV hp hfreqp hsmallp hsamplesp hgood
    hdlo hdhi hsets hsetsp hβ hbias hamp hy hpupper hMQ hpage hφ hlip hφout
    hcard hu hulow huv hshort hsep hMcell hS hdel hmass hdelbase hout hdelout c₀ initial hsub hretain ν hν
  rw [movingPatternBulkMean_logPrimeObservable]
  · exact hrate lo hi hlo hhi hwidth Bidx Cidx Cell N e tierB tierC t small slot perm pattern
      (fun i => (base i : ℕ)) primes hprimes (fun i _ => hprimes _ (base i).property)
      childBound pivotBound hfreq Fw Ew outside R r p hc twist sets β Qfreq y X j₀ φ G XL U u v deleted logSlots cb
      hslots hm hsmall hB htier hsmallLen hR hr hV hp hfreqp hsmallp hsamplesp hgood
      hdlo hdhi hsets hsetsp hβ hbias hamp hy hpupper hMQ hpage hφ hlip hφout
      hcard hu hulow huv hshort hsep hMcell hS hdel hmass hdelbase hout hdelout c₀ initial hsub hretain
  · exact hν

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternMixedCRT.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingPatternHaarProduct_eq_image {A B C : Type*} [Fintype C] {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C) (x : Fin (N + 1) → A)
    (P : Finset ℕ) [∀ p : P, Fact p.val.Prime]
    (hP : P = Finset.univ.image (fun c : C => prime (x (e.symm (.inr c)))))
    (hinj : Function.Injective (fun c : C => prime (x (e.symm (.inr c))))) :
    movingPatternHaarProduct e prime hprime n t small bulk pattern x =
      ∏ p : P, movingInternalHaarAverage (fun i => prime (x i))
        (movingPatternFinData e n t small bulk pattern) p.val := by
  let f : C → P := fun c => ⟨prime (x (e.symm (.inr c))), by
    rw [hP]
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact hinj (congrArg Subtype.val hab)
    · intro p
      have hp : p.val ∈ Finset.univ.image (fun c : C => prime (x (e.symm (.inr c)))) := by
        simpa only [hP] using p.property
      obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hp
      exact ⟨c, Subtype.ext hc⟩
  let T := movingPatternFinData e n t small bulk pattern
  let : ∀ c : C, Fact (prime (x (e.symm (.inr c)))).Prime := fun _ => ⟨hprime _⟩
  change (∏ c : C, movingInternalHaarAverage (fun i => prime (x i)) T
    (prime (x (e.symm (.inr c))))) = _
  exact Fintype.prod_equiv (Equiv.ofBijective f hf) _ _ (fun _ => rfl)

section
variable {B C I : Type*} [Fintype C] [Fintype I] {N n m : ℕ}
  (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
  (small : Bool → TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
  (perm : Equiv.Perm (TreeLeafIndex n × Fin m)) (pattern : Bool × MovingSampleIndex n → C)
  (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
  (childBound pivotBound : ℕ → ℕ)
  (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
  (F : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℂ)
  (E : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℤ → ℤ → ℝ)
  (outside : List ℕ) (R : ℤ) (r : ℕ) [NeZero r]
  (p : I → ℕ) [∀ i, Fact (p i).Prime] (g : ∀ i, ZMod (p i) → ℂ)
  (twist : ∀ i, Bool → (ZMod (p i))ˣ) (input : PublishedProgressionInput) (Q : ℕ)
  (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
  (φ : ℝ → ℝ) (G : ℕ → ℝ)


theorem movingPatternPrimeObservable_crt (x : Fin (N + 1) → primes)
    (P : Finset ℕ) [∀ q : P, Fact q.val.Prime]
    [∀ b, NeZero (movingArithmeticModuli r p P Finset.univ b)]
    [NeZero (∏ b, movingArithmeticModuli r p P Finset.univ b)]
    (hP : P = Finset.univ.image (fun c : C => (x (e.symm (.inr c)) : ℕ)))
    (hinj : Function.Injective (fun c : C => (x (e.symm (.inr c)) : ℕ)))
    (hR : ∀ b, (movingPatternFinBulkData e n m t small slot perm pattern b).frequencyProduct ∣ R)
    (hprecision : R ^ (n + 1) ∣ (r : ℤ))
    (hcover : ∀ b, ∀ o ∈ (movingPatternFinBulkData e n m t small slot perm pattern b).occurrences,
      ∀ i ∈ o.current.compensationSlots, (x i : ℕ) ∈ P)
    (hc : Pairwise (fun b c => (movingArithmeticModuli r p P Finset.univ b).Coprime
      (movingArithmeticModuli r p P Finset.univ c)))
    (hpage : pageAtModulus (∏ b, movingArithmeticModuli r p P Finset.univ b)
      (selectedPageZero input Q) = pageAtModulus r (selectedPageZero input Q)) (u v : ℝ) :
    let value := fun i => (x i : ℕ)
    let T := movingPatternFinBulkData e n m t small slot perm pattern
    let nodes := fun b => (T b).formulaNodes value
      (fun i => (hprimes _ (x i).property).ne_zero) childBound pivotBound
      (movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hfreq b)
      (.prime false) (.prime true)
    movingPatternPrimeObservable e t small slot perm pattern primes hprimes childBound pivotBound
      hfreq F E outside R r p g twist input Q v ψ X lo hi hlo hhi φ G (Real.exp u) (Real.exp v) x *
      movingPatternHaarProduct e (fun q : primes => (q : ℕ)) (fun q => hprimes _ q.property)
        n t small (movingPatternBulkLeaves n m slot perm) pattern x =
    movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G (Real.exp u) (Real.exp v) *
      correctedMixedPairAverage input Q (∏ b, movingArithmeticModuli r p P Finset.univ b)
        (movingSeparatedPairResidueCoefficient p value outside F E g (fun b i => twist i b)
          Finset.univ T nodes R) v := by
  dsimp only
  let value := fun i => (x i : ℕ)
  let T := movingPatternFinBulkData e n m t small slot perm pattern
  let hf := movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hfreq
  let nodes := fun b => (T b).formulaNodes value
    (fun i => (hprimes _ (x i).property).ne_zero) childBound pivotBound (hf b)
    (.prime false) (.prime true)
  have h := movingSeparatedPairResidueCoefficient_page_factorization p value outside F E g
    (fun b i => twist i b) T nodes R r P Finset.univ hf hR hprecision hcover hc input Q hpage v
  have hspec : (∏ i : (Finset.univ : Finset I),
      movingSpectatorHaarAverage value (p i.val) (g i.val) (fun b => twist i.val b) T) =
      ∏ i : I, movingSpectatorHaarAverage value (p i) (g i) (twist i) T := by
    exact Finset.prod_coe_sort Finset.univ
      (fun i => movingSpectatorHaarAverage value (p i) (g i) (twist i) T)
  rw [hspec] at h
  rw [h, movingPatternHaarProduct_eq_image e (fun q : primes => (q : ℕ))
    (fun q => hprimes _ q.property) t small (movingPatternBulkLeaves n m slot perm) pattern x P hP hinj]
  unfold movingPatternPrimeObservable
  let K := movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G (Real.exp u) (Real.exp v)
  let A := movingFrequencyPageAverage value outside F E T nodes R r input Q v
  let S := ∏ i, movingSpectatorHaarAverage value (p i) (g i) (twist i) T
  let H := ∏ q : P, movingInternalHaarAverage value T q.val
  change (K * (A * S)) * H = K * ((A * H) * S)
  ring

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternMixedIntegralCRT.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap

section
variable {B C I : Type*} [Fintype C] [Fintype I] {N n m : ℕ}
  (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
  (small : Bool → TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
  (perm : Equiv.Perm (TreeLeafIndex n × Fin m)) (pattern : Bool × MovingSampleIndex n → C)
  (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
  (childBound pivotBound : ℕ → ℕ)
  (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
  (F : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℂ)
  (E : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℤ → ℤ → ℝ)
  (outside : List ℕ) (R : ℤ) (r : ℕ) [NeZero r]
  (p : I → ℕ) [∀ i, Fact (p i).Prime] (g : ∀ i, ZMod (p i) → ℂ)
  (twist : ∀ i, Bool → (ZMod (p i))ˣ) (input : PublishedProgressionInput) (Q : ℕ)
  (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
  (φ : ℝ → ℝ) (G : ℕ → ℝ)


theorem movingPatternPrimeObservable_weighted_integral_crt (x : Fin (N + 1) → primes)
    (P : Finset ℕ) [∀ q : P, Fact q.val.Prime]
    [∀ b, NeZero (movingArithmeticModuli r p P Finset.univ b)]
    [NeZero (∏ b, movingArithmeticModuli r p P Finset.univ b)]
    (hP : P = Finset.univ.image (fun c : C => (x (e.symm (.inr c)) : ℕ)))
    (hinj : Function.Injective (fun c : C => (x (e.symm (.inr c)) : ℕ)))
    (hR : ∀ b, (movingPatternFinBulkData e n m t small slot perm pattern b).frequencyProduct ∣ R)
    (hprecision : R ^ (n + 1) ∣ (r : ℤ))
    (hcover : ∀ b, ∀ o ∈ (movingPatternFinBulkData e n m t small slot perm pattern b).occurrences,
      ∀ i ∈ o.current.compensationSlots, (x i : ℕ) ∈ P)
    (hc : Pairwise (fun b c => (movingArithmeticModuli r p P Finset.univ b).Coprime
      (movingArithmeticModuli r p P Finset.univ c)))
    (hpage : pageAtModulus (∏ b, movingArithmeticModuli r p P Finset.univ b)
      (selectedPageZero input Q) = pageAtModulus r (selectedPageZero input Q))
    (W : ℝ → ℝ → ℂ) (u v a b center : ℝ) :
    let value := fun i => (x i : ℕ)
    let T := movingPatternFinBulkData e n m t small slot perm pattern
    let nodes := fun side => (T side).formulaNodes value
      (fun i => (hprimes _ (x i).property).ne_zero) childBound pivotBound
      (movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hfreq side)
      (.prime false) (.prime true)
    (∫ z in Set.Ioc u v, ∫ y in Set.Ioc a b,
      (W z y * movingPatternPrimeObservable e t small slot perm pattern primes hprimes childBound pivotBound
        hfreq F E outside R r p g twist input Q y ψ X lo hi hlo hhi φ G
        (Real.exp z) (Real.exp y) x) * (Real.exp (z - center) : ℂ) / (y : ℂ)) *
      movingPatternHaarProduct e (fun q : primes => (q : ℕ)) (fun q => hprimes _ q.property)
        n t small (movingPatternBulkLeaves n m slot perm) pattern x =
    ∫ z in Set.Ioc u v, ∫ y in Set.Ioc a b,
      (W z y * movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G (Real.exp z) (Real.exp y) *
        correctedMixedPairAverage input Q (∏ j, movingArithmeticModuli r p P Finset.univ j)
          (movingSeparatedPairResidueCoefficient p value outside F E g (fun side i => twist i side)
            Finset.univ T nodes R) y) * (Real.exp (z - center) : ℂ) / (y : ℂ) := by
  dsimp only
  have key : ∀ z y : ℝ,
      let value := fun i => (x i : ℕ)
      let T := movingPatternFinBulkData e n m t small slot perm pattern
      let nodes := fun side => (T side).formulaNodes value
        (fun i => (hprimes _ (x i).property).ne_zero) childBound pivotBound
        (movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hfreq side)
        (.prime false) (.prime true)
      (W z y * movingPatternPrimeObservable e t small slot perm pattern primes hprimes childBound pivotBound
        hfreq F E outside R r p g twist input Q y ψ X lo hi hlo hhi φ G
        (Real.exp z) (Real.exp y) x) * (Real.exp (z - center) : ℂ) / (y : ℂ) *
        movingPatternHaarProduct e (fun q : primes => (q : ℕ)) (fun q => hprimes _ q.property)
          n t small (movingPatternBulkLeaves n m slot perm) pattern x =
      (W z y * movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G (Real.exp z) (Real.exp y) *
          correctedMixedPairAverage input Q (∏ j, movingArithmeticModuli r p P Finset.univ j)
            (movingSeparatedPairResidueCoefficient p value outside F E g (fun side i => twist i side)
              Finset.univ T nodes R) y) * (Real.exp (z - center) : ℂ) / (y : ℂ) := by
    intro z y
    dsimp only
    let value : Fin (N + 1) → ℕ := fun i => (x i : ℕ)
    let T := movingPatternFinBulkData e n m t small slot perm pattern
    let nodes := fun side => (T side).formulaNodes value
      (fun i => (hprimes _ (x i).property).ne_zero) childBound pivotBound
      (movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hfreq side)
      (.prime false) (.prime true)
    have he := movingPatternPrimeObservable_crt e t small slot perm pattern primes hprimes
      childBound pivotBound hfreq F E outside R r p g twist input Q ψ X lo hi hlo hhi φ G
      x P hP hinj hR hprecision hcover hc hpage z y
    dsimp only at he
    calc
      _ = (W z y * (movingPatternPrimeObservable e t small slot perm pattern primes hprimes
          childBound pivotBound hfreq F E outside R r p g twist input Q y ψ X lo hi hlo hhi φ G
          (Real.exp z) (Real.exp y) x * movingPatternHaarProduct e (fun q : primes => (q : ℕ))
            (fun q => hprimes _ q.property) n t small (movingPatternBulkLeaves n m slot perm) pattern x)) *
            (Real.exp (z - center) : ℂ) / (y : ℂ) := by ring
      _ = (W z y * (movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G
            (Real.exp z) (Real.exp y) * correctedMixedPairAverage input Q
              (∏ j, movingArithmeticModuli r p P Finset.univ j)
              (movingSeparatedPairResidueCoefficient p value outside F E g (fun side i => twist i side)
                Finset.univ T nodes R) y)) *
            (Real.exp (z - center) : ℂ) / (y : ℂ) :=
        congrArg (fun t : ℂ => (W z y * t) * (Real.exp (z - center) : ℂ) / (y : ℂ)) he
      _ = _ := by ring
  dsimp only at key
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      dsimp only
      exact key z y


theorem movingPatternPrimeObservable_outer_integral_crt (x : Fin (N + 1) → primes)
    (P : Finset ℕ) [∀ q : P, Fact q.val.Prime]
    [∀ b, NeZero (movingArithmeticModuli r p P Finset.univ b)]
    [NeZero (∏ b, movingArithmeticModuli r p P Finset.univ b)]
    (hP : P = Finset.univ.image (fun c : C => (x (e.symm (.inr c)) : ℕ)))
    (hinj : Function.Injective (fun c : C => (x (e.symm (.inr c)) : ℕ)))
    (hR : ∀ b, (movingPatternFinBulkData e n m t small slot perm pattern b).frequencyProduct ∣ R)
    (hprecision : R ^ (n + 1) ∣ (r : ℤ))
    (hcover : ∀ b, ∀ o ∈ (movingPatternFinBulkData e n m t small slot perm pattern b).occurrences,
      ∀ i ∈ o.current.compensationSlots, (x i : ℕ) ∈ P)
    (hc : Pairwise (fun b c => (movingArithmeticModuli r p P Finset.univ b).Coprime
      (movingArithmeticModuli r p P Finset.univ c)))
    (hpage : pageAtModulus (∏ b, movingArithmeticModuli r p P Finset.univ b)
      (selectedPageZero input Q) = pageAtModulus r (selectedPageZero input Q))
    (density Jleft Jright : ℝ) (diagonal : Bool) (u v a b center : ℝ) :
    let value := fun i => (x i : ℕ)
    let T := movingPatternFinBulkData e n m t small slot perm pattern
    let nodes := fun side => (T side).formulaNodes value
      (fun i => (hprimes _ (x i).property).ne_zero) childBound pivotBound
      (movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hfreq side)
      (.prime false) (.prime true)
    (∫ z in Set.Ioc u v, ∫ y in Set.Ioc a b,
      ((giantOuterWeight φ Jleft Jright diagonal (Real.exp z) (Real.exp y) * (density : ℂ)) *
        movingPatternPrimeObservable e t small slot perm pattern primes hprimes childBound pivotBound
          hfreq F E outside R r p g twist input Q y ψ X lo hi hlo hhi φ G
          (Real.exp z) (Real.exp y) x) * (Real.exp (z - center) : ℂ) / (y : ℂ)) *
      movingPatternHaarProduct e (fun q : primes => (q : ℕ)) (fun q => hprimes _ q.property)
        n t small (movingPatternBulkLeaves n m slot perm) pattern x =
    ∫ z in Set.Ioc u v, ∫ y in Set.Ioc a b,
      movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal
        (Real.exp z) (Real.exp y) * (Real.exp (z - center) : ℂ) *
        ((density : ℂ) * correctedMixedPairAverage input Q
          (∏ j, movingArithmeticModuli r p P Finset.univ j)
          (movingSeparatedPairResidueCoefficient p value outside F E g (fun side i => twist i side)
            Finset.univ T nodes R) y) / (y : ℂ) := by
  dsimp only
  have hW := movingPatternPrimeObservable_weighted_integral_crt e t small slot perm pattern primes hprimes
    childBound pivotBound hfreq F E outside R r p g twist input Q ψ X lo hi hlo hhi φ G
    x P hP hinj hR hprecision hcover hc hpage
    (W := fun z y => giantOuterWeight φ Jleft Jright diagonal (Real.exp z) (Real.exp y) *
      (density : ℂ))
    u v a b center
  dsimp only at hW
  rw [hW]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      dsimp only
      unfold movingOuterKernel
      ring

end
end Ostmann

end OAI

end
