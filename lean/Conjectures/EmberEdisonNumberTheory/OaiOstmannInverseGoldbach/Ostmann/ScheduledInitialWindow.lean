import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimitiveLiftReduction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailBroadPriorBalance
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailPairDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialPrimeWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingLivePrimeDivisors
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingDiagonalErrorBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailSparsePairSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledAmplitudeAlphabet
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLogBlockMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MertensHarmonicBands
import Mathlib.Data.List.Pairwise
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialMovingWeight
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogIntegrand
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRestoredEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingTemplateSymmetrizedDiagonal

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailSpectatorSupply.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem eventual_tail_spectator_supply
    (hsize : PublishedSummandSizeBound) {C : ℝ} (hM : MertensLowerBound C)
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (α β ε c : ℝ) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hc : 0 < c)
    (hsmall : (fun L => tailCharacterBandMass A N α β L) =o[atTop] (fun L : ℝ => L)) :
    ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ, P ⊆ closedLogLogPrimeBand α β L →
      ∃ Q ⊆ P, (∑ p ∈ P, (p : ℝ)⁻¹) - c * L ≤ ∑ p ∈ Q, (p : ℝ)⁻¹ ∧
        ∀ p ∈ Q, 3 ≤ p ∧
          (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
          residueDensity (tailDensityMask A N p) ≤ 2 / 3 ∧
          tailCharacterBias A N p ≤ ε / 2 ∧
          ∀ hp : p.Prime,
            @MixedFourierBound p ⟨hp⟩
              (@normalizedResidueTransform p ⟨hp.ne_zero⟩ (tailDensityMask A N p)) ε := by
  classical
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hgrowth : Tendsto (fun L : ℝ => Real.exp (Real.exp (α * L))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hα))
  filter_upwards [h.eventual_unbalanced_band_mass hsize hM hA hB N hN α β (c / 2)
    hα hβ (by positivity), eventual_bad_tail_character_mass A N α β δ (c / 2)
      hδ (by positivity) hsmall,
    hgrowth.eventually (eventually_ge_atTop (max 3 ((3 / ε) ^ 2)))]
    with L hbal hchar hlarge P hP
  let balanced := fun p => (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
    residueDensity (tailDensityMask A N p) ≤ 2 / 3
  let Q := P.filter (fun p => balanced p ∧ tailCharacterBias A N p ≤ δ)
  have hmass : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ (∑ p ∈ Q, (p : ℝ)⁻¹) + c * L := by
    have hpwise (p : ℕ) (_hp : p ∈ P) : (p : ℝ)⁻¹ ≤
        (if balanced p ∧ tailCharacterBias A N p ≤ δ then (p : ℝ)⁻¹ else 0) +
        (if ¬ balanced p then (p : ℝ)⁻¹ else 0) +
        (if δ < tailCharacterBias A N p then (p : ℝ)⁻¹ else 0) := by
      by_cases hb : balanced p <;> by_cases hd : tailCharacterBias A N p ≤ δ
      · simp only [hb, hd, and_self, ite_true, not_true_eq_false, ite_false, not_lt.mpr hd, add_zero]
        exact le_rfl
      · simp only [hb, hd, and_false, ite_false, not_true_eq_false, lt_of_not_ge hd, ite_true, zero_add]
        exact le_rfl
      · simp only [hb, hd, false_and, ite_false, not_false_eq_true, ite_true, not_lt.mpr hd, add_zero, zero_add]
        exact le_rfl
      · simp only [hb, hd, false_and, ite_false, not_false_eq_true, ite_true, lt_of_not_ge hd, zero_add]
        exact le_add_of_nonneg_right (by positivity)
    have hs := Finset.sum_le_sum hpwise
    simp only [Finset.sum_add_distrib] at hs
    rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter] at hs
    have hb := hbal P hP
    have hh := hchar P hP
    change (∑ p ∈ P.filter (fun p => ¬balanced p), (p : ℝ)⁻¹) ≤ _ at hb
    change (∑ p ∈ P.filter (fun p => δ < tailCharacterBias A N p), (p : ℝ)⁻¹) ≤ _ at hh
    change (∑ p ∈ P, (p : ℝ)⁻¹) ≤ (∑ p ∈ Q, (p : ℝ)⁻¹) + _ + _ at hs
    linarith only [hs, hb, hh]
  refine ⟨Q, Finset.filter_subset _ _, by linarith only [hmass], ?_⟩
  intro p hp
  obtain ⟨hpP, hbp, hbias⟩ := Finset.mem_filter.mp hp
  have hband := (mem_closedLogLogPrimeBand_iff α β L p).mp (hP hpP)
  have hpbound := prime_of_loglog_lower p hband.1 _ hband.2.1
  have hp3 : 3 ≤ p := by exact_mod_cast (le_max_left _ _).trans (hlarge.trans hpbound)
  refine ⟨hp3, hbp.1, hbp.2, by simpa only [δ] using hbias, ?_⟩
  intro hpp
  let : Fact p.Prime := ⟨hpp⟩
  have hp2 : p ≠ 2 := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hsq : (3 / ε) ^ 2 ≤ (p : ℝ) := (le_max_right _ _).trans (hlarge.trans hpbound)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by positivity : 0 ≤ 3 / ε)] at hsqrt
  have hprincipal : 3 / Real.sqrt (p : ℝ) ≤ ε := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hp0)).mpr
    have hh := (div_le_iff₀ hε).mp hsqrt
    linarith only [hh]
  have htwobias : 2 * tailCharacterBias A N p ≤ ε := by
    dsimp only [δ] at hbias
    linarith only [hbias]
  intro χ a
  exact (tail_transform_mixed_bound A N p hp2 hbp.1 hbp.2 χ a).trans
    (max_le hprincipal htwobias)


theorem EventuallyPrimeSumset.tail_spectator_supply
    (hBonami : PublishedBonamiBound) (P0 : PublishedProgressionInput)
    (H : PublishedRealZeroInput P0) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve) (hsize : PublishedSummandSizeBound)
    {C : ℝ} (hM : MertensEstimate C)
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (α β ε c : ℝ) (hα : 0 < α) (hαβ : α < β) (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ, P ⊆ closedLogLogPrimeBand α β L →
      ∃ Q ⊆ P, (∑ p ∈ P, (p : ℝ)⁻¹) - c * L ≤ ∑ p ∈ Q, (p : ℝ)⁻¹ ∧
        ∀ p ∈ Q, 3 ≤ p ∧
          (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
          residueDensity (tailDensityMask A N p) ≤ 2 / 3 ∧
          tailCharacterBias A N p ≤ ε / 2 ∧
          ∀ hp : p.Prime,
            @MixedFourierBound p ⟨hp⟩
              (@normalizedResidueTransform p ⟨hp.ne_zero⟩ (tailDensityMask A N p)) ε := by
  obtain ⟨cψ, ψ, hcψ, hreal, hψ0, hψ1, hsupp⟩ := exists_positive_fourier_cutoff
  have hquad := closedQuadraticBandMass_isLittleO_of_halfopen A N
    (quadraticBandMass_isLittleO hBonami P0 H hSiegel sieve hsize hA hB h N hN C hM
      cψ 3 hcψ le_rfl ψ hreal hψ0 hψ1 hsupp)
  exact eventual_tail_spectator_supply hsize hM.lower h hA hB N hN α β ε c
    hα (hα.trans hαβ) hε hc
    (P0.all_character_decorrelation hsize hM hA hB h N hN hquad α β hα hαβ)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FiniteTailSpectators.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem EventuallyPrimeSumset.finite_tail_spectators
    (hBonami : PublishedBonamiBound) (P0 : PublishedProgressionInput)
    (H : PublishedRealZeroInput P0) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve) (hsize : PublishedSummandSizeBound)
    {C : ℝ} (hM : MertensEstimate C)
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (k cutoff : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
      ∃ p : Fin (spectatorBulkCount k L) → ℕ, Function.Injective p ∧
        ∀ i, (p i).Prime ∧ cutoff ≤ p i ∧ p i ∉ D ∧
          Real.exp (Real.exp ((4 / 10000 : ℝ) * L)) ≤ p i ∧
          (p i : ℝ) ≤ Real.exp (Real.exp ((6 / 10000 : ℝ) * L)) ∧
          (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N (p i)) ∧
          residueDensity (tailDensityMask A N (p i)) ≤ 2 / 3 ∧
          tailCharacterBias A N (p i) ≤ ε / 2 ∧
          ∀ hp : (p i).Prime,
            @MixedFourierBound (p i) ⟨hp⟩
              (@normalizedResidueTransform (p i) ⟨hp.ne_zero⟩ (tailDensityMask A N (p i))) ε := by
  classical
  have hscale := tendsto_id.const_mul_atTop (show (0 : ℝ) < 1 / 10 by norm_num)
  have hmass := hscale.eventually (whole_shell_retained_linear_mass hM 10 (by norm_num))
  have hsupply := h.tail_spectator_supply hBonami P0 H hSiegel sieve hsize hM hA hB N hN
    (4 / 10000) (6 / 10000) ε (1 / 320000) (by norm_num) (by norm_num) hε (by norm_num)
  let Ccount : ℝ := 320000 * ((k : ℝ) ^ 4 + 1)
  have hCcount : 0 < Ccount := by dsimp [Ccount]; positivity
  have hgrowth := Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show (0 : ℝ) < 4 / 10000 by norm_num)))
  filter_upwards [hmass, hsupply, hgrowth.eventually (eventually_ge_atTop (max Ccount cutoff)),
    eventually_ge_atTop (0 : ℝ)] with L hmass hsupply hlarge hL D hD
  simp only [id_eq, Function.comp_apply] at hmass hlarge
  let S := primeLogCellSet 1 0 (Real.exp ((4 / 10000 : ℝ) * L))
    (Real.exp ((6 / 10000 : ℝ) * L))
  let P := S \ D
  have hmassP : L / 160000 ≤ ∑ p ∈ P, (p : ℝ)⁻¹ := by
    have hh := hmass D (by convert hD using 1; congr 1; ring)
    rw [show (1 / 10 : ℝ) * L / 16000 = L / 160000 by ring,
      show (4 / 1000 : ℝ) * ((1 / 10) * L) = (4 / 10000) * L by ring,
      show (6 / 1000 : ℝ) * ((1 / 10) * L) = (6 / 10000) * L by ring] at hh
    exact hh
  have hPrange (p : ℕ) (hp : p ∈ P) : p.Prime ∧
      Real.exp (Real.exp ((4 / 10000 : ℝ) * L)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.exp ((6 / 10000 : ℝ) * L)) := by
    obtain ⟨hprime, _, hlo, hhi⟩ := mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp hp).1
    refine ⟨hprime, ?_, ?_⟩
    · exact ((Real.lt_log_iff_exp_lt (by exact_mod_cast hprime.pos)).mp hlo).le
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast hprime.pos)).mp hhi
  have hPband : P ⊆ closedLogLogPrimeBand (4 / 10000) (6 / 10000) L := by
    intro p hp
    obtain ⟨hpp, _, hlo, hhi⟩ := mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp hp).1
    apply (mem_closedLogLogPrimeBand_iff _ _ _ _).mpr
    exact ⟨hpp, (Real.le_log_iff_exp_le (Real.log_pos (by exact_mod_cast hpp.one_lt))).mpr hlo.le,
      (Real.log_le_iff_le_exp (Real.log_pos (by exact_mod_cast hpp.one_lt))).mpr hhi⟩
  obtain ⟨Q, hQP, hmassQ, hgood⟩ := hsupply P hPband
  have hQmass : L / 320000 ≤ ∑ p ∈ Q, (p : ℝ)⁻¹ := by linarith only [hmassP, hmassQ]
  have hQmin (p : ℕ) (hp : p ∈ Q) : Ccount ≤ (p : ℝ) :=
    (le_max_left _ _).trans (hlarge.trans (hPrange p (hQP hp)).2.1)
  have hQupper : (∑ p ∈ Q, (p : ℝ)⁻¹) ≤ (Q.card : ℝ) / Ccount := by
    calc
      _ ≤ ∑ _p ∈ Q, Ccount⁻¹ := Finset.sum_le_sum (fun p hp =>
        by simpa only [one_div] using one_div_le_one_div_of_le hCcount (hQmin p hp))
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hQcard : spectatorBulkCount k L ≤ Q.card := by
    have hh := (le_div_iff₀ hCcount).mp (hQmass.trans hQupper)
    have he : L / 320000 * Ccount = ((k : ℝ) ^ 4 + 1) * L := by dsimp [Ccount]; ring
    rw [he] at hh
    have hm := spectatorBulkCount_upper k L hL
    have hh' : (spectatorBulkCount k L : ℝ) ≤ Q.card :=
      hm.trans (by nlinarith only [hh, hL])
    exact_mod_cast hh'
  let e : Fin (spectatorBulkCount k L) ↪ Fin Q.card :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hQcard⟩, by
      intro i j hij
      apply Fin.ext
      exact congrArg (fun x : Fin Q.card => x.val) hij⟩
  let p := fun i => primeFamilyEnumeration Q (e i)
  refine ⟨p, (primeFamilyEnumeration_injective Q).comp e.injective, ?_⟩
  intro i
  have hpi : p i ∈ Q := primeFamilyEnumeration_mem Q (e i)
  have hpiP := hQP hpi
  obtain ⟨hpp, hlo, hhi⟩ := hPrange _ hpiP
  obtain ⟨_, hbal1, hbal2, hbias, hmix⟩ := hgood _ hpi
  have hcutoff : (cutoff : ℝ) ≤ p i :=
    (le_max_right _ _).trans (hlarge.trans hlo)
  exact ⟨hpp, by exact_mod_cast hcutoff, (Finset.mem_sdiff.mp hpiP).2,
    hlo, hhi, hbal1, hbal2, hbias, hmix⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedDiagonalBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem selected_diagonal_budget {CM : ℝ} (hM : MertensEstimate CM)
    (n s k : ℕ) (hk : 0 < k) (c K Bs BD Bz B ε εdiag : ℝ)
    (hc : 0 < c) (hK : 0 ≤ K) (hBs : 0 ≤ Bs) (hBD0 : 0 ≤ BD)
    (hε : 0 < ε) (hεdiag : 0 ≤ εdiag)
    (hbudget : 4 * (K + 1) * s ≤ ε * (k : ℝ) ^ 4) (hBz : 9 ≤ Bz)
    (hBD : Bs + 2 * B +
      (Real.log 2 - Real.log (1 / 16000 : ℝ) + 5 / 4 + ε + Real.log 12 + 1 + εdiag) + 6 ≤ BD) :
    let r : ℝ := (2 ^ n : ℕ)
    let gain := max 0 ((Real.log 2 + Real.log ((k : ℝ) ^ 4 / (1 / 16000 : ℝ)) +
      Real.log r + ε + 2 * B + 6) * r)
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      let z := (k : ℝ) ^ 4
      let Δ := spectatorBaseGap Bs z m
      let bad := (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) *
        Real.exp (r * m * (-(3 / 4 : ℝ) * Real.log r + 5 / 4))
      ∀ (global : Finset ℕ) (Q : MovingRegularSlot n s m → Finset ℕ),
      (global.card : ℝ) ≤ Real.exp ((K + 1) * L) →
      (∀ j, Q (movingTemplateBulk n s m j) =
        primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
          (Real.exp ((6 / 1000 : ℝ) * L)) \ global) →
      (∀ j, c / Real.exp (K * L) ≤ ∑ q ∈ Q j, (q : ℝ)⁻¹) →
      ∀ arch : ℝ, 0 ≤ arch → arch ≤ Real.exp (-spectatorStepGap BD Bz z r m) →
      arch * (((Fintype.card (MovingRegularSlot n s m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹)) *
        (4 * (bad * (Real.exp (r * Δ + (Real.log 12 + 1) * r * m + εdiag * m) +
          5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L))) +
          Real.exp (-gain * m) + 5 * Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)))) ≤
          Real.exp (-(2 * B + 3) * r * m) := by
  intro r gain
  have hr : 1 ≤ r := by dsimp [r]; exact_mod_cast Nat.one_le_two_pow
  have hz : 1 ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hk)
  have hg0 : 0 ≤ gain := le_max_left _ _
  filter_upwards [selected_bad_diagonal_rate hM n s k hk c K Bs BD Bz B ε εdiag
      hc hK hε hεdiag hbudget hBz hBD,
    eventual_moving_harmonic_scale n s k hk (K + 1) (1 / 16000) ε (by norm_num) hε hbudget,
    whole_shell_retained_linear_mass hM (K + 1) (by linarith),
    eventual_moving_comparison_error k gain hg0,
    (spectatorBulkCount_tendsto k hk).eventually (eventually_ge_atTop (Real.log 48)),
    eventually_ge_atTop (max 1 (-Real.log c))] with L hbad hnorm hbulk herr hm hL
  dsimp only at hbad hnorm ⊢
  intro global Q hglobal hQ hmass arch harch0 harch
  let m := spectatorBulkCount k L
  let Z : ℝ := ((Fintype.card (MovingRegularSlot n s m)).factorial : ℝ) *
    (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹)
  let D := Real.exp (r * spectatorBaseGap Bs ((k : ℝ) ^ 4) m +
    (Real.log 12 + 1) * r * m + εdiag * m)
  let bad := (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) *
    Real.exp (r * m * (-(3 / 4 : ℝ) * Real.log r + 5 / 4))
  let E := Real.exp (-(2 * B + 6) * r * m)
  have hZ0 : 0 ≤ Z := by dsimp [Z]; positivity
  have hb : (arch * Z) * bad * D ≤ E := by
    have h := hbad global Q hglobal hQ hmass arch harch
    change arch * (bad * Z) * D ≤ E at h
    convert h using 1; ring
  have hmassBound := hnorm (fun i => ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (fun j => selected_prime_mass_exp_lower c K L hc hL _ (hmass _))
    (fun j => by rw [show (j.1, Sum.inr j.2) = movingTemplateBulk n s m j from rfl, hQ j]
                 convert hbulk global hglobal using 1; ring)
  let A := Real.log 2 + Real.log ((k : ℝ) ^ 4 / (1 / 16000 : ℝ)) + Real.log r + ε
  have hZ : Z ≤ Real.exp (A * r * m) := by
    simpa only [Z, A, r, m, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using hmassBound
  have hstep : 0 ≤ spectatorStepGap BD Bz ((k : ℝ) ^ 4) r m := by
    unfold spectatorStepGap
    have hzlog := Real.log_nonneg hz
    have hrlog := Real.log_nonneg hr
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    positivity
  have harch1 : arch ≤ 1 := harch.trans ((Real.exp_le_one_iff.mpr (by linarith :
    -spectatorStepGap BD Bz ((k : ℝ) ^ 4) r m ≤ 0)))
  have hg : (arch * Z) * Real.exp (-gain * m) ≤ E := by
    apply (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right harch1 hZ0).trans (by simpa using hZ)) (Real.exp_nonneg _)).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hgg : (A + 2 * B + 6) * r ≤ gain := le_max_right _ _
    have hgm := mul_le_mul_of_nonneg_right hgg (Nat.cast_nonneg m (α := ℝ))
    linarith
  have hD : 1 ≤ D := by
    apply Real.one_le_exp
    have hzlog := Real.log_nonneg hz
    have h12 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 12)
    dsimp only [D, spectatorBaseGap]
    positivity
  have heD : Real.exp (-Real.exp ((12 / 10000 : ℝ) * L)) ≤ D :=
    (Real.exp_le_one_iff.mpr (by linarith [Real.exp_pos ((12 / 10000 : ℝ) * L)])).trans hD
  apply moving_diagonal_reserve B r m _ (by
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    have hlog : 0 ≤ Real.log 48 := Real.log_nonneg (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hr hm0])
  exact moving_diagonal_four_term_bound (arch * Z) bad D (Real.exp (-gain * m))
    (Real.exp (-Real.exp ((12 / 10000 : ℝ) * L))) E
    (mul_nonneg harch0 hZ0) (by dsimp [bad]; positivity) heD herr hb hg

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/EarlyDiagonalBudget.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem early_bad_multiplier_one_le (n : ℕ) (hn : n ≤ 1) (m : ℝ) (hm : 0 ≤ m) :
    1 ≤ (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) *
      Real.exp ((2 ^ n : ℕ) * m * (-(3 / 4 : ℝ) * Real.log (2 ^ n : ℕ) + 5 / 4)) := by
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · norm_num only [pow_zero, Nat.cast_one, Real.log_one, mul_zero, zero_add,
      Nat.reduceAdd, Nat.reduceMul, one_pow, Nat.cast_ofNat, one_mul]
    have he : 1 ≤ Real.exp (m * (5 / 4)) := Real.one_le_exp (by positivity)
    linarith
  · norm_num only [pow_one, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.cast_ofNat]
    have hlog : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have he : 1 ≤ Real.exp (2 * m * (-(3 / 4 : ℝ) * Real.log 2 + 5 / 4)) :=
      Real.one_le_exp (mul_nonneg (by positivity) (by linarith))
    linarith

theorem early_diagonal_energy_le (n : ℕ) (hn : n ≤ 1) (m main err tail : ℝ)
    (hm : 0 ≤ m) (hmain : 0 ≤ main) (herr : 0 ≤ err) (htail : 0 ≤ tail) :
    4 * (main + 5 * err) ≤
      4 * ((((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) *
        Real.exp ((2 ^ n : ℕ) * m * (-(3 / 4 : ℝ) * Real.log (2 ^ n : ℕ) + 5 / 4)) *
          (main + 5 * err) + tail + 5 * err) := by
  have h := mul_le_mul_of_nonneg_right (early_bad_multiplier_one_le n hn m hm)
    (show 0 ≤ main + 5 * err by positivity)
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailCoordinateTransport.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

theorem tail_low_energy_congr {n : ℕ} (p q : Fin n → ℕ)
    [∀ i, NeZero (p i)] [∀ i, NeZero (q i)] (hpq : p = q)
    (A : Set ℕ) (N K : ℕ) (E : Finset ℤ) :
    countingVectorNorm (lowModeVector K (averagedCoordinates E
      (fun x => tensorPointCoordinates p (fun i => tailDensityMask A N (p i))
        (fun i => (x : ZMod (p i)))))) ^ 2 =
    countingVectorNorm (lowModeVector K (averagedCoordinates E
      (fun x => tensorPointCoordinates q (fun i => tailDensityMask A N (q i))
        (fun i => (x : ZMod (q i)))))) ^ 2 := by
  cases hpq
  rfl

theorem tail_complement_low_energy_congr {n : ℕ} (p q : Fin n → ℕ)
    [∀ i, NeZero (p i)] [∀ i, NeZero (q i)] (hpq : p = q)
    (A : Set ℕ) (N K : ℕ) (E : Finset ℤ) :
    countingVectorNorm (lowModeVector K (averagedCoordinates E
      (fun x => tensorPointCoordinates p (fun i => Finset.univ \ tailDensityMask A N (p i))
        (fun i => (x : ZMod (p i)))))) ^ 2 =
    countingVectorNorm (lowModeVector K (averagedCoordinates E
      (fun x => tensorPointCoordinates q (fun i => Finset.univ \ tailDensityMask A N (q i))
        (fun i => (x : ZMod (q i)))))) ^ 2 := by
  cases hpq
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledLiveBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem scheduledRegularPrior_support (A B : Set ℕ) (N hi : ℕ) (X : ℝ)
    (D P Qb : Finset ℕ) (top : ℕ) (cs : List ℕ) (n m : ℕ)
    (i : MovingRegularSlot n (scheduledSmallLength cs) m) (p : P)
    (hp : scheduledRegularPrior
      (fun c => primeSubsetPrior P (selectedTailCellPrimes A B N X hi D c))
      (primeSubsetPrior P Qb) top cs n m i p ≠ 0) :
    (p : ℕ) ∈ scheduledRegularPrimeSets (selectedTailCellPrimes A B N X hi D)
      Qb top cs n m i := by
  rw [scheduledRegularPrior_prime] at hp
  exact primeSubsetPrior_support P _ p hp

theorem selected_scheduled_regular_large
    {A B : Set ℕ} {N hi top : ℕ} {a C L X target : ℝ} {D P Qb : Finset ℕ}
    {cs : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L X hi D target top)
    (hcs : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L X hi D (w / 4) j) cs targets)
    (hL : 0 ≤ L)
    (hlower : ∀ j ∈ initialSmallCellList top cs, Real.exp ((1 / 100 : ℝ) * L) ≤ (j : ℝ))
    (hbulk : Qb ⊆ initialRegularPrimeRange L)
    (hbulklower : ∀ p ∈ Qb, Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (p : ℝ))
    (n m j V : ℕ) (hV : (V : ℝ) < Real.exp (Real.exp ((39 / 10000 : ℝ) * L)))
    (i : MovingRegularSlot n (scheduledSmallLength (cs.drop j)) m) (p : P)
    (hp : scheduledRegularPrior
      (fun c => primeSubsetPrior P (selectedTailCellPrimes A B N X hi D c))
      (primeSubsetPrior P Qb) top (cs.drop j) n m i p ≠ 0) : V < (p : ℕ) := by
  have hm := scheduledRegularPrior_support A B N hi X D P Qb top (cs.drop j) n m i p hp
  have hr := scheduledRegularPrimeSets_range htop hcs hL hlower hbulk hbulklower n m j i p hm
  exact_mod_cast hV.trans_le hr.2

theorem selected_scheduled_compensation_large
    {A B : Set ℕ} {N hi top : ℕ} {a C L X target : ℝ} {D P : Finset ℕ}
    {cs : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L X hi D target top)
    (hcs : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L X hi D (w / 4) j) cs targets)
    (hL : 0 ≤ L)
    (hlower : ∀ j ∈ initialSmallCellList top cs, Real.exp ((1 / 100 : ℝ) * L) ≤ (j : ℝ))
    (n V : ℕ) (hV : (V : ℝ) < Real.exp (Real.exp ((39 / 10000 : ℝ) * L)))
    (p : P) (hp : completedCompensationPrior A B N X hi D P top cs n p ≠ 0) : V < (p : ℕ) := by
  have hm := primeSubsetPrior_support P _ p hp
  have hr := (completedCompensationSets_range htop hcs hlower n p hm).2
  have hb : Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤
      Real.exp (Real.exp ((1 / 100 : ℝ) * L)) := by
    apply Real.exp_le_exp.mpr
    apply Real.exp_le_exp.mpr
    nlinarith only [hL]
  exact_mod_cast (hV.trans_le hb).trans_le hr

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FavorableBlockSelection.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem favorable_logarithmic_block (L : ℝ) (hL : 1000 ≤ L) (F : Finset ℕ)
    (hF : F ⊆ logLogPrimeBand L)
    (hmass : (3 / 20 : ℝ) * L < ∑ p ∈ F, (p : ℝ)⁻¹) :
    ∃ lo : ℝ, Real.exp ((1 / 20 : ℝ) * L) ≤ lo ∧
      lo ≤ Real.exp ((9 / 10 : ℝ) * L) ∧
      (1 / 20 : ℝ) * (10 * Real.exp ((1 / 100 : ℝ) * L)) <
        ∑ p ∈ F.filter (fun p : ℕ => lo ≤ Real.log (p : ℝ) ∧
          Real.log (p : ℝ) ≤ lo + 10 * Real.exp ((1 / 100 : ℝ) * L)), Real.log (p : ℝ) / p := by
  have hL0 : 0 ≤ L := by linarith
  have hw1 : 1 ≤ 10 * Real.exp ((1 / 100 : ℝ) * L) := by
    have he := Real.one_le_exp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100) hL0)
    linarith
  have ha : 10 * Real.exp ((1 / 100 : ℝ) * L) ≤ Real.exp ((1 / 20 : ℝ) * L) := by
    have hten : 10 ≤ Real.exp ((1 / 25 : ℝ) * L) := by
      linarith [Real.add_one_le_exp ((1 / 25 : ℝ) * L)]
    have hh := mul_le_mul_of_nonneg_right hten (Real.exp_nonneg ((1 / 100 : ℝ) * L))
    rw [← Real.exp_add] at hh
    convert hh using 1; ring_nf
  have hlogN : Real.log (⌊Real.exp ((9 / 10 : ℝ) * L)⌋₊ + 1 : ℕ) ≤ L := by
    have hb : 1 ≤ Real.exp ((9 / 10 : ℝ) * L) := Real.one_le_exp (by positivity)
    have htwo : 2 ≤ Real.exp ((1 / 10 : ℝ) * L) := by
      linarith [Real.add_one_le_exp ((1 / 10 : ℝ) * L)]
    have hh := mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg ((9 / 10 : ℝ) * L))
    rw [← Real.exp_add, show (9 / 10 : ℝ) * L + (1 / 10 : ℝ) * L = L by ring] at hh
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    have hf := Nat.floor_le (Real.exp_nonneg ((9 / 10 : ℝ) * L))
    push_cast
    linarith
  apply exists_logarithmic_heavy_interval F (Real.exp ((1 / 20 : ℝ) * L))
    (Real.exp ((9 / 10 : ℝ) * L)) (10 * Real.exp ((1 / 100 : ℝ) * L))
    (1 / 20) (by positivity) hw1 ha (by norm_num)
  · intro p hp
    exact ⟨(logLogPrimeBand_mem (hF hp)).2.1.le, (logLogPrimeBand_mem (hF hp)).2.2⟩
  · apply lt_trans _ hmass
    linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedCellTiers.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

theorem selected_centers_pairwise_separated
    {A B : Set ℕ} {N hi : ℕ} {a C L X J : ℝ} {D : Finset ℕ}
    {cs : List ℕ} {ws : List ℝ}
    (hcs : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L X hi D (w / 4) j) cs ws)
    (hw : ws.Pairwise (fun x y => y + J / 4 ≤ x))
    (hJ : 16 * (64 * tailDefectBudget a C X + 2) ≤ J) :
    cs.Pairwise (fun x y => y + 1 ≤ x) := by
  apply List.pairwise_iff_get.mpr
  intro i j hij
  have hi : (i : ℕ) < ws.length := by rw [← hcs.length_eq]; exact i.isLt
  have hj : (j : ℕ) < ws.length := by rw [← hcs.length_eq]; exact j.isLt
  have hci := hcs.get i.isLt hi
  have hcj := hcs.get j.isLt hj
  have ht := hw.rel_get_of_lt (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) hij
  have hs := compensation_cell_separation J (64 * tailDefectBudget a C X + 1)
    (ws.get ⟨i, hi⟩) (ws.get ⟨j, hj⟩) (cs.get i) (cs.get j)
    ht (by linarith) hci.1 (by simpa only [add_assoc] using hcj.2.1)
  exact_mod_cast hs

theorem selectedTailCellPrimes_disjoint_of_gap (A B : Set ℕ) (N hi : ℕ)
    (X : ℝ) (D : Finset ℕ) (i j : ℕ) (h : j + 1 ≤ i) :
    Disjoint (selectedTailCellPrimes A B N X hi D i)
      (selectedTailCellPrimes A B N X hi D j) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hi := mem_primeLogCellSet_iff.mp
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  have hj := mem_primeLogCellSet_iff.mp
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1).1
  have hcast : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
  linarith [hi.2.2.1, hj.2.2.2]

theorem selected_cells_pairwiseDisjoint (A B : Set ℕ) (N hi : ℕ)
    (X : ℝ) (D : Finset ℕ) (cs : List ℕ)
    (h : cs.Pairwise (fun x y => y + 1 ≤ x)) :
    Pairwise (fun i j : Fin cs.length =>
      Disjoint (selectedTailCellPrimes A B N X hi D (cs.get i))
        (selectedTailCellPrimes A B N X hi D (cs.get j))) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact selectedTailCellPrimes_disjoint_of_gap A B N hi X D _ _ (h.rel_get_of_lt hij)
  · exact (selectedTailCellPrimes_disjoint_of_gap A B N hi X D _ _
      (h.rel_get_of_lt hij)).symm

noncomputable def finitePrimeCellTier {k : ℕ} (Q : Fin k → Finset ℕ)
    (fallback : ℕ) (p : ℕ) : ℕ :=
  if h : ∃ i, p ∈ Q i then (Classical.choose h : Fin k) else fallback

theorem finitePrimeCellTier_of_mem {k : ℕ} (Q : Fin k → Finset ℕ)
    (hQ : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (fallback : ℕ) (i : Fin k) (p : ℕ) (hp : p ∈ Q i) :
    finitePrimeCellTier Q fallback p = i := by
  have hex : ∃ i, p ∈ Q i := ⟨i, hp⟩
  rw [finitePrimeCellTier, dite_eq_left hex]
  have he : Classical.choose hex = i := by
    by_contra hne
    exact (Finset.disjoint_left.mp (hQ hne)) (Classical.choose_spec hex) hp
  exact congrArg Fin.val he

theorem finitePrimeCellTier_outside {k : ℕ} (Q : Fin k → Finset ℕ)
    (fallback p : ℕ) (hp : ∀ i, p ∉ Q i) :
    finitePrimeCellTier Q fallback p = fallback := by
  rw [finitePrimeCellTier, dite_eq_right]
  rintro ⟨i, hi⟩
  exact hp i hi

theorem selected_top_compensation_gap
    {A B : Set ℕ} {N hi top j : ℕ} {a C L X J cb w : ℝ} {D : Finset ℕ}
    (htop : SelectedSmallTailCell A B N a C L X hi D ((J - 2 * cb) / 6) top)
    (hj : SelectedSmallTailCell A B N a C L X hi D (w / 4) j)
    (hcb : 0 ≤ cb) (hw : 3 * J / 4 ≤ w)
    (hJ : 48 * (64 * tailDefectBudget a C X + 2) ≤ J) : top + 1 ≤ j := by
  have ht := htop.2.1
  have hc := hj.1
  have he : (top : ℝ) + 1 ≤ j := by linarith
  exact_mod_cast he

theorem finitePrimeCellTier_rest {k : ℕ} (Q : Fin k → Finset ℕ) (R : Finset ℕ)
    (hR : ∀ i, Disjoint R (Q i)) (p : ℕ) (hp : p ∈ R) :
    finitePrimeCellTier Q k p = k := by
  apply finitePrimeCellTier_outside
  intro i hpi
  exact (Finset.disjoint_left.mp (hR i)) hp hpi

theorem exists_selected_prime_tiers (A B : Set ℕ) (N hi : ℕ) (X : ℝ)
    (D R : Finset ℕ) (cs : List ℕ)
    (hcs : cs.Pairwise (fun x y => y + 1 ≤ x))
    (hR : ∀ i : Fin cs.length,
      Disjoint R (selectedTailCellPrimes A B N X hi D (cs.get i))) :
    ∃ tier : ℕ → ℕ,
      (∀ i : Fin cs.length, ∀ p ∈ selectedTailCellPrimes A B N X hi D (cs.get i),
        tier p = i) ∧ (∀ p ∈ R, tier p = cs.length) := by
  let Q := fun i : Fin cs.length => selectedTailCellPrimes A B N X hi D (cs.get i)
  refine ⟨finitePrimeCellTier Q cs.length, ?_, ?_⟩
  · exact finitePrimeCellTier_of_mem Q (selected_cells_pairwiseDisjoint A B N hi X D cs hcs)
      cs.length
  · exact finitePrimeCellTier_rest Q R hR

theorem mem_drop_index {A : Type} (cs : List A) (n : ℕ) (c : A) (hc : c ∈ cs.drop n) :
    ∃ i : Fin cs.length, n ≤ i ∧ cs.get i = c := by
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
  have hij : n + j.val < cs.length := by
    have h := j.isLt
    simp only [List.length_drop] at h
    omega
  refine ⟨⟨n + j.val, hij⟩, by simp, ?_⟩
  simpa only [List.get_eq_getElem, List.getElem_drop, Nat.add_comm] using hj

theorem exists_scheduled_prime_tiers (A B : Set ℕ) (N hi : ℕ) (X : ℝ)
    (D Qb : Finset ℕ) (top : ℕ) (cs : List ℕ) (tier : ℕ → ℕ)
    (hcomp : ∀ i : Fin cs.length,
      ∀ p ∈ selectedTailCellPrimes A B N X hi D (cs.get i), tier p = i)
    (htop : ∀ p ∈ selectedTailCellPrimes A B N X hi D top, tier p = cs.length)
    (hbulk : ∀ p ∈ Qb, tier p = cs.length) (n m offset : ℕ) (hoffset : offset ≤ cs.length) :
    ∃ tierB : MovingRegularSlot n (scheduledSmallLength (cs.drop offset)) m → ℕ,
      (∀ i, offset ≤ tierB i) ∧
      (∀ i p, p ∈ scheduledRegularPrimeSets (selectedTailCellPrimes A B N X hi D)
        Qb top (cs.drop offset) n m i → tier p = tierB i) := by
  have hex (i : MovingRegularSlot n (scheduledSmallLength (cs.drop offset)) m) :
      ∃ b, offset ≤ b ∧ ∀ p,
        p ∈ scheduledRegularPrimeSets (selectedTailCellPrimes A B N X hi D)
          Qb top (cs.drop offset) n m i → tier p = b := by
    rcases i with ⟨u, i | i⟩
    · have hs : scheduledSmallCell top (cs.drop offset) i = top ∨
          scheduledSmallCell top (cs.drop offset) i ∈ cs.drop offset :=
        scheduledSmallCell_property (fun c => c = top ∨ c ∈ cs.drop offset) top
          (cs.drop offset) (Or.inl rfl) (fun c hc => Or.inr hc) i
      rcases hs with hs | hs
      · refine ⟨cs.length, hoffset, ?_⟩
        intro p hp
        change p ∈ selectedTailCellPrimes A B N X hi D
          (scheduledSmallCell top (cs.drop offset) i) at hp
        exact htop p (hs ▸ hp)
      · obtain ⟨j, hj, he⟩ := mem_drop_index cs offset _ hs
        refine ⟨j.val, hj, ?_⟩
        intro p hp
        apply hcomp j p
        change p ∈ selectedTailCellPrimes A B N X hi D
          (scheduledSmallCell top (cs.drop offset) i) at hp
        rwa [he]
    · exact ⟨cs.length, hoffset, hbulk⟩
  choose b hb ht using hex
  exact ⟨b, hb, ht⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedTierConstruction.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical

theorem eventual_selected_tier_budgets (k : ℕ) (hk : 0 < k)
    (a C BD Bz : ℝ) (hBD : 0 ≤ BD) (hBz : 0 ≤ Bz) :
    ∀ᶠ L : ℝ in atTop, ∀ X J : ℝ, 0 < X → X ≤ Real.exp L →
      16 * Real.exp ((1 / 100 : ℝ) * L) ≤ J →
      48 * (64 * tailDefectBudget a C X + 2) ≤ J ∧
        (2 : ℝ) ^ k * (movingCompensationGapRate k BD Bz * L) ≤ J / 4 := by
  let T := 48 * (64 * tailCellLinearRate a C + 2) +
    (2 : ℝ) ^ k * movingCompensationGapRate k BD Bz
  have hrate := movingCompensationGapRate_nonneg k hk BD Bz hBD hBz
  have hT : 0 ≤ T := by
    dsimp only [T]
    positivity [tailCellLinearRate_nonneg a C]
  filter_upwards [arithmetic_exponent_absorption 0 (1 / 100) 0 T 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hbudget hL
  intro X J hX hXL hJ
  simp only [pow_one, zero_mul, Real.exp_zero, mul_one, one_mul] at hbudget
  have hTL : T * L ≤ Real.exp ((1 / 100 : ℝ) * L) := by
    have hnonneg : 0 ≤ T * L := mul_nonneg hT (by linarith)
    linarith
  have hd := tailDefectBudget_linear a C L X hL hX hXL
  have hpow : 0 ≤ (2 : ℝ) ^ k * movingCompensationGapRate k BD Bz := by positivity
  have htail : 0 ≤ 48 * (64 * tailCellLinearRate a C + 2) := by
    positivity [tailCellLinearRate_nonneg a C]
  have hfirst : 48 * (64 * tailCellLinearRate a C + 2) * L ≤ T * L := by
    dsimp only [T]
    nlinarith only [mul_nonneg hpow (show 0 ≤ L by linarith)]
  have hsecond : (2 : ℝ) ^ k * (movingCompensationGapRate k BD Bz * L) ≤ T * L := by
    dsimp only [T]
    nlinarith only [mul_nonneg htail (show 0 ≤ L by linarith)]
  constructor
  · have hh : 48 * (64 * tailDefectBudget a C X + 2) ≤ T * L := by
      nlinarith only [hd, hL, hfirst]
    linarith only [hh, hTL, hJ, Real.exp_nonneg ((1 / 100 : ℝ) * L)]
  · linarith only [hsecond, hTL, hJ, Real.exp_nonneg ((1 / 100 : ℝ) * L)]

theorem selected_cells_prime_tiers
    {A B : Set ℕ} {N hi top : ℕ} {a C L X J cb BD Bz : ℝ} {D : Finset ℕ}
    {cs : List ℕ} (k : ℕ) (hk : 0 < k) (hL : 0 ≤ L)
    (hBD : 0 ≤ BD) (hBz : 0 ≤ Bz) (hcb : 0 ≤ cb)
    (hJ : 16 * Real.exp ((1 / 100 : ℝ) * L) ≤ J)
    (herror : 48 * (64 * tailDefectBudget a C X + 2) ≤ J)
    (hgap : (2 : ℝ) ^ k * (movingCompensationGapRate k BD Bz * L) ≤ J / 4)
    (htop : SelectedSmallTailCell A B N a C L X hi D ((J - 2 * cb) / 6) top)
    (hcs : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L X hi D (w / 4) j)
      cs (movingCompensationTargets J (movingCompensationGaps k BD Bz L))) :
    let Qb := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
      (Real.exp ((6 / 1000 : ℝ) * L)) \ D
    ∃ tier : ℕ → ℕ,
      (∀ n < cs.length, ∀ p ∈ completedCompensationSets A B N X hi D top cs n,
        tier p = n) ∧
      (∀ n m offset, offset ≤ cs.length →
        ∃ tierB : MovingRegularSlot n (scheduledSmallLength (cs.drop offset)) m → ℕ,
          (∀ i, offset ≤ tierB i) ∧
          (∀ i p, p ∈ scheduledRegularPrimeSets (selectedTailCellPrimes A B N X hi D)
            Qb top (cs.drop offset) n m i → tier p = tierB i)) := by
  intro Qb
  let ds := movingCompensationGaps k BD Bz L
  let ws := movingCompensationTargets J ds
  let E := movingCompensationGapRate k BD Bz * L
  have hJ0 : 0 ≤ J := (by positivity : 0 ≤ 16 * Real.exp ((1 / 100 : ℝ) * L)).trans hJ
  have hE0 : 0 ≤ E := mul_nonneg (movingCompensationGapRate_nonneg k hk BD Bz hBD hBz) hL
  have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hEJ : E ≤ J / 4 := by
    have h := mul_le_mul_of_nonneg_right hp hE0
    simpa only [one_mul] using h.trans hgap
  have hd : ∀ d ∈ ds, 0 ≤ d ∧ d ≤ E :=
    movingCompensationGaps_bounds k hk BD Bz L hBD hBz hL
  have hw := movingCompensationTargets_separated J E ds hJ0 hEJ hd
  have hlow (w : ℝ) (hw : w ∈ ws) : 3 * J / 4 ≤ w := by
    have h := (movingCompensationTargets_mem_bounds J E ds hJ0 hE0 hd w hw).1
    simp only [ds, movingCompensationGaps_length] at h
    linarith only [h, hgap]
  have hpair := selected_centers_pairwise_separated hcs hw (by linarith only [herror, hJ0])
  let R := selectedTailCellPrimes A B N X hi D top ∪ Qb
  have hR (i : Fin cs.length) :
      Disjoint R (selectedTailCellPrimes A B N X hi D (cs.get i)) := by
    have hi' : i.val < ws.length := by rw [← hcs.length_eq]; exact i.isLt
    have hc := hcs.get i.isLt hi'
    have hwi : ws.get ⟨i, hi'⟩ ∈ ws := List.get_mem _ _
    have hj := selected_top_compensation_gap htop hc hcb (hlow _ hwi) herror
    have htopdis := (selectedTailCellPrimes_disjoint_of_gap A B N hi X D _ _ hj).symm
    apply Finset.disjoint_left.mpr
    intro p hp hpi
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Finset.disjoint_left.mp htopdis) hp hpi
    · have hb := mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp hp).1
      have hiLog := mem_primeLogCellSet_iff.mp
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hpi).1).1
      have hsmall : Real.exp ((6 / 1000 : ℝ) * L) ≤ (cs.get i : ℝ) := by
        have he : Real.exp ((6 / 1000 : ℝ) * L) ≤ Real.exp ((1 / 100 : ℝ) * L) :=
          Real.exp_le_exp.mpr (by nlinarith only [hL])
        have hwlo := hlow _ hwi
        have hci := hc.1
        linarith only [he, hwlo, hci, hJ, Real.exp_nonneg ((1 / 100 : ℝ) * L)]
      linarith only [hb.2.2.2, hiLog.2.2.1, hsmall]
  obtain ⟨tier, htier, hrest⟩ := exists_selected_prime_tiers A B N hi X D R cs hpair hR
  refine ⟨tier, ?_, ?_⟩
  · intro n hn p hp
    have he := completedCompensationCell_used top cs n hn
    unfold completedCompensationSets at hp
    rw [he, list_headD_drop_get cs 0 n hn] at hp
    exact htier ⟨n, hn⟩ p hp
  · intro n m offset hoffset
    exact exists_scheduled_prime_tiers A B N hi X D Qb top cs tier htier
      (fun p hp => hrest p (Finset.mem_union_left _ hp))
      (fun p hp => hrest p (Finset.mem_union_right _ hp)) n m offset hoffset

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailSpectatorPool.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem EventuallyPrimeSumset.tail_spectator_pool
    (hBonami : PublishedBonamiBound) (P0 : PublishedProgressionInput)
    (H : PublishedRealZeroInput P0) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve) (hsize : PublishedSummandSizeBound)
    {C : ℝ} (hM : MertensEstimate C)
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (cutoff : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
      ∃ Q : Finset ℕ,
        Q ⊆ primeLogCellSet 1 0 (Real.exp ((4 / 10000 : ℝ) * L))
          (Real.exp ((6 / 10000 : ℝ) * L)) \ D ∧
        L / 320000 ≤ ∑ p ∈ Q, (p : ℝ)⁻¹ ∧
        ∀ p ∈ Q, cutoff ≤ p ∧ 3 ≤ p ∧
          (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
          residueDensity (tailDensityMask A N p) ≤ 2 / 3 ∧
          tailCharacterBias A N p ≤ ε / 2 ∧
          ∀ hp : p.Prime, @MixedFourierBound p ⟨hp⟩
            (@normalizedResidueTransform p ⟨hp.ne_zero⟩ (tailDensityMask A N p)) ε := by
  have hscale := tendsto_id.const_mul_atTop (show (0 : ℝ) < 1 / 10 by norm_num)
  have hmass := hscale.eventually (whole_shell_retained_linear_mass hM 10 (by norm_num))
  have hsupply := h.tail_spectator_supply hBonami P0 H hSiegel sieve hsize hM hA hB N hN
    (4 / 10000) (6 / 10000) ε (1 / 320000) (by norm_num) (by norm_num) hε (by norm_num)
  have hgrowth := Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show (0 : ℝ) < 4 / 10000 by norm_num)))
  filter_upwards [hmass, hsupply, hgrowth.eventually (eventually_ge_atTop (cutoff : ℝ))]
    with L hmass hsupply hlarge D hD
  simp only [id_eq, Function.comp_apply] at hmass hlarge
  let S := primeLogCellSet 1 0 (Real.exp ((4 / 10000 : ℝ) * L))
    (Real.exp ((6 / 10000 : ℝ) * L))
  let P := S \ D
  have hmassP : L / 160000 ≤ ∑ p ∈ P, (p : ℝ)⁻¹ := by
    have hh := hmass D (by convert hD using 1; congr 1; ring)
    rw [show (1 / 10 : ℝ) * L / 16000 = L / 160000 by ring,
      show (4 / 1000 : ℝ) * ((1 / 10) * L) = (4 / 10000) * L by ring,
      show (6 / 1000 : ℝ) * ((1 / 10) * L) = (6 / 10000) * L by ring] at hh
    exact hh
  have hPband : P ⊆ closedLogLogPrimeBand (4 / 10000) (6 / 10000) L := by
    intro p hp
    obtain ⟨hpp, _, hlo, hhi⟩ := mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp hp).1
    apply (mem_closedLogLogPrimeBand_iff _ _ _ _).mpr
    exact ⟨hpp, (Real.le_log_iff_exp_le (Real.log_pos (by exact_mod_cast hpp.one_lt))).mpr hlo.le,
      (Real.log_le_iff_le_exp (Real.log_pos (by exact_mod_cast hpp.one_lt))).mpr hhi⟩
  obtain ⟨Q, hQP, hmassQ, hgood⟩ := hsupply P hPband
  refine ⟨Q, hQP, by linarith only [hmassP, hmassQ], ?_⟩
  intro p hp
  obtain ⟨hpp, _, hlo, _⟩ := mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp (hQP hp)).1
  have hcutoff : (cutoff : ℝ) ≤ p := hlarge.trans
    ((Real.lt_log_iff_exp_lt (by exact_mod_cast hpp.pos)).mp hlo).le
  exact ⟨by exact_mod_cast hcutoff, hgood p hp⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailInitialBroadPriors.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem harmonic_prior_prime_bound (P Q : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a : ℝ) (ha : 0 < a) (hmass : a ≤ ∑ p ∈ Q, (p : ℝ)⁻¹) (p : P) :
    (p : ℝ) * primeSubsetPrior P Q p ≤ a⁻¹ := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (hP p p.property).ne_zero
  calc
    _ ≤ (p : ℝ) * ((∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * (p : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (primeSubsetPrior_atom P Q p) (Nat.cast_nonneg _)
    _ = (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ := by field_simp
    _ ≤ a⁻¹ := inv_anti₀ ha hmass


theorem EventuallyPrimeSumset.initial_broad_prior_centers
    (hBonami : PublishedBonamiBound) (P0 : PublishedProgressionInput)
    (H : PublishedRealZeroInput P0) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve) (hsize : PublishedSummandSizeBound)
    {C : ℝ} (hM : MertensEstimate C)
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (k cutoff : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ,
      Real.exp ((4 / 100 : ℝ) * L) ≤ Y → Y ≤ Real.exp L →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp Y →
      ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
      let Qb := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
        (Real.exp ((6 / 1000 : ℝ) * L)) \ D
      let m := spectatorBulkCount k L
      let good := fun p : ℕ => (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
        residueDensity (tailDensityMask A N p) ≤ 2 / 3
      ∃ Qd : Finset ℕ,
        Qd ⊆ primeLogCellSet 1 0 (Real.exp ((4 / 10000 : ℝ) * L))
          (Real.exp ((6 / 10000 : ℝ) * L)) \ D ∧
        L / 320000 ≤ ∑ p ∈ Qd, (p : ℝ)⁻¹ ∧
        (∀ p ∈ Qd, cutoff ≤ p ∧ good p ∧ tailCharacterBias A N p ≤ ε / 2) ∧
        ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → Qb ⊆ P → Qd ⊆ P →
          (∑ p : P, primeSubsetPrior P Qb p) = 1 ∧
          (∑ p : P, primeSubsetPrior P Qd p) = 1 ∧
          (∀ p : P, (p : ℝ) * primeSubsetPrior P Qb p ≤ (L / 320000)⁻¹ ∧
            (p : ℝ) * primeSubsetPrior P Qd p ≤ (L / 320000)⁻¹) ∧
          ∃ cb ∈ Finset.Icc (0 : ℤ) ⌈(m / 2 : ℕ) * Real.exp ((6 / 1000 : ℝ) * L)⌉₊,
          ∃ cd ∈ Finset.Icc (0 : ℤ) ⌈(m / 2 : ℕ) * Real.exp ((6 / 10000 : ℝ) * L)⌉₊,
            Real.exp (-(Real.log 2 + 2) * m) ≤
              ∑ x ∈ balancedTupleSet (m / 2) (fun _ (p : P) => good p),
                productPrior (fun _ => primeSubsetPrior P Qb) x *
                  initialLogSumWeight (fun p : P => (p : ℕ)) cb x ∧
            Real.exp (-(Real.log 2 + 2) * m) ≤
              ∑ x ∈ balancedTupleSet (m / 2) (fun _ (p : P) => good p),
                productPrior (fun _ => primeSubsetPrior P Qd) x *
                  initialLogSumWeight (fun p : P => (p : ℕ)) cd x := by
  classical
  obtain ⟨_a, _ha, hbalance⟩ := h.tail_broad_prior_balance hsize hA hB N hN C hM
  filter_upwards [hbalance,
    h.tail_spectator_pool hBonami P0 H hSiegel sieve hsize hM hA hB N hN cutoff ε hε,
    whole_shell_retained_linear_mass hM 1 (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hbalance hpool hmass hL
  intro Y hYlo hYhi hi hhi D hD Qb m good
  obtain ⟨Qd, hQd, hMd, hgood⟩ := hpool D hD
  have hMb : L / 16000 ≤ ∑ p ∈ Qb, (p : ℝ)⁻¹ :=
    hmass D (by simpa only [one_mul] using hD)
  have hsmall : L / 320000 ≤ ∑ p ∈ Qb, (p : ℝ)⁻¹ := by linarith only [hMb, hL]
  have hpos : 0 < L / 320000 := by positivity
  refine ⟨Qd, hQd, hMd, ?_, ?_⟩
  · intro p hp
    exact ⟨(hgood p hp).1, ⟨(hgood p hp).2.2.1, (hgood p hp).2.2.2.1⟩,
      (hgood p hp).2.2.2.2.1⟩
  · intro P hP hQbP hQdP
    have hbm := primeSubsetPrior_mass P Qb hQbP (hpos.trans_le hsmall).ne'
    have hdm := primeSubsetPrior_mass P Qd hQdP (hpos.trans_le hMd).ne'
    refine ⟨hbm, hdm, fun p => ⟨harmonic_prior_prime_bound P Qb hP _ hpos hsmall p,
      harmonic_prior_prime_bound P Qd hP _ hpos hMd p⟩, ?_⟩
    have hk4 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (show (2 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk) 4
      norm_num at hh
      exact hh
    have hscale : 4 ≤ (k : ℝ) ^ 4 * L := by nlinarith only [hk4, hL]
    have hLm : L ≤ (m : ℝ) := by
      have hh := spectatorBulkCount_half k L hscale
      change (k : ℝ) ^ 4 * L / 2 ≤ (m : ℝ) at hh
      nlinarith only [hh, hk4, hL]
    have hm : 1 ≤ m := by exact_mod_cast hL.trans hLm
    have hn : m / 2 ≤ m := Nat.div_le_self _ _
    have hlogb (i : Fin (m / 2)) (p : P) (hp : primeSubsetPrior P Qb p ≠ 0) :
        Real.log (p : ℝ) ≤ Real.exp ((6 / 1000 : ℝ) * L) :=
      (mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp (primeSubsetPrior_support P Qb p hp)).1).2.2.2
    have hlogd (i : Fin (m / 2)) (p : P) (hp : primeSubsetPrior P Qd p ≠ 0) :
        Real.log (p : ℝ) ≤ Real.exp ((6 / 10000 : ℝ) * L) :=
      (mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp
        (hQd (primeSubsetPrior_support P Qd p hp))).1).2.2.2
    have hb : (1 / 2 : ℝ) ≤ ∑ p : P, if good p then primeSubsetPrior P Qb p else 0 :=
      hbalance Y hYlo hYhi hi hhi D hD P hQbP
    have hd : (∑ p : P, if good p then primeSubsetPrior P Qd p else 0) = 1 := by
      calc
        _ = ∑ p : P, primeSubsetPrior P Qd p := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases hp : primeSubsetPrior P Qd p = 0
          · simp only [hp, ite_self]
          · have hg := hgood p (primeSubsetPrior_support P Qd p hp)
            have hg' : good p := ⟨hg.2.2.1, hg.2.2.2.1⟩
            simp only [ite_eq_left hg']
        _ = 1 := hdm
    obtain ⟨cb, hcb, hbmass⟩ := exists_supported_prime_log_sum_center P hP (m / 2) m
      ((6 / 1000 : ℝ) * L) (fun _ => primeSubsetPrior P Qb) (fun _ p => good p)
      hm hn (by linarith only [hLm, hL]) hlogb (fun _ => by
        convert hb using 1
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : good p <;> simp only [hp, ite_true, ite_false])
    obtain ⟨cd, hcd, hdmass⟩ := exists_supported_prime_log_sum_center P hP (m / 2) m
      ((6 / 10000 : ℝ) * L) (fun _ => primeSubsetPrior P Qd) (fun _ p => good p)
      hm hn (by linarith only [hLm, hL]) hlogd (fun _ => by
        convert ((show (1 / 2 : ℝ) ≤ 1 by norm_num).trans (le_of_eq hd.symm)) using 1
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : good p <;> simp only [hp, ite_true, ite_false])
    exact ⟨cb, hcb, cd, hcd, hbmass, hdmass⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstructedInitialNongiantPriors.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem EventuallyPrimeSumset.constructed_initial_nongiant_priors
    (hBonami : PublishedBonamiBound) (P0 : PublishedProgressionInput)
    (H : PublishedRealZeroInput P0) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve) (hsize : PublishedSummandSizeBound)
    {C : ℝ} (hM : MertensEstimate C)
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p)) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, 2 ≤ k →
      ∀ Bs BD Bz : ℝ, 0 ≤ Bs → 0 ≤ BD → 0 ≤ Bz →
      ∀ cutoff : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ,
      Real.exp ((4 / 100 : ℝ) * L) ≤ Y → Y ≤ Real.exp L →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp Y →
      ∀ lo G : ℝ,
      2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) ≤ Y →
      Y ≤ 2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) + 1 →
      lo - 2 ≤ G → G ≤ lo - 2 + 12 * Real.exp ((1 / 100 : ℝ) * L) →
      ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → initialRegularPrimeRange L ⊆ P →
      let Qb := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
        (Real.exp ((6 / 1000 : ℝ) * L)) \ D
      let m := spectatorBulkCount k L
      ∃ Qd : Finset ℕ, ∃ cb cd : ℤ, ∃ top : ℕ, ∃ centers : List ℕ,
        Qd ⊆ primeLogCellSet 1 0 (Real.exp ((4 / 10000 : ℝ) * L))
          (Real.exp ((6 / 10000 : ℝ) * L)) \ D ∧
        L / 320000 ≤ ∑ p ∈ Qd, (p : ℝ)⁻¹ ∧
        (∀ p ∈ Qd, cutoff ≤ p ∧
          ((1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
            residueDensity (tailDensityMask A N p) ≤ 2 / 3) ∧
          tailCharacterBias A N p ≤ ε / 2) ∧
        cb ∈ Finset.Icc (0 : ℤ) ⌈(m / 2 : ℕ) * Real.exp ((6 / 1000 : ℝ) * L)⌉₊ ∧
        cd ∈ Finset.Icc (0 : ℤ) ⌈(m / 2 : ℕ) * Real.exp ((6 / 10000 : ℝ) * L)⌉₊ ∧
        SelectedSmallTailCell A B N a C L Y hi D
          ((movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L) - 2 * cb) / 6) top ∧
        List.Forall₂ (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j)
          centers (movingCompensationTargets
            (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L))
            (movingCompensationGaps k BD Bz L)) ∧
        centers.length = k ∧
        |2 * (G + cb + cd + 3 * top + 2 * (centers.map (fun j : ℕ => (j : ℝ))).sum) -
          (Y + spectatorBaseGap Bs ((k : ℝ) ^ 4) m)| ≤
            (6 + 4 * k) * (64 * tailDefectBudget a C Y + 1) ∧
        (∑ p : P, primeSubsetPrior P Qb p) = 1 ∧
        (∑ p : P, primeSubsetPrior P Qd p) = 1 ∧
        (∀ p : P, (p : ℝ) * primeSubsetPrior P Qb p ≤ (L / 320000)⁻¹ ∧
          (p : ℝ) * primeSubsetPrior P Qd p ≤ (L / 320000)⁻¹) ∧
        let cells := initialSmallCellList top centers
        let μc := fun i : Fin cells.length => primeSubsetPrior P
          (selectedTailCellPrimes A B N Y hi D (cells.get i))
        Real.exp (-(2 * (Real.log 2 + 2)) * m) ≤
          ∑ x ∈ balancedTupleSet (m / 2 + (m / 2 + cells.length)) (fun _ (p : P) =>
            (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
              residueDensity (tailDensityMask A N p) ≤ 2 / 3),
            productPrior (Fin.append (fun _ : Fin (m / 2) => primeSubsetPrior P Qb)
              (Fin.append (fun _ : Fin (m / 2) => primeSubsetPrior P Qd) μc)) x *
                initialLogSumWeight (fun p : P => (p : ℕ)) cb
                  (fun i => x (i.castAdd (m / 2 + cells.length))) *
                initialLogSumWeight (fun p : P => (p : ℕ)) cd
                  (fun i => x ((i.castAdd cells.length).natAdd (m / 2))) := by
  classical
  obtain ⟨a, ha, hcells⟩ := h.selected_initial_cells_at P0 hsize hA hB N hN C hM.lower
  refine ⟨a, ha, ?_⟩
  intro k hk Bs BD Bz hBs hBD hBz cutoff ε hε
  filter_upwards [h.initial_broad_prior_centers hBonami P0 H hSiegel sieve hsize hM
    hA hB N hN k cutoff hk ε hε, hcells k hk Bs BD Bz hBs hBD hBz,
    eventually_ge_atTop (0 : ℝ)] with L hbroad hcells hL
  intro Y hYlo hYhi hi hhi lo G hYlo' hYhi' hGlo hGhi D hD P hP hsmallP Qb m
  obtain ⟨Qd, hQd, hmassd, hgood, hpriors⟩ := hbroad Y hYlo hYhi hi hhi D hD
  have hQbP : Qb ⊆ P := (initial_broad_cell_subset L _ _ hL (by norm_num) D).trans hsmallP
  have hQdP : Qd ⊆ P := hQd.trans ((initial_broad_cell_subset L _ _ hL (by norm_num) D).trans hsmallP)
  obtain ⟨hbmass, hdmass, hpoint, cb, hcb, cd, hcd, hb, hd⟩ :=
    hpriors P hP hQbP hQdP
  obtain ⟨top, centers, htop, hcenters, hlen, htotal⟩ :=
    hcells Y hYlo hYhi hi hhi lo G hYlo' hYhi' hGlo hGhi cb cd hcb hcd D hD
  refine ⟨Qd, cb, cd, top, centers, hQd, hmassd, hgood, hcb, hcd,
    htop, hcenters, hlen, htotal, hbmass, hdmass, hpoint, ?_⟩
  exact initial_selected_cells_balanced_mass htop hcenters P hsmallP (m / 2) (m / 2) m Qb Qd cb cd hb hd

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledFinalTemplate.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem scheduledRegularPrior_nil {A : Type} (cell : ℕ → A → ℝ)
    (bulk : A → ℝ) (top n m : ℕ) :
    scheduledRegularPrior cell bulk top [] n m =
      fun i => Sum.elim (fun _ => cell top) (fun _ => bulk) i.2 := rfl

theorem scheduledCellAmplitude_final {A : Type} [Fintype A]
    (value : A → ℕ) (outside : List ℕ) (μ : ℕ → A → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState A → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Pg : Finset ℕ) (ρ : Pg → ℝ)
    (cell : ℕ → A → ℝ) (bulk : A → ℝ) (top : ℕ) (cs : List ℕ) (k m : ℕ)
    (hlen : cs.length = k)
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (favorable : ℕ → Bool) :
    scheduledCellAmplitude value outside μ childBound pivotBound V F φ G Pg ρ
      cell bulk top cs k m greg ggiant favorable =
    movingTemplatePrimeAmplitude value outside μ childBound pivotBound V F φ G k 6 m Pg ρ
      (fun i => Sum.elim (fun _ => cell top) (fun _ => bulk) i.2) greg ggiant favorable := by
  have hdrop : cs.drop k = [] := by rw [← hlen, List.drop_length]
  unfold scheduledCellAmplitude
  rw [hdrop]
  rfl

theorem scheduled_final_length (top : ℕ) (cs : List ℕ) (k : ℕ) (hlen : cs.length = k) :
    6 + 4 * k = (initialSmallCellList top cs).length + (initialSmallCellList top cs).length := by
  simp only [initialSmallCellList_length, hlen]
  omega

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailCutoffHarmonicMass.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem MertensHarmonicEstimate.tail_cutoff_mass {C : ℝ} (hM : MertensHarmonicEstimate C)
    (Y L : ℝ) (hY : 1 ≤ Y) (hcut : 2 ≤ Real.exp (Y / 2) / Y ^ 5)
    (hYL : Y ≤ Real.exp L) :
    (∑ p ∈ Nat.primesLE (tailCollisionCutoff Y), (p : ℝ)⁻¹) ≤ L + C := by
  have hY0 : 0 < Y := by linarith
  have hQ2 : 2 ≤ tailCollisionCutoff Y := Nat.le_floor hcut
  have hQ0 : (0 : ℝ) < tailCollisionCutoff Y := by exact_mod_cast (show 0 < tailCollisionCutoff Y by omega)
  have hQ : (tailCollisionCutoff Y : ℝ) ≤ Real.exp Y := by
    apply (tailCollisionCutoff_bounds Y hY hcut).2.1.trans
    apply (div_le_self (Real.exp_nonneg _) (one_le_pow₀ hY)).trans
    exact Real.exp_le_exp.mpr (by linarith)
  have hlogQ : Real.log (tailCollisionCutoff Y : ℝ) ≤ Y :=
    (Real.log_le_iff_le_exp hQ0).mpr hQ
  have hlogQ0 : 0 < Real.log (tailCollisionCutoff Y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < tailCollisionCutoff Y by omega))
  have hlogY : Real.log Y ≤ L := (Real.log_le_iff_le_exp hY0).mpr hYL
  have hh := (abs_le.mp (hM _ hQ2)).2
  have hlogs := Real.log_le_log hlogQ0 hlogQ
  linarith

theorem MertensHarmonicEstimate.tail_cutoff_mass_linear {C : ℝ} (hM : MertensHarmonicEstimate C)
    (Y L : ℝ) (m : ℕ) (hY : 1 ≤ Y) (hcut : 2 ≤ Real.exp (Y / 2) / Y ^ 5)
    (hYL : Y ≤ Real.exp L) (hC : C ≤ L) (hm : L ≤ m) :
    (∑ p : Nat.primesLE (tailCollisionCutoff Y), (p : ℝ)⁻¹) ≤ 2 * m := by
  have hh := hM.tail_cutoff_mass Y L hY hcut hYL
  have he : (∑ p : Nat.primesLE (tailCollisionCutoff Y), (p : ℝ)⁻¹) =
      ∑ p ∈ Nat.primesLE (tailCollisionCutoff Y), (p : ℝ)⁻¹ := by
    exact Finset.sum_coe_sort (Nat.primesLE (tailCollisionCutoff Y)) (fun p : ℕ => (p : ℝ)⁻¹)
  rw [he]
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialSpectatorProduct.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem initialMovingCutoffWeight_spectator_product {A : Type*}
    (value : A → ℕ) (hvalue : ∀ x, 0 < value x)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → A)
    (y : MovingRegularSlot 0 (r + r) (b + b) → A)
    (hy : initialMovingCutoffWeight value b d r cb cd sl sr y ≠ 0) :
    |Real.log ((∏ i, value (Fin.append sl sr i) : ℕ) : ℝ) - 2 * cd| < 2 := by
  rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hvalue (Fin.append sl sr i)).ne')]
  exact (initialMovingCutoffWeight_live_sums value b d r cb cd sl sr y hy).2

theorem initialMovingOriginalLeaf_spectator_product {A I : Type*}
    (value : A → ℕ) (hvalue : ∀ x, 0 < value x)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → A) (fallback : A)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (x : MovingSlotState A) (s : ℤ)
    (hx : movingOriginalLeaf value q
      (initialMovingDataCutoff value b d r cb cd sl sr fallback) g Dq S ψ X lo hi x s ≠ 0) :
    |Real.log ((∏ i, value (Fin.append sl sr i) : ℕ) : ℝ) - 2 * cd| < 2 := by
  have hw := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hd : initialMovingDataCutoff value b d r cb cd sl sr fallback x.data s ≠ 0 := by
    intro hz
    apply hw
    simp only [movingWindowLeaf, movingDataLeaf, hz, ite_self]
  have hc : initialMovingCutoffWeight value b d r cb cd sl sr
      (initialRegularFromList b r fallback x.data.regularSlots) ≠ 0 := by
    intro hz
    apply hd
    simp only [initialMovingDataCutoff, hz, ite_self]
  exact initialMovingCutoffWeight_spectator_product value hvalue b d r cb cd sl sr _ hc


theorem initialTemplateAmplitude_spectator_product {A I : Type} [Fintype A]
    (value : A → ℕ) (hvalue : ∀ x, 0 < value x)
    (b d r a : ℕ) (cb cd : ℝ) (sl sr : Fin d → A) (fallback : A)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ) (μ : ℕ → A → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Pg : Finset ℕ) (ρ : Pg → ℝ)
    (ν : MovingRegularSlot 0 a (b + b) → A → ℝ)
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (fav : ℕ → Bool)
    (h : movingTemplatePrimeAmplitude value outside μ childBound pivotBound V
      (movingOriginalLeaf value q
        (initialMovingDataCutoff value b d r cb cd sl sr fallback) g Dq S ψ X lo hi)
      φ G 0 a (b + b) Pg ρ ν greg ggiant fav ≠ 0) :
    |Real.log ((∏ i, value (Fin.append sl sr i) : ℕ) : ℝ) - 2 * cd| < 2 := by
  obtain ⟨XL, _, hXL⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨XR, _, hXR⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hXL)
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hXR)
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hc := left_ne_zero_of_mul (right_ne_zero_of_mul hy)
  unfold movingTemplateCoefficient at hc
  have hf := movingFrequencyCoefficient_levelZero_support A value outside μ childBound
    pivotBound V _ φ G s.val _ _ XL XR hc
  exact initialMovingOriginalLeaf_spectator_product value hvalue b d r cb cd sl sr
    fallback q g Dq S ψ X lo hi _ _ hf

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledInitialWindow.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem eventual_selected_initial_energy_window (k : ℕ) (hk : 2 ≤ k)
    (Bs BD Bz R : ℝ) (hBs : 1 ≤ Bs) (hR : 0 ≤ R)
    (hlarge : 14 * (64 * R + 3) ≤ (k : ℝ) ^ 3) :
    ∀ᶠ L : ℝ in atTop, ∀ {A B : Set ℕ} {N hi top : ℕ}
      {a C Y G cb cd : ℝ} {D : Finset ℕ} {cs : List ℕ},
      tailDefectBudget a C Y ≤ R * L →
      SelectedSmallTailCell A B N a C L Y hi D
        ((movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L) - 2 * cb) / 6) top →
      List.Forall₂ (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j)
        cs (movingCompensationTargets
          (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L))
          (movingCompensationGaps k BD Bz L)) → cs.length = k →
      let m := (spectatorBulkCount k L : ℝ)
      let center := selectedInitialLogCenter G Y cb cd top cs
      let width : ℝ := 2 * ((initialSmallCellList top cs).length + 3)
      let Δ := center - width
      64 ≤ m / 4 ∧ 0 ≤ Δ ∧ Δ ≤ spectatorBaseGap (Bs + 1) ((k : ℝ) ^ 4) m ∧
      Real.exp Δ ≤ Real.exp (center + width) ∧
      Real.exp (center + width) - Real.exp Δ ≤
        Real.exp ((Bs + 1 + 8 * Real.log ((k : ℝ) ^ 4)) * m) ∧
      Y ≤ Y + center + width ∧
      ∀ T : ℕ → ℝ,
        (movingProductNaturalCutoff T (Y + center + width) Y (m / 4) 0 : ℝ) ≤
          Real.exp (Δ + Real.sqrt (4 * m)) := by
  have hk0 : 0 < k := by omega
  have hreserve := (spectatorBulkCount_tendsto k hk0).eventually
    (eventually_initial_product_reserve (4 * (((3 + 2 * k : ℕ) : ℝ) + 3)))
  filter_upwards [hreserve, eventually_ge_atTop (1 : ℝ)] with L hreserve hL
  intro A B N hi top a C Y G cb cd D cs hdef htop hcs hlen m center width Δ
  have hscale : 4 ≤ (k : ℝ) ^ 4 * L := by
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hkr 4
    norm_num at hk4
    nlinarith
  have hwin := selected_initial_window_rate k hk hL hR hdef hlarge hscale htop hcs hlen
  have hwidth : 0 ≤ width := by dsimp only [width]; positivity
  have hwidth2 : 2 * width ≤ Real.sqrt m := by
    have he : 2 * width = 4 * (((3 + 2 * k : ℕ) : ℝ) + 3) := by
      dsimp only [width]
      rw [initialSmallCellList_length, hlen]
      push_cast
      ring
    rw [he]
    exact hreserve.2
  have hlog : 0 ≤ Real.log ((k : ℝ) ^ 4) := by
    apply Real.log_nonneg
    exact one_le_pow₀ (by exact_mod_cast hk0)
  have hΔ : 0 ≤ Δ := by
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hbase : 0 ≤ (Bs - 1 + 8 * Real.log ((k : ℝ) ^ 4)) * m := by positivity
    exact hbase.trans hwin.1
  have hupper : center + width ≤ spectatorBaseGap (Bs + 1) ((k : ℝ) ^ 4) m := hwin.2
  refine ⟨hreserve.1, hΔ, ?_, Real.exp_le_exp.mpr (by dsimp only [Δ]; linarith), ?_, ?_, ?_⟩
  · dsimp only [Δ]
    linarith
  · have hh := Real.exp_le_exp.mpr hupper
    dsimp only [spectatorBaseGap] at hh
    linarith [Real.exp_pos Δ]
  · dsimp only [Δ] at hΔ
    linarith
  · intro T
    exact movingProductNaturalCutoff_zero_window T (Y + center + width) Y Δ m (2 * width)
      (by dsimp only [Δ]; linarith) hwidth2

end Ostmann

end OAI

end
