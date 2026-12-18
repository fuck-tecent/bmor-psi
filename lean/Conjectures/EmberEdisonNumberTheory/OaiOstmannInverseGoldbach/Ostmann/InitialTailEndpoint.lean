import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledInitialWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSelectedInitialEarlyDecay
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledAmplitudeAlphabet
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailMaskCollision
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MertensShortBlockMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialPrimeWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailPairDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailSieveParameters
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailSpectatorFamily.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators


structure TailSpectatorFamily (A : Set ℕ) (N k : ℕ) (L ε : ℝ)
    (cutoff : ℕ) (deleted : Finset ℕ) where
  prime : Fin (spectatorBulkCount k L) → ℕ
  injective : Function.Injective prime
  isPrime : ∀ i, (prime i).Prime
  ge_three : ∀ i, 3 ≤ prime i
  ge_cutoff : ∀ i, cutoff ≤ prime i
  avoids : ∀ i, prime i ∉ deleted
  lower : ∀ i, Real.exp (Real.exp ((4 / 10000 : ℝ) * L)) ≤ prime i
  upper : ∀ i, (prime i : ℝ) ≤ Real.exp (Real.exp ((6 / 10000 : ℝ) * L))
  balanced_lower : ∀ i, (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N (prime i))
  balanced_upper : ∀ i, residueDensity (tailDensityMask A N (prime i)) ≤ 2 / 3
  nonempty : ∀ i, (tailDensityMask A N (prime i)).Nonempty
  proper : ∀ i, (tailDensityMask A N (prime i)).card < prime i
  character_bound : ∀ i (χ : DirichletCharacter ℂ (prime i)), χ ≠ 1 →
    ∀ a : ZMod (prime i),
      ‖((tailDensityMask A N (prime i)).card : ℂ)⁻¹ *
        ∑ x ∈ tailDensityMask A N (prime i), χ⁻¹ (-a - x)‖ ≤ ε / 2
  mixed_bound : ∀ i,
    @MixedFourierBound (prime i) ⟨isPrime i⟩
      (@normalizedResidueTransform (prime i) ⟨(isPrime i).ne_zero⟩
        (tailDensityMask A N (prime i))) ε

theorem EventuallyPrimeSumset.tail_spectator_family
    (hBonami : PublishedBonamiBound) (P0 : PublishedProgressionInput)
    (H : PublishedRealZeroInput P0) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve) (hsize : PublishedSummandSizeBound)
    {C : ℝ} (hM : MertensEstimate C)
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (k cutoff : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
      Nonempty (TailSpectatorFamily A N k L ε cutoff D) := by
  filter_upwards [h.finite_tail_spectators hBonami P0 H hSiegel sieve hsize hM
    hA hB N hN k (max 3 cutoff) ε hε] with L hL D hD
  obtain ⟨p, hinj, hp⟩ := hL D hD
  have hprime (i) := (hp i).1
  have hthree (i) : 3 ≤ p i := (le_max_left _ _).trans (hp i).2.1
  have hne (i) : p i ≠ 2 := by have := hthree i; omega
  refine ⟨{
    prime := p
    injective := hinj
    isPrime := hprime
    ge_three := hthree
    ge_cutoff := fun i => (le_max_right _ _).trans (hp i).2.1
    avoids := fun i => (hp i).2.2.1
    lower := fun i => (hp i).2.2.2.1
    upper := fun i => (hp i).2.2.2.2.1
    balanced_lower := fun i => (hp i).2.2.2.2.2.1
    balanced_upper := fun i => (hp i).2.2.2.2.2.2.1
    nonempty := fun i => tailDensityMask_nonempty hA N (p i) (hprime i).pos
    proper := ?_
    character_bound := ?_
    mixed_bound := fun i => (hp i).2.2.2.2.2.2.2.2 (hprime i)
  }⟩
  · intro i
    let : NeZero (p i) := ⟨(hprime i).ne_zero⟩
    exact tailDensityMask_card_lt hB N (p i) (hprime i).pos (hN _ (hprime i))
  · intro i χ hχ a
    let : Fact (p i).Prime := ⟨hprime i⟩
    exact (tailDensityMask_reverse_character_mean_bound A N (p i) (hne i) χ hχ a).trans
      (hp i).2.2.2.2.2.2.2.1

theorem TailSpectatorFamily.comparison_upper {A : Set ℕ} {N k cutoff : ℕ}
    {L ε : ℝ} {D : Finset ℕ} (F : TailSpectatorFamily A N k L ε cutoff D)
    (hL : 0 ≤ L) (i) :
    (F.prime i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L)) :=
  (F.upper i).trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by nlinarith only [hL])))


theorem eventual_tail_spectator_moduli (n k : ℕ) (Aexp : ℝ) (hAexp : 0 ≤ Aexp) :
    ∀ᶠ L : ℝ in atTop, ∀ (A : Set ℕ) (N cutoff : ℕ) (ε : ℝ) (D : Finset ℕ)
      (F : TailSpectatorFamily A N k L ε cutoff D)
      (σ : Type) (T : Bool → MovingSlotData σ n) (bound : ℕ),
      (∀ b, (T b).Frequencies (· ≠ 0)) →
      (∀ b, (T b).Frequencies (fun s => s.natAbs ≤ bound)) →
      (bound : ℝ) ≤ Real.exp (Aexp * spectatorBulkCount k L) →
      let r := movingPairFrequencyModulus T
      let M := ∏ i, bulkResidueModuli r F.prime i
      0 < r ∧
      (∀ b, (T b).frequencyProduct ∣ movingPairFrequencyBase T) ∧
      movingPairFrequencyBase T ^ (n + 1) ∣ (r : ℤ) ∧
      Pairwise (fun i j => (bulkResidueModuli r F.prime i).Coprime
        (bulkResidueModuli r F.prime j)) ∧
      0 < M ∧ M ≤ bulkProgressionCutoff L ∧
      (∀ u : ℝ, Real.exp ((39 / 10000 : ℝ) * L) ≤ u → (M : ℝ) ≤ Real.exp u) := by
  filter_upwards [moving_pair_modulus_range n k Aexp (4 / 10000) hAexp (by norm_num),
    eventually_ge_atTop (0 : ℝ)] with L hL hL0 A N cutoff ε D F σ T bound hT hbound hexp
  exact hL σ T bound F.prime hT hbound hexp F.isPrime F.injective F.lower
    (F.comparison_upper hL0)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FrozenInitialSpectatorData.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

def frozenInitialSpectatorPrimes {P : Finset ℕ} {d : ℕ}
    (sl sr : Fin d → P) (i : Fin (d + d)) : ℕ := ((Fin.append sl sr i : P) : ℕ)

theorem frozenInitialSpectatorPrimes_injective {P : Finset ℕ} {d : ℕ}
    (sl sr : Fin d → P) (hinj : Function.Injective (Fin.append sl sr)) :
    Function.Injective (frozenInitialSpectatorPrimes sl sr) :=
  Subtype.val_injective.comp hinj

theorem frozenInitialSpectatorPrimes_mem {P Q : Finset ℕ} {d : ℕ}
    (sl sr : Fin d → P) (hl : ∀ i, (sl i : ℕ) ∈ Q) (hr : ∀ i, (sr i : ℕ) ∈ Q) :
    ∀ i, frozenInitialSpectatorPrimes sl sr i ∈ Q := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [frozenInitialSpectatorPrimes, Fin.append_left] using hl j
  · simpa only [frozenInitialSpectatorPrimes, Fin.append_right] using hr j

structure FrozenInitialSpectatorData (A : Set ℕ) (N : ℕ) {d : ℕ}
    (p : Fin (d + d) → ℕ) (L ε : ℝ) (cutoff : ℕ) (D : Finset ℕ) : Prop where
  injective : Function.Injective p
  prime : ∀ i, (p i).Prime
  ge_cutoff : ∀ i, cutoff ≤ p i
  avoids : ∀ i, p i ∉ D
  lower : ∀ i, Real.exp (Real.exp ((4 / 10000 : ℝ) * L)) ≤ p i
  upper : ∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((6 / 10000 : ℝ) * L))
  balanced_lower : ∀ i, (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N (p i))
  balanced_upper : ∀ i, residueDensity (tailDensityMask A N (p i)) ≤ 2 / 3
  nonempty : ∀ i, (tailDensityMask A N (p i)).Nonempty
  proper : ∀ i, (tailDensityMask A N (p i)).card < p i
  character_bound : ∀ i (χ : DirichletCharacter ℂ (p i)), χ ≠ 1 → ∀ a : ZMod (p i),
    ‖((tailDensityMask A N (p i)).card : ℂ)⁻¹ *
      ∑ x ∈ tailDensityMask A N (p i), χ⁻¹ (-a - x)‖ ≤ ε / 2

theorem frozen_initial_spectator_data {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    {P Q D : Finset ℕ} {d cutoff : ℕ} {L ε : ℝ} (hcutoff : 3 ≤ cutoff)
    (hQ : Q ⊆ primeLogCellSet 1 0 (Real.exp ((4 / 10000 : ℝ) * L))
      (Real.exp ((6 / 10000 : ℝ) * L)) \ D)
    (hgood : ∀ p ∈ Q, cutoff ≤ p ∧
      ((1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
        residueDensity (tailDensityMask A N p) ≤ 2 / 3) ∧ tailCharacterBias A N p ≤ ε / 2)
    (sl sr : Fin d → P) (hinj : Function.Injective (Fin.append sl sr))
    (hl : ∀ i, (sl i : ℕ) ∈ Q) (hr : ∀ i, (sr i : ℕ) ∈ Q) :
    FrozenInitialSpectatorData A N (frozenInitialSpectatorPrimes sl sr) L ε cutoff D := by
  let p := frozenInitialSpectatorPrimes sl sr
  have hmem := frozenInitialSpectatorPrimes_mem sl sr hl hr
  have hp (i) : (p i).Prime :=
    (mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp (hQ (hmem i))).1).1
  have hc (i) : cutoff ≤ p i := (hgood _ (hmem i)).1
  have hne (i) : p i ≠ 2 := by have := hcutoff.trans (hc i); omega
  refine ⟨frozenInitialSpectatorPrimes_injective sl sr hinj, hp, hc,
    fun i => (Finset.mem_sdiff.mp (hQ (hmem i))).2, ?_, ?_,
    fun i => (hgood _ (hmem i)).2.1.1, fun i => (hgood _ (hmem i)).2.1.2,
    fun i => tailDensityMask_nonempty hA N (p i) (hp i).pos, ?_, ?_⟩
  · intro i
    have hb := mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp (hQ (hmem i))).1
    exact ((Real.lt_log_iff_exp_lt (by exact_mod_cast (hp i).pos)).mp hb.2.2.1).le
  · intro i
    have hb := mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp (hQ (hmem i))).1
    exact (Real.log_le_iff_le_exp (by exact_mod_cast (hp i).pos)).mp hb.2.2.2
  · intro i
    let : NeZero (p i) := ⟨(hp i).ne_zero⟩
    exact tailDensityMask_card_lt hB N (p i) (hp i).pos (hN _ (hp i))
  · intro i χ hχ a
    let : Fact (p i).Prime := ⟨hp i⟩
    exact (tailDensityMask_reverse_character_mean_bound A N (p i) (hne i) χ hχ a).trans
      (hgood _ (hmem i)).2.2

theorem FrozenInitialSpectatorData.comparison_upper {A : Set ℕ} {N d cutoff : ℕ}
    {p : Fin (d + d) → ℕ} {L ε : ℝ} {D : Finset ℕ}
    (F : FrozenInitialSpectatorData A N p L ε cutoff D) (hL : 0 ≤ L) (i) :
    (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L)) :=
  (F.upper i).trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by nlinarith only [hL])))

theorem FrozenInitialSpectatorData.mono {A : Set ℕ} {N d cutoff cutoff' : ℕ}
    {p : Fin (d + d) → ℕ} {L ε ε' : ℝ} {D : Finset ℕ}
    (F : FrozenInitialSpectatorData A N p L ε cutoff D)
    (hε : ε ≤ ε') (hcutoff : cutoff' ≤ cutoff) :
    FrozenInitialSpectatorData A N p L ε' cutoff' D := by
  refine ⟨F.injective, F.prime, fun i => hcutoff.trans (F.ge_cutoff i),
    F.avoids, F.lower, F.upper, F.balanced_lower, F.balanced_upper,
    F.nonempty, F.proper, ?_⟩
  intro i χ hχ a
  exact (F.character_bound i χ hχ a).trans (by linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/CompleteTailGiantMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def tailGiantPhysical (A : Set ℕ) (N : ℕ) (F : Finset ℕ)
    (p : ℕ) [Fact p.Prime] : ZMod p → ℂ :=
  phaseGiantPhysical (if p ∈ F then normalizedResidueTransform (tailDensityMask A N p)
    else fun _ => 0)

noncomputable def tailGiantEndpointMean (A : Set ℕ) (N : ℕ) (F E : Finset ℕ)
    (p : ℕ) : ℝ :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    (E.card : ℝ)⁻¹ * ∑ a ∈ E, (tailGiantPhysical A N F p (a : ZMod p)).re
  else 0

theorem tailGiantEndpointMean_eq (A : Set ℕ) (N : ℕ) (F E : Finset ℕ)
    (p : ℕ) [Fact p.Prime] :
    tailGiantEndpointMean A N F E p =
      (E.card : ℝ)⁻¹ * ∑ a ∈ E, (tailGiantPhysical A N F p (a : ZMod p)).re := by
  simp only [tailGiantEndpointMean, dite_eq_left (Fact.out : p.Prime)]


theorem tail_giant_positive_cell {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hdisjoint : ∀ p ∈ P, Disjoint (tailResidues A N p) (negTailResidues B N p))
    (F E D : Finset ℕ) (hFP : F ⊆ P) (ν : ℕ → ℝ)
    (lo hi γ δ B₀ : ℝ) (hlo : 4 < lo)
    (hsub : ∀ n ∈ logBlockCenters lo hi, smoothGiantPrimeRange n ⊆ P)
    (hFlog : ∀ p ∈ F, lo ≤ Real.log p ∧ Real.log p ≤ hi)
    (hFbal : ∀ p ∈ F, ((tailSupport A N p).card : ℝ) ≤ 2 * p / 3)
    (hFγ : ∀ p (hp : p ∈ F), let _ : Fact p.Prime := ⟨hP p (hFP hp)⟩;
      γ ≤ (p : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (tailDensityMask A N p) b‖)
    (hE : ∀ p ∈ P, ∀ a ∈ E, a ∈ A ∧ N + p < a)
    (hbudget : (∑ p ∈ P, Real.log (p : ℝ) * tailCollisionDefect A N p E D
      (fun _ => (E.card : ℝ)⁻¹) ν) ≤ B₀)
    (hgap :
      δ * (∑ p ∈ P, (p : ℝ)⁻¹ * logCellFamilyWeight (logBlockCenters lo hi) p) +
        Real.sqrt (∑ p ∈ P, (p : ℝ)⁻¹ * logCellFamilyWeight (logBlockCenters lo hi) p) *
          Real.sqrt (B₀ / (lo - 4)) < (γ / 2) * ∑ p ∈ F, (p : ℝ)⁻¹) :
    ∃ n ∈ logBlockCenters lo hi,
      0 < smoothGiantMass (smoothGiantPrimeRange n) logCellProfile n ∧
      δ < ∑ p : smoothGiantPrimeRange n,
        smoothGiantPrior (smoothGiantPrimeRange n) logCellProfile n p *
          tailGiantEndpointMean A N F E p := by
  let : ∀ p : P, Fact (p : ℕ).Prime := fun p => ⟨hP p p.property⟩
  let C := logBlockCenters lo hi
  let w : P → ℝ := fun p => (p : ℝ)⁻¹ * logCellFamilyWeight C p
  let Fs : Finset P := Finset.univ.filter fun p => (p : ℕ) ∈ F
  have hw (p : P) : 0 ≤ w p := mul_nonneg (by positivity) (logCellFamilyWeight_nonneg _ _)
  have hFs (p : P) : p ∈ Fs ↔ (p : ℕ) ∈ F := by simp [Fs]
  have hmass : (∑ p : P, w p) = ∑ p ∈ P, (p : ℝ)⁻¹ * logCellFamilyWeight C p :=
    Finset.sum_coe_sort P (fun p : ℕ => (p : ℝ)⁻¹ * logCellFamilyWeight C p)
  have hFav : (∑ p ∈ Fs, w p) = ∑ p ∈ F, (p : ℝ)⁻¹ := by
    have he : P.filter (fun p => p ∈ F) = F := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hFP h, h⟩⟩
    calc
      (∑ p ∈ Fs, w p) = ∑ p ∈ P, if p ∈ F then (p : ℝ)⁻¹ * logCellFamilyWeight C p else 0 := by
        simp only [Fs, Finset.sum_filter]
        exact Finset.sum_coe_sort P (fun p : ℕ =>
          if p ∈ F then (p : ℝ)⁻¹ * logCellFamilyWeight C p else 0)
      _ = ∑ p ∈ F, (p : ℝ)⁻¹ * logCellFamilyWeight C p := by rw [← Finset.sum_filter, he]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [logBlockCenters_partition lo hi p (hFlog p hp).1 (hFlog p hp).2, mul_one]
  have hb := tailDensityMask_weighted_collision hA hB N P hP hdisjoint E D
    (fun _ => (E.card : ℝ)⁻¹) ν w (lo - 4) B₀ (by linarith)
    (logBlock_family_collision_weight P hP lo hi hlo) hbudget
  have he := favorablePhase_empirical_mean_lower (fun p : P => (p : ℕ))
    (fun p => tailDensityMask A N p) Fs
    (fun p => zmodResidueMass E (fun _ => (E.card : ℝ)⁻¹) p)
    w hw γ (B₀ / (lo - 4))
    (fun p _ => (Finset.image_nonempty.mpr (tailSupport_nonempty hA N p (hP p p.property).pos)))
    (fun p hp => by
      rw [tailDensityMask_card]
      have hh := hFbal p ((hFs p).mp hp)
      have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (hP p p.property).pos
      exact_mod_cast (show ((tailSupport A N p).card : ℝ) < p by linarith))
    (fun p hp => tailDensityMask_density A N p (hP p p.property).pos (hFbal p ((hFs p).mp hp)))
    (fun p hp => hFγ p ((hFs p).mp hp)) hb
  have hphysical (p : P) : favorablePhaseTransform (fun p : P => (p : ℕ))
      (fun p => tailDensityMask A N p) Fs p =
        (if (p : ℕ) ∈ F then normalizedResidueTransform (tailDensityMask A N p) else fun _ => 0) := by
    simp only [favorablePhaseTransform, hFs]
  have heq (p : P) :
      (∑ x ∈ tailDensityMask A N p, zmodResidueMass E (fun _ => (E.card : ℝ)⁻¹) p x *
        (phaseGiantPhysical (favorablePhaseTransform (fun p : P => (p : ℕ))
          (fun p => tailDensityMask A N p) Fs p) x).re) =
      tailGiantEndpointMean A N F E p := by
    rw [hphysical, tailDensityMask_empirical_mean A N p (hP p p.property).pos E
      (fun _ => (E.card : ℝ)⁻¹) _ (hE p p.property)]
    rw [tailGiantEndpointMean_eq, Finset.mul_sum]
    rfl
  simp_rw [heq] at he
  rw [hmass, hFav] at he
  have htotal : (∑ p : P, w p * tailGiantEndpointMean A N F E p) =
      ∑ p ∈ P, (p : ℝ)⁻¹ * logCellFamilyWeight C p * tailGiantEndpointMean A N F E p :=
    Finset.sum_coe_sort P (fun p : ℕ =>
      (p : ℝ)⁻¹ * logCellFamilyWeight C p * tailGiantEndpointMean A N F E p)
  rw [htotal] at he
  apply complete_smoothGiantPrior_exists_positive_mean P hP C hsub
    (tailGiantEndpointMean A N F E) δ
  dsimp only [C] at he ⊢
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailGiantBlockSelection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem tail_giant_of_favorable_block {A B : Set ℕ}
    (hA : A.Infinite) (hB : B.Infinite) (N : ℕ)
    (F E D : Finset ℕ) (ν : ℕ → ℝ) (lo h γ c B₀ C : ℝ)
    (hM : MertensEstimate C) (hlo : 5 ≤ lo) (hh : 0 < h)
    (hγ : 0 < γ) (hc : 0 < c) (hB0 : 0 ≤ B₀)
    (hwidth : 8 + Real.log 2 + 2 * C ≤ h)
    (hupper : lo + h ≤ 2 * (lo - 4))
    (hdisjoint : ∀ p ∈ smoothGiantPrimeRange (lo + h + 2),
      Disjoint (tailResidues A N p) (negTailResidues B N p))
    (hF : ∀ p ∈ F, p.Prime ∧ lo ≤ Real.log p ∧ Real.log p ≤ lo + h)
    (hFbal : ∀ p ∈ F, ((tailSupport A N p).card : ℝ) ≤ 2 * p / 3)
    (hFγ : ∀ p (hp : p ∈ F), let _ : Fact p.Prime := ⟨(hF p hp).1⟩;
      γ ≤ (p : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (tailDensityMask A N p) b‖)
    (hE : ∀ p ∈ smoothGiantPrimeRange (lo + h + 2), ∀ a ∈ E, a ∈ A ∧ N + p < a)
    (hbudget : (∑ p ∈ smoothGiantPrimeRange (lo + h + 2),
      Real.log (p : ℝ) * tailCollisionDefect A N p E D
        (fun _ => (E.card : ℝ)⁻¹) ν) ≤ B₀)
    (hFmass : c * h ≤ ∑ p ∈ F, Real.log (p : ℝ) / p)
    (hsmall : B₀ ≤ γ ^ 2 * c ^ 2 * h / 512) :
    ∃ G : ℤ, lo - 2 ≤ G ∧ (G : ℝ) ≤ lo + h + 2 ∧
      0 < smoothGiantMass (smoothGiantPrimeRange G) logCellProfile G ∧
      γ * c / 32 < ∑ p : smoothGiantPrimeRange G,
        smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G p *
          tailGiantEndpointMean A N F E p := by
  let P := smoothGiantPrimeRange (lo + h + 2)
  have hFP : F ⊆ P := by
    intro p hp
    obtain ⟨hpp, _, hpu⟩ := hF p hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hpp.pos, ?_⟩, hpp⟩
    have hlog : Real.log (p : ℝ) ≤ lo + h + 2 + 1 := by linarith
    have he : (p : ℝ) ≤ Real.exp (lo + h + 2 + 1) :=
      (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hpp.pos)).mp hlog
    exact_mod_cast he.trans (Nat.le_ceil _)
  obtain ⟨G, hGC, hmass, hmean⟩ := tail_giant_positive_cell hA hB N P
    (smoothGiantPrimeRange_prime _) hdisjoint F E D hFP ν lo (lo + h) γ (γ * c / 32) B₀
    (by linarith) (logBlockCenters_full_cells lo (lo + h))
    (fun p hp => (hF p hp).2) hFbal hFγ hE hbudget
    (logBlock_giant_mean_gap hM P F (smoothGiantPrimeRange_prime _) lo h γ c B₀
      hlo hh hγ hc hB0 hwidth hupper (fun p hp => (hF p hp).2.2) hFmass hsmall)
  obtain ⟨hGlo, hGhi⟩ := logBlockCenters_bounds lo (lo + h) hGC
  exact ⟨G, hGlo, hGhi, hmass, hmean⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/EventualTailGiant.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators


theorem EventuallyPrimeSumset.eventual_giant_from_favorable_blocks
    (P0 : PublishedProgressionInput) (hsize : PublishedSummandSizeBound)
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (C γ c : ℝ) (hM : MertensEstimate C) (hγ : 0 < γ) (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℝ in atTop,
      ∀ X : ℝ, Real.exp ((4 / 100 : ℝ) * L) ≤ X → X ≤ Real.exp L →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp X →
      ∀ lo : ℝ, Real.exp ((5 / 100 : ℝ) * L) ≤ lo → lo ≤ Real.exp ((9 / 10 : ℝ) * L) →
      ⌈Real.exp (lo + 10 * Real.exp ((1 / 100 : ℝ) * L) + 3)⌉₊ ≤ tailCollisionCutoff X →
      ∀ (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime ∧ lo ≤ Real.log p ∧
        Real.log p ≤ lo + 10 * Real.exp ((1 / 100 : ℝ) * L)),
      (∀ p ∈ F, ((tailSupport A N p).card : ℝ) ≤ 2 * p / 3) →
      (∀ p (hp : p ∈ F), let _ : Fact p.Prime := ⟨(hF p hp).1⟩;
        γ ≤ (p : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (tailDensityMask A N p) b‖) →
      c * (10 * Real.exp ((1 / 100 : ℝ) * L)) ≤ ∑ p ∈ F, Real.log (p : ℝ) / p →
      ∃ G : ℤ, lo - 2 ≤ G ∧ (G : ℝ) ≤ (lo - 2) + 12 * Real.exp ((1 / 100 : ℝ) * L) ∧
        Real.exp (-(91 / 100 : ℝ) * L) ≤ smoothGiantMass (smoothGiantPrimeRange G) logCellProfile G ∧
        smoothGiantLogNormalizer (smoothGiantPrimeRange G) logCellProfile G ≤ (91 / 100 : ℝ) * L ∧
        γ * c / 32 < ∑ p : smoothGiantPrimeRange G,
          smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G p *
            tailGiantEndpointMean A N F (summandTail A (summandTailCutoff X) hi) p := by
  obtain ⟨a, ha, hlarge⟩ := exists_large_summand_tails hsize hA hB h
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hlarge
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (eventual_tailCollisionCutoff N)
  have ht : Tendsto (fun L : ℝ => Real.exp ((4 / 100 : ℝ) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  refine ⟨a, ha, ?_⟩
  filter_upwards [eventual_giant_block_scales a C γ c hγ hc, P0.giant_normalizer_sharp,
    ht.eventually (eventually_ge_atTop (max X₀ X₁))] with L hscale hnorm hlargeX
  intro X hXlo hXhi hi hhi lo hlo hhiLo hcut F hF hFbal hFγ hFmass
  have hX : 0 < X := (Real.exp_pos _).trans_le hXlo
  have hcuts := hX₁ X ((le_max_right _ _).trans (hlargeX.trans hXlo))
  obtain ⟨hsA, hsB, _, _, _⟩ := hX₀ X ((le_max_left _ _).trans (hlargeX.trans hXlo)) hi hhi
  let width := 10 * Real.exp ((1 / 100 : ℝ) * L)
  let P := smoothGiantPrimeRange (lo + width + 2)
  let E := summandTail A (summandTailCutoff X) hi
  let D := summandTail B (summandTailCutoff X) hi
  have hPprime : ∀ p ∈ P, p.Prime := smoothGiantPrimeRange_prime _
  have hPsub : P ⊆ Nat.primesLE (tailCollisionCutoff X) := by
    intro p hp
    have hpU := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have heq : lo + width + 2 + 1 = lo + width + 3 := by ring
    rw [heq] at hpU
    exact Nat.mem_primesLE.mpr ⟨hpU.trans hcut, hPprime p hp⟩
  have hbudgetAll := uniform_tail_collision_bound hA hB N (summandTailCutoff X) hi a X C
    ha hcuts.1 hcuts.2.1 hhi hcuts.2.2 (fun p hp => hN p (Nat.prime_of_mem_primesLE hp))
    (by simpa only [positiveSummandTail_card] using hsA)
    (by simpa only [negativeSummandTail_card] using hsB) hM.lower
  have hnon (p : ℕ) (hp : p ∈ Nat.primesLE (tailCollisionCutoff X)) :
      0 ≤ Real.log (p : ℝ) * tailCollisionDefect A N p E D
        (fun _ => (E.card : ℝ)⁻¹) (fun _ => (D.card : ℝ)⁻¹) := by
    apply mul_nonneg (Real.log_natCast_nonneg p)
    apply collisionDefect_nonneg
    · exact tailSupport_nonempty hA N p (Nat.prime_of_mem_primesLE hp).pos
    · exact tailSupport_complement_nonempty hB (Nat.prime_of_mem_primesLE hp).pos
        (hN p (Nat.prime_of_mem_primesLE hp))
    · exact (tailSupport_card_add_complement A N p).le
  have hbudget : (∑ p ∈ P, Real.log (p : ℝ) * tailCollisionDefect A N p E D
      (fun _ => (E.card : ℝ)⁻¹) (fun _ => (D.card : ℝ)⁻¹)) ≤ tailDefectBudget a C X := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun p hp _ => hnon p hp)).trans
    simpa only [tailDefectBudget, E, D, one_div] using hbudgetAll
  have hB0 : 0 ≤ tailDefectBudget a C X :=
    (Finset.sum_nonneg fun p hp => hnon p (hPsub hp)).trans hbudget
  obtain ⟨hlo5, hwidth, hupper, hsmall, hgeometry⟩ := hscale lo X hlo hhiLo hX hXhi
  obtain ⟨G, hGlo, hGhi, _, hmean⟩ := tail_giant_of_favorable_block hA hB N F E D
    (fun _ => (D.card : ℝ)⁻¹) lo width γ c (tailDefectBudget a C X) C hM hlo5
    (by dsimp [width]; positivity) hγ hc hB0 hwidth hupper
    (fun p hp => hN p (hPprime p hp)) hF hFbal hFγ
    (fun p hp x hx => by
      obtain ⟨hxA, hxlo, _⟩ := (mem_summandTail A _ _ x).mp hx
      refine ⟨hxA, ?_⟩
      have hple := Nat.le_of_mem_primesLE (hPsub hp)
      omega) hbudget hFmass hsmall
  obtain ⟨hGreserve, hG2, hGlower, hGupper⟩ := hgeometry G hGlo hGhi
  obtain ⟨hmass, hcg⟩ := hnorm G hG2 hGlower hGupper
  exact ⟨G, hGlo, hGreserve, hmass, hcg, hmean⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledPageDeletions.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

noncomputable def pageDeletionPrimes (z : Option PrimitiveRealZero) (cutoff : ℕ) : Finset ℕ :=
  match z with
  | none => ∅
  | some z => (deletedConductorPrime z.modulus cutoff).toFinset

theorem pageDeletionPrimes_card (z : Option PrimitiveRealZero) (cutoff : ℕ) :
    (pageDeletionPrimes z cutoff).card ≤ 1 := by
  cases z with
  | none => simp [pageDeletionPrimes]
  | some z =>
    unfold pageDeletionPrimes
    cases h : deletedConductorPrime z.modulus cutoff <;> simp [h]

noncomputable def scheduledPageDeletions (P : PublishedProgressionInput) (L : ℝ)
    (cutoff : ℕ) : Finset ℕ :=
  pageDeletionPrimes (selectedPageZero P (giantProgressionCutoff L)) cutoff ∪
    pageDeletionPrimes (selectedPageZero P (bulkProgressionCutoff L)) cutoff

theorem scheduledPageDeletions_card (P : PublishedProgressionInput) (L : ℝ) (cutoff : ℕ) :
    (scheduledPageDeletions P L cutoff).card ≤ 2 := by
  exact (Finset.card_union_le _ _).trans (by
    have h₁ := pageDeletionPrimes_card (selectedPageZero P (giantProgressionCutoff L)) cutoff
    have h₂ := pageDeletionPrimes_card (selectedPageZero P (bulkProgressionCutoff L)) cutoff
    omega)

theorem scheduledPageDeletions_giant (P : PublishedProgressionInput) (L : ℝ) (cutoff : ℕ)
    (z : PrimitiveRealZero) (hz : selectedPageZero P (giantProgressionCutoff L) = some z)
    (p : ℕ) (hp : deletedConductorPrime z.modulus cutoff = some p) :
    p ∈ scheduledPageDeletions P L cutoff := by
  apply Finset.mem_union_left
  simp [pageDeletionPrimes, hz, hp]

theorem scheduledPageDeletions_bulk (P : PublishedProgressionInput) (L : ℝ) (cutoff : ℕ)
    (z : PrimitiveRealZero) (hz : selectedPageZero P (bulkProgressionCutoff L) = some z)
    (p : ℕ) (hp : deletedConductorPrime z.modulus cutoff = some p) :
    p ∈ scheduledPageDeletions P L cutoff := by
  apply Finset.mem_union_right
  simp [pageDeletionPrimes, hz, hp]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledPageAvoidance.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

theorem selectedTailCellPrimes_avoids (A B : Set ℕ) (N hi : ℕ) (Y : ℝ)
    (D : Finset ℕ) (j p : ℕ) (hp : p ∈ D) :
    p ∉ selectedTailCellPrimes A B N Y hi D j := by
  intro h
  exact (Finset.mem_sdiff.mp h).2 hp

theorem completedCompensationSets_avoids (A B : Set ℕ) (N hi : ℕ) (Y : ℝ)
    (D : Finset ℕ) (top : ℕ) (cs : List ℕ) (p : ℕ) (hp : p ∈ D) (n : ℕ) :
    p ∉ completedCompensationSets A B N Y hi D top cs n :=
  selectedTailCellPrimes_avoids A B N hi Y D _ p hp

theorem scheduledRegularPrimeSets_avoids (A B : Set ℕ) (N hi : ℕ) (Y : ℝ)
    (D bulk : Finset ℕ) (hbulk : Disjoint bulk D) (top : ℕ) (cs : List ℕ)
    (n m p : ℕ) (hp : p ∈ D) (i : MovingRegularSlot n (scheduledSmallLength cs) m) :
    p ∉ scheduledRegularPrimeSets (selectedTailCellPrimes A B N Y hi D) bulk top cs n m i := by
  rcases i with ⟨u, i | i⟩
  · exact selectedTailCellPrimes_avoids A B N hi Y D _ p hp
  · exact fun h => Finset.disjoint_left.mp hbulk h hp

theorem selected_schedule_avoids_giant_page
    (P : PublishedProgressionInput) (A B : Set ℕ) (N hi : ℕ) (Y L : ℝ)
    (cutoff top : ℕ) (cs : List ℕ) (bulk : Finset ℕ)
    (hbulk : Disjoint bulk (scheduledPageDeletions P L cutoff))
    (z : PrimitiveRealZero) (hz : selectedPageZero P (giantProgressionCutoff L) = some z)
    (p : ℕ) (hp : deletedConductorPrime z.modulus cutoff = some p) :
    (∀ n, p ∉ completedCompensationSets A B N Y hi
      (scheduledPageDeletions P L cutoff) top cs n) ∧
    (∀ n m offset i, p ∉ scheduledRegularPrimeSets
      (selectedTailCellPrimes A B N Y hi (scheduledPageDeletions P L cutoff))
      bulk top (cs.drop offset) n m i) := by
  have hd := scheduledPageDeletions_giant P L cutoff z hz p hp
  exact ⟨completedCompensationSets_avoids A B N hi Y _ top cs p hd,
    fun n m offset i => scheduledRegularPrimeSets_avoids A B N hi Y _ bulk
      hbulk top (cs.drop offset) n m p hd i⟩

theorem FrozenInitialSpectatorData.avoids_giant_page
    {P : PublishedProgressionInput} {A : Set ℕ} {N d cutoff c₀ : ℕ}
    {p : Fin (d + d) → ℕ} {L ε : ℝ}
    (F : FrozenInitialSpectatorData A N p L ε c₀ (scheduledPageDeletions P L cutoff))
    (z : PrimitiveRealZero) (hz : selectedPageZero P (giantProgressionCutoff L) = some z)
    (q : ℕ) (hq : deletedConductorPrime z.modulus cutoff = some q) (i) : p i ≠ q := by
  intro h
  exact F.avoids i (h ▸ scheduledPageDeletions_giant P L cutoff z hz q hq)

theorem FrozenInitialSpectatorData.avoids_bulk_page
    {P : PublishedProgressionInput} {A : Set ℕ} {N d cutoff c₀ : ℕ}
    {p : Fin (d + d) → ℕ} {L ε : ℝ}
    (F : FrozenInitialSpectatorData A N p L ε c₀ (scheduledPageDeletions P L cutoff))
    (z : PrimitiveRealZero) (hz : selectedPageZero P (bulkProgressionCutoff L) = some z)
    (q : ℕ) (hq : deletedConductorPrime z.modulus cutoff = some q) (i) : p i ≠ q := by
  intro h
  exact F.avoids i (h ▸ scheduledPageDeletions_bulk P L cutoff z hz q hq)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedSchedulePrimeData.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem initialRegularPrimeRange_upper (L : ℝ) (p : ℕ)
    (hp : p ∈ initialRegularPrimeRange L) :
    (p : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L)) := by
  have h := (Nat.mem_primesLE.mp hp).1
  have h' : (p : ℝ) ≤ ⌊Real.exp (Real.exp ((11 / 1000 : ℝ) * L))⌋₊ := by
    exact_mod_cast h
  exact h'.trans (Nat.floor_le (Real.exp_nonneg _))

theorem selected_regular_alphabet_nonempty
    {A B : Set ℕ} {N hi top : ℕ} {a C L Y target : ℝ} {D : Finset ℕ}
    (htop : SelectedSmallTailCell A B N a C L Y hi D target top) :
    (initialRegularPrimeRange L).Nonempty := by
  have hmass := htop.2.2.2.2.1
  have hne : (selectedTailCellPrimes A B N Y hi D top).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [he, Finset.sum_empty, lt_self_iff_false] at hmass
  exact hne.mono htop.subset_initialRegularPrimeRange

theorem selected_bulk_prime_range (L : ℝ) (hL : 0 ≤ L) (D : Finset ℕ) :
    let Qb := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
      (Real.exp ((6 / 1000 : ℝ) * L)) \ D
    Qb ⊆ initialRegularPrimeRange L ∧
      ∀ p ∈ Qb, Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (p : ℝ) := by
  intro Qb
  refine ⟨initial_broad_cell_subset L (4 / 1000) (6 / 1000) hL (by norm_num) D, ?_⟩
  intro p hp
  obtain ⟨hprime, _, hlo, _⟩ := mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp hp).1
  have hl : Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤
      Real.exp (Real.exp ((4 / 1000 : ℝ) * L)) :=
    Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by nlinarith only [hL]))
  exact hl.trans ((Real.lt_log_iff_exp_lt (by exact_mod_cast hprime.pos)).mp hlo).le

theorem eventual_selected_bulk_mass {C : ℝ} (hM : MertensEstimate C) :
    ∀ᶠ L : ℝ in atTop, ∀ D : Finset ℕ, D.card ≤ 2 →
      1 / Real.exp (2 * L) ≤
        ∑ p ∈ primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
          (Real.exp ((6 / 1000 : ℝ) * L)) \ D, (p : ℝ)⁻¹ := by
  filter_upwards [whole_shell_retained_linear_mass hM 1 (by norm_num),
    eventually_ge_atTop (16000 : ℝ)] with L hmass hL D hD
  have hcard : (D.card : ℝ) ≤ Real.exp (1 * L) := by
    rw [one_mul]
    have hd : (D.card : ℝ) ≤ 2 := by exact_mod_cast hD
    have he := Real.add_one_le_exp L
    nlinarith only [hd, he, hL]
  apply le_trans _ (hmass D hcard)
  have he : Real.exp (-(2 * L)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [one_div, ← Real.exp_neg]
  linarith

theorem selected_schedule_prime_data
    {A B : Set ℕ} {N hi top : ℕ} {a C L Y target : ℝ} {D Qb : Finset ℕ}
    {cs : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L Y hi D target top)
    (hcs : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j) cs targets)
    (hL : 0 ≤ L)
    (hlower : ∀ j ∈ initialSmallCellList top cs, Real.exp ((1 / 100 : ℝ) * L) ≤ (j : ℝ))
    (hbulk : Qb ⊆ initialRegularPrimeRange L)
    (hbulklower : ∀ p ∈ Qb, Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (p : ℝ))
    (hbulkmass : 1 / Real.exp (2 * L) ≤ ∑ p ∈ Qb, (p : ℝ)⁻¹) :
    (∀ j, completedCompensationSets A B N Y hi D top cs j ⊆ initialRegularPrimeRange L ∧
      1 / Real.exp (2 * L) ≤ ∑ p ∈ completedCompensationSets A B N Y hi D top cs j, (p : ℝ)⁻¹) ∧
    (∀ j p, p ∈ completedCompensationSets A B N Y hi D top cs j →
      Real.exp (Real.exp ((1 / 100 : ℝ) * L)) ≤ (p : ℝ)) ∧
    (∀ n m offset (i : MovingRegularSlot n (scheduledSmallLength (cs.drop offset)) m),
      let Q := scheduledRegularPrimeSets (selectedTailCellPrimes A B N Y hi D)
        Qb top (cs.drop offset) n m i
      Q ⊆ initialRegularPrimeRange L ∧
      1 / Real.exp (2 * L) ≤ ∑ p ∈ Q, (p : ℝ)⁻¹) ∧
    (∀ n m offset (i : MovingRegularSlot n (scheduledSmallLength (cs.drop offset)) m),
      ∀ p, p ∈ scheduledRegularPrimeSets (selectedTailCellPrimes A B N Y hi D)
        Qb top (cs.drop offset) n m i →
        Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (p : ℝ)) := by
  have he : 1 / Real.exp (2 * L) = Real.exp (-(2 * L)) := by
    rw [one_div, Real.exp_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    have hd := completedCompensationPrior_data htop hcs (initialRegularPrimeRange L)
      (fun _ h => h) j
    exact ⟨hd.1, he ▸ hd.2.1⟩
  · intro j p hp
    exact (completedCompensationSets_range htop hcs hlower j p hp).2
  · intro n m offset i
    have hd := scheduledRegularPrimeSets_sub_mass htop hcs (initialRegularPrimeRange L)
      (fun _ h => h) hbulk (he ▸ hbulkmass) n m offset i
    exact ⟨hd.1, he ▸ hd.2⟩
  · intro n m offset i p hp
    exact (scheduledRegularPrimeSets_range htop hcs hL hlower hbulk hbulklower
      n m offset i p hp).2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledGiantSeparation.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem eventual_scheduled_giant_lower : ∀ᶠ L : ℝ in atTop,
    ∀ lo G : ℝ, Real.exp ((1 / 20 : ℝ) * L) ≤ lo → lo - 2 ≤ G →
      2 ≤ G ∧ Real.exp ((49 / 1000 : ℝ) * L) ≤ G - 1 := by
  have hg : Tendsto (fun L : ℝ => Real.exp ((1 / 1000 : ℝ) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  filter_upwards [hg.eventually (eventually_ge_atTop (4 : ℝ)),
    eventually_ge_atTop (0 : ℝ)] with L hratio hL lo G hlo hG
  have he : Real.exp ((1 / 20 : ℝ) * L) =
      Real.exp ((49 / 1000 : ℝ) * L) * Real.exp ((1 / 1000 : ℝ) * L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE : 1 ≤ Real.exp ((49 / 1000 : ℝ) * L) := Real.one_le_exp (by positivity)
  have hm := mul_le_mul_of_nonneg_left hratio
    (Real.exp_nonneg ((49 / 1000 : ℝ) * L))
  rw [← he] at hm
  constructor <;> nlinarith only [hm, hlo, hG, hE]

theorem scheduled_giant_regular_separation (L G : ℝ) (hL : 0 < L)
    (hG : Real.exp ((49 / 1000 : ℝ) * L) ≤ G - 1)
    (p : smoothGiantPrimeRange G)
    (hp : smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G p ≠ 0)
    (q : ℕ) (hq : q ∈ initialRegularPrimeRange L) : (p : ℕ) ≠ q := by
  have hlo := (smoothGiantPrior_active_bounds (smoothGiantPrimeRange G)
    (smoothGiantPrimeRange_prime G) logCellProfile G
    logCellProfile_zero_outside p hp).1
  have hu := initialRegularPrimeRange_upper L q hq
  have hsmall : Real.exp ((11 / 1000 : ℝ) * L) < G - 1 :=
    (Real.exp_lt_exp.mpr (by linarith)).trans_le hG
  have hq' : (q : ℝ) < (p : ℝ) :=
    hu.trans_lt ((Real.exp_lt_exp.mpr hsmall).trans hlo)
  intro heq
  exact (ne_of_lt hq') (by exact_mod_cast heq.symm)

theorem completedCompensationSets_upper_used (A B : Set ℕ) (N hi : ℕ) (Y : ℝ)
    (D : Finset ℕ) (top : ℕ) (cs : List ℕ) (n : ℕ) (hn : n < cs.length)
    (p : ℕ) (hp : p ∈ completedCompensationSets A B N Y hi D top cs n) :
    (p : ℝ) ≤ Real.exp (((cs.drop n).headD 0 : ℝ) + 1) := by
  unfold completedCompensationSets at hp
  rw [completedCompensationCell_used top cs n hn] at hp
  obtain ⟨hpp, _, _, hhi⟩ :=
    mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  exact (Real.log_le_iff_le_exp (by exact_mod_cast hpp.pos)).mp hhi

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailBandCollision.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem eventual_logLogPrimeBand_subset_collision_cutoff :
    ∀ᶠ L : ℝ in atTop,
      logLogPrimeBand L ⊆ Nat.primesLE (tailCollisionCutoff (Real.exp L)) := by
  have hsmall := eventual_affine_log_le_rpow 5 (Real.log 2) (1 / 4) 1
    (by norm_num) (by norm_num) (by norm_num)
  simp only [Real.rpow_one] at hsmall
  filter_upwards [Real.tendsto_exp_atTop.eventually hsmall,
    Real.tendsto_exp_atTop.eventually (eventual_tailCollisionCutoff 0),
    eventually_ge_atTop (30 : ℝ)] with L hsmall hcut hL
  intro p hp
  obtain ⟨hpp, _, hpu⟩ := logLogPrimeBand_mem hp
  have hfour : 4 ≤ Real.exp ((1 / 10 : ℝ) * L) := by
    linarith [Real.add_one_le_exp ((1 / 10 : ℝ) * L)]
  have hprod := mul_le_mul_of_nonneg_left hfour (Real.exp_nonneg ((9 / 10 : ℝ) * L))
  rw [← Real.exp_add] at hprod
  have hex : (9 / 10 : ℝ) * L + (1 / 10 : ℝ) * L = L := by ring
  rw [hex] at hprod
  have hQ := tailCollisionCutoff_bounds (Real.exp L) hcut.1 hcut.2.1
  have hlog : Real.log p ≤ Real.log (tailCollisionCutoff (Real.exp L) : ℝ) := by
    linarith [hQ.2.2]
  have hQpos : (0 : ℝ) < tailCollisionCutoff (Real.exp L) := by exact_mod_cast hQ.1
  have hpQ : (p : ℝ) ≤ tailCollisionCutoff (Real.exp L) :=
    (Real.log_le_log_iff (by exact_mod_cast hpp.pos) hQpos).mp hlog
  exact Nat.mem_primesLE.mpr ⟨by exact_mod_cast hpQ, hpp⟩

theorem EventuallyPrimeSumset.tail_band_collision_budget
    (hsize : PublishedSummandSizeBound) {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (C : ℝ) (hM : MertensLowerBound C) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℝ in atTop,
      ∀ X : ℕ, (X : ℝ) = Real.exp (Real.exp L) →
      (∑ p ∈ logLogPrimeBand L, Real.log p * tailCollisionDefect A N p
        (summandTail A (summandTailCutoff (Real.exp L)) X)
        (summandTail B (summandTailCutoff (Real.exp L)) X)
        (fun _ => 1 / ((summandTail A (summandTailCutoff (Real.exp L)) X).card : ℝ))
        (fun _ => 1 / ((summandTail B (summandTailCutoff (Real.exp L)) X).card : ℝ))) ≤
        20 * L + (4 * C + 4 * Real.log 2 + 2 * Real.log 4 / a) := by
  obtain ⟨a, ha, hlarge⟩ := exists_large_summand_tails hsize hA hB h
  refine ⟨a, ha, ?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually hlarge,
    Real.tendsto_exp_atTop.eventually (eventual_tailCollisionCutoff N),
    eventual_logLogPrimeBand_subset_collision_cutoff] with L hlarge hcut hsub
  intro X hX
  obtain ⟨hsa, hsb, _, _, _⟩ := hlarge X hX
  have hb := uniform_tail_collision_bound hA hB N (summandTailCutoff (Real.exp L)) X
    a (Real.exp L) C ha hcut.1 hcut.2.1 hX hcut.2.2
    (fun p hp => hN p (Nat.prime_of_mem_primesLE hp))
    (by simpa only [positiveSummandTail_card] using hsa)
    (by simpa only [negativeSummandTail_card] using hsb) hM
  rw [Real.log_exp] at hb
  apply le_trans _ (by convert hb using 1; ring)
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro p hp _
  apply mul_nonneg (Real.log_natCast_nonneg p)
  apply collisionDefect_nonneg
  · exact tailSupport_nonempty hA N p (Nat.prime_of_mem_primesLE hp).pos
  · exact tailSupport_complement_nonempty hB (Nat.prime_of_mem_primesLE hp).pos
      (hN p (Nat.prime_of_mem_primesLE hp))
  · exact (tailSupport_card_add_complement A N p).le

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FavorableGiantCutoff.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem eventual_favorable_giant_cutoff :
    ∀ᶠ L : ℝ in atTop, ∀ lo : ℝ, lo ≤ Real.exp ((9 / 10 : ℝ) * L) →
      ⌈Real.exp (lo + 10 * Real.exp ((1 / 100 : ℝ) * L) + 3)⌉₊ ≤
        tailCollisionCutoff (Real.exp L) := by
  have hsmall := eventual_affine_log_le_rpow 5 (Real.log 2) (1 / 4) 1
    (by norm_num) (by norm_num) (by norm_num)
  simp only [Real.rpow_one] at hsmall
  filter_upwards [Real.tendsto_exp_atTop.eventually hsmall,
    Real.tendsto_exp_atTop.eventually (eventual_tailCollisionCutoff 0),
    eventually_ge_atTop (1000 : ℝ)] with L hsmall hcut hL lo hlo
  have hb : Real.exp ((9 / 10 : ℝ) * L) ≤ Real.exp L / 16 := by
    have h16 : 16 ≤ Real.exp ((1 / 10 : ℝ) * L) := by
      linarith [Real.add_one_le_exp ((1 / 10 : ℝ) * L)]
    have hh := mul_le_mul_of_nonneg_left h16 (Real.exp_nonneg ((9 / 10 : ℝ) * L))
    rw [← Real.exp_add, show (9 / 10 : ℝ) * L + (1 / 10 : ℝ) * L = L by ring] at hh
    linarith
  have hw : 10 * Real.exp ((1 / 100 : ℝ) * L) ≤ Real.exp ((9 / 10 : ℝ) * L) := by
    have h10 : 10 ≤ Real.exp ((89 / 100 : ℝ) * L) := by
      linarith [Real.add_one_le_exp ((89 / 100 : ℝ) * L)]
    have hh := mul_le_mul_of_nonneg_right h10 (Real.exp_nonneg ((1 / 100 : ℝ) * L))
    rw [← Real.exp_add, show (89 / 100 : ℝ) * L + (1 / 100 : ℝ) * L = (9 / 10) * L by ring] at hh
    exact hh
  have hb3 : 3 ≤ Real.exp ((9 / 10 : ℝ) * L) := by
    linarith [Real.add_one_le_exp ((9 / 10 : ℝ) * L)]
  have hQ := tailCollisionCutoff_bounds (Real.exp L) hcut.1 hcut.2.1
  have hlog : lo + 10 * Real.exp ((1 / 100 : ℝ) * L) + 3 ≤
      Real.log (tailCollisionCutoff (Real.exp L) : ℝ) := by
    linarith [hQ.2.2, Real.exp_pos L]
  apply Nat.ceil_le.mpr
  have hqp : (0 : ℝ) < tailCollisionCutoff (Real.exp L) := by exact_mod_cast hQ.1
  simpa only [Real.exp_log hqp] using Real.exp_le_exp.mpr hlog

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FavorableBlockEndpoint.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter


theorem eventual_favorable_block_endpoint (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ lo : ℝ,
      Real.exp ((5 / 100 : ℝ) * L) ≤ lo → lo ≤ Real.exp ((9 / 10 : ℝ) * L) →
      ∃ Y : ℝ, ∃ hi : ℕ, (hi : ℝ) = Real.exp Y ∧
        2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) ≤ Y ∧
        Y ≤ 2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) + 1 ∧
        Real.exp ((4 / 100 : ℝ) * L) ≤ Y ∧ Y ≤ Real.exp L ∧
        ⌈Real.exp (lo + 10 * Real.exp ((1 / 100 : ℝ) * L) + 3)⌉₊ ≤
          tailCollisionCutoff Y := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (eventual_tailCollisionCutoff 0)
  have ht : Tendsto (fun L : ℝ => Real.exp ((4 / 100 : ℝ) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  filter_upwards [arithmetic_exponent_absorption (9 / 10) 1 0
      (3 + 24 * (2 : ℝ) ^ k) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventual_polynomial_log_budget (8 + |Real.log 2|) 1 (1 / 100) 1 1
      (by positivity) (by norm_num) (by norm_num) (by norm_num),
    ht.eventually (eventually_ge_atTop X₀), eventually_ge_atTop (1 : ℝ)]
    with L hupp hmargin hlarge hL lo hlo hhi
  have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  let t := 2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L))
  have hlo0 : 0 < lo := (Real.exp_pos _).trans_le hlo
  have ht0 : 0 < t := by dsimp [t]; positivity
  let hi := ⌈Real.exp t⌉₊
  have hhi0 : (0 : ℝ) < hi := (Real.exp_pos t).trans_le (Nat.le_ceil _)
  have hroundlo : t ≤ Real.log (hi : ℝ) := by
    rw [Real.le_log_iff_exp_le hhi0]
    exact Nat.le_ceil _
  have hroundhi : Real.log (hi : ℝ) ≤ t + 1 := by
    apply (Real.log_le_iff_le_exp hhi0).mpr
    have hc := Nat.ceil_lt_add_one (Real.exp_nonneg t)
    change (hi : ℝ) < Real.exp t + 1 at hc
    have he := Real.add_one_le_exp (1 : ℝ)
    have hte : 1 ≤ Real.exp t := Real.one_le_exp ht0.le
    rw [Real.exp_add]
    nlinarith
  have hYlo : Real.exp ((4 / 100 : ℝ) * L) ≤ Real.log (hi : ℝ) := by
    have hh : Real.exp ((4 / 100 : ℝ) * L) ≤ lo :=
      (Real.exp_le_exp.mpr (by linarith)).trans hlo
    dsimp [t] at hroundlo
    have hp : 0 ≤ (2 : ℝ) ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) := by positivity
    linarith
  have hYhi : Real.log (hi : ℝ) ≤ Real.exp L := by
    have hh : Real.exp ((1 / 100 : ℝ) * L) ≤ Real.exp ((9 / 10 : ℝ) * L) :=
      Real.exp_le_exp.mpr (by linarith)
    have he : 1 ≤ Real.exp ((9 / 10 : ℝ) * L) := Real.one_le_exp (by linarith)
    simp only [pow_one, zero_mul, Real.exp_zero, one_mul] at hupp
    dsimp [t] at hroundhi
    rw [pow_succ] at hroundhi
    have hp := mul_le_mul_of_nonneg_left hh (show 0 ≤ 24 * (2 : ℝ) ^ k by positivity)
    have hLmul := mul_le_mul_of_nonneg_left hL
      (show 0 ≤ (3 + 24 * (2 : ℝ) ^ k) * Real.exp ((9 / 10 : ℝ) * L) by positivity)
    have hC : 0 ≤ (3 + 24 * (2 : ℝ) ^ k) * L := mul_nonneg (by positivity) (by linarith)
    nlinarith only [hroundhi, hhi, he, hp, hLmul, hupp, hC]
  have hcut := hX₀ _ (hlarge.trans hYlo)
  have hQ := tailCollisionCutoff_bounds _ hcut.1 hcut.2.1
  have hlogY : Real.log (Real.log (hi : ℝ)) ≤ L := by
    apply (Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le hYlo)).mpr hYhi
  have hm := hmargin L (by linarith) (by simp)
  simp only [pow_one, one_mul] at hm
  have hmargin' : 5 * L + Real.log 2 + 3 ≤ Real.exp ((1 / 100 : ℝ) * L) := by
    have hab := le_abs_self (Real.log 2)
    have ha0 := abs_nonneg (Real.log 2)
    nlinarith
  have hlogcut : lo + 10 * Real.exp ((1 / 100 : ℝ) * L) + 3 ≤
      Real.log (tailCollisionCutoff (Real.log (hi : ℝ)) : ℝ) := by
    dsimp [t] at hroundlo
    rw [pow_succ] at hroundlo
    have hp := mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg ((1 / 100 : ℝ) * L))
    nlinarith only [hQ.2.2, hlogY, hmargin', hroundlo, hp,
      Real.exp_nonneg ((1 / 100 : ℝ) * L)]
  refine ⟨Real.log (hi : ℝ), hi, (Real.exp_log hhi0).symm,
    hroundlo, hroundhi, hYlo, hYhi, ?_⟩
  apply Nat.ceil_le.mpr
  have hQ0 : (0 : ℝ) < tailCollisionCutoff (Real.log (hi : ℝ)) := by exact_mod_cast hQ.1
  simpa only [Real.exp_log hQ0] using Real.exp_le_exp.mpr hlogcut

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialAmbientPrimeRange.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem eventual_initial_regular_prime_range :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ,
      Real.exp ((4 / 100 : ℝ) * L) ≤ Y → Y ≤ Real.exp L →
      initialRegularPrimeRange L ⊆ Nat.primesLE (tailCollisionCutoff Y) := by
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (eventual_tailCollisionCutoff 0)
  have ht : Tendsto (fun L : ℝ => Real.exp ((4 / 100 : ℝ) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  filter_upwards [eventual_tail_cell_window 1 0 0,
    ht.eventually (eventually_ge_atTop Y₀), eventually_ge_atTop (0 : ℝ)]
    with L hwindow hlarge hL
  intro Y hYlo hYhi p hp
  have hcut := hY₀ Y (hlarge.trans hYlo)
  have hQ := tailCollisionCutoff_bounds Y hcut.1 hcut.2.1
  have hD : 0 ≤ tailDefectBudget 1 0 Y := by
    dsimp [tailDefectBudget]
    positivity [Real.log_nonneg hcut.1, Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num),
      Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  have hw := (hwindow Y (Real.exp ((11 / 1000 : ℝ) * L)) hYlo hYhi
    (Real.exp_le_exp.mpr (by linarith)) le_rfl).2.1
  have hlog : Real.exp ((11 / 1000 : ℝ) * L) ≤
      Real.log (tailCollisionCutoff Y : ℝ) := by linarith
  have hQ0 : (0 : ℝ) < tailCollisionCutoff Y := by exact_mod_cast hQ.1
  have hbound : Real.exp (Real.exp ((11 / 1000 : ℝ) * L)) ≤
      (tailCollisionCutoff Y : ℝ) := by
    simpa only [Real.exp_log hQ0] using Real.exp_le_exp.mpr hlog
  obtain ⟨hpbound, hpprime⟩ := Nat.mem_primesLE.mp hp
  apply Nat.mem_primesLE.mpr
  refine ⟨?_, hpprime⟩
  exact_mod_cast (show (p : ℝ) ≤ (tailCollisionCutoff Y : ℝ) from
    (Nat.cast_le.mpr hpbound).trans ((Nat.floor_le (Real.exp_nonneg _)).trans hbound))

theorem eventual_initial_giant_prime_range (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ L : ℝ in atTop, ∀ lo Y G : ℝ,
      Real.exp ((4 / 100 : ℝ) * L) ≤ Y → Y ≤ Real.exp L →
      2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) ≤ Y →
      G ≤ lo - 2 + 12 * Real.exp ((1 / 100 : ℝ) * L) →
      smoothGiantPrimeRange G ⊆ Nat.primesLE (tailCollisionCutoff Y) := by
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (eventual_tailCollisionCutoff 0)
  have ht : Tendsto (fun L : ℝ => Real.exp ((4 / 100 : ℝ) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  filter_upwards [eventual_polynomial_log_budget (8 + |Real.log 2|) 1 (1 / 100) 1 1
      (by positivity) (by norm_num) (by norm_num) (by norm_num),
    ht.eventually (eventually_ge_atTop Y₀), eventually_ge_atTop (1 : ℝ)]
    with L hmargin hlarge hL
  intro lo Y G hYlo hYhi hYlower hG p hp
  have hcut := hY₀ Y (hlarge.trans hYlo)
  have hQ := tailCollisionCutoff_bounds Y hcut.1 hcut.2.1
  have hlogY : Real.log Y ≤ L := (Real.log_le_iff_le_exp (by linarith [hcut.1])).mpr hYhi
  have hm := hmargin L (by linarith) (by simp)
  simp only [pow_one, one_mul] at hm
  have hmargin' : 5 * L + Real.log 2 ≤ Real.exp ((1 / 100 : ℝ) * L) := by
    have hab := le_abs_self (Real.log 2)
    have ha0 := abs_nonneg (Real.log 2)
    nlinarith
  have hpow : (2 : ℝ) ≤ 2 ^ k := by
    calc
      2 = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at hYlower
  have hpw := mul_le_mul_of_nonneg_right hpow
    (Real.exp_nonneg ((1 / 100 : ℝ) * L))
  have hlogcut : G + 1 ≤ Real.log (tailCollisionCutoff Y : ℝ) := by
    nlinarith only [hQ.2.2, hlogY, hmargin', hYlower, hG, hpw,
      Real.exp_nonneg ((1 / 100 : ℝ) * L)]
  have hQ0 : (0 : ℝ) < tailCollisionCutoff Y := by exact_mod_cast hQ.1
  have hceil : ⌈Real.exp (G + 1)⌉₊ ≤ tailCollisionCutoff Y := by
    apply Nat.ceil_le.mpr
    simpa only [Real.exp_log hQ0] using Real.exp_le_exp.mpr hlogcut
  have hp' := Finset.mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Icc.mp hp'.1).2.trans hceil, hp'.2⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailGiantEndpointStatistic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem tailGiantPhysical_eq_primePhysicalTest (A : Set ℕ) (N : ℕ) (F : Finset ℕ)
    (p : ℕ) [Fact p.Prime] :
    tailGiantPhysical A N F p =
      primePhysicalTest (tailDensityMask A N p) true (decide (p ∈ F)) := by
  funext x
  by_cases hp : p ∈ F
  · simp [tailGiantPhysical, primePhysicalTest, hp]
  · simp [tailGiantPhysical, primePhysicalTest, hp]

theorem tailGiantEndpointMean_weighted_sum (A : Set ℕ) (N : ℕ) (F E P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (μ : P → ℝ) :
    let _ : ∀ p : P, Fact (p : ℕ).Prime := fun p => ⟨hP p p.property⟩
    (∑ p : P, μ p * tailGiantEndpointMean A N F E p) =
      (E.card : ℝ)⁻¹ * ∑ a ∈ E,
        (∑ p : P, (μ p : ℂ) * tailGiantPhysical A N F p (a : ZMod (p : ℕ))).re := by
  intro
  simp_rw [tailGiantEndpointMean_eq, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro p _
  ring


theorem tailGiantEndpointMean_endpoint_lower (A : Set ℕ) (N : ℕ) (F E P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (μ : P → ℝ) (δ : ℝ)
    (hE : E.Nonempty) (hmean : δ ≤ ∑ p : P, μ p * tailGiantEndpointMean A N F E p) :
    let _ : ∀ p : P, Fact (p : ℕ).Prime := fun p => ⟨hP p p.property⟩
    ((E.image fun a : ℕ => (a : ℤ)).card : ℝ) * δ ≤
      ∑ a ∈ E.image (fun a : ℕ => (a : ℤ)),
        (∑ p : P, (μ p : ℂ) * primePhysicalTest (tailDensityMask A N p) true
          (decide ((p : ℕ) ∈ F)) (a : ZMod (p : ℕ))).re := by
  intro
  have hc : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
  have hi : Function.Injective (fun a : ℕ => (a : ℤ)) := by
    intro a b h
    change (a : ℤ) = (b : ℤ) at h
    exact_mod_cast h
  rw [Finset.card_image_of_injective _ hi, Finset.sum_image (fun _ _ _ _ h => hi h)]
  have hh := mul_le_mul_of_nonneg_left hmean hc.le
  rw [tailGiantEndpointMean_weighted_sum A N F E P hP μ, ← mul_assoc,
    mul_inv_cancel₀ hc.ne', one_mul] at hh
  simpa only [Int.cast_natCast, tailGiantPhysical_eq_primePhysicalTest] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/AmbientTailGiantEndpoint.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem ambient_tail_giant_endpoint_lower
    (A : Set ℕ) (N : ℕ) (F E P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (G δ : ℝ) (hsub : smoothGiantPrimeRange G ⊆ P) (hE : E.Nonempty)
    (hmean : δ ≤ ∑ q : smoothGiantPrimeRange G,
      smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G q * tailGiantEndpointMean A N F E q) :
    let _ : ∀ p : P, Fact (p : ℕ).Prime := fun p => ⟨hP p p.property⟩
    ((E.image fun a : ℕ => (a : ℤ)).card : ℝ) * δ ≤
      ∑ a ∈ E.image (fun a : ℕ => (a : ℤ)),
        (∑ p : P, (smoothGiantPrior P logCellProfile G p : ℂ) *
          primePhysicalTest (tailDensityMask A N p) true (decide ((p : ℕ) ∈ F))
            (a : ZMod (p : ℕ))).re := by
  intro
  apply tailGiantEndpointMean_endpoint_lower A N F E P hP
    (smoothGiantPrior P logCellProfile G) δ hE
  have he := smoothGiantPrior_ambient_mean P hP logCellProfile G logCellProfile_zero_outside
    hsub (fun p => tailGiantEndpointMean A N F E p)
  exact hmean.trans_eq he.symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialTailEndpoint.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical

theorem EventuallyPrimeSumset.initial_tail_endpoint
    (hsize : PublishedSummandSizeBound) {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite) (N : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ,
      Real.exp ((4 / 100 : ℝ) * L) ≤ Y → Y ≤ Real.exp L →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp Y →
      let E := positiveSummandTail A (summandTailCutoff Y) hi
      a * Real.sqrt (Real.exp Y) / Y ^ 3 ≤ (E.card : ℝ) ∧ E.Nonempty ∧
      (∀ e ∈ E, (e : ℝ) / Real.exp Y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ e ∈ E, ∀ p : Nat.primesLE (tailCollisionCutoff Y),
        (e : ZMod (p : ℕ)) ∈ tailDensityMask A N p) := by
  obtain ⟨a, ha, htail⟩ := exists_large_summand_tails hsize hA hB h
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (htail.and (eventual_tailCollisionCutoff N))
  have ht : Tendsto (fun L : ℝ => Real.exp ((4 / 100 : ℝ) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  refine ⟨a, ha, ?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop Y₀)] with L hL
  intro Y hYlo _hYhi hi hhi E
  obtain ⟨htail, hcut⟩ := hY₀ Y (hL.trans hYlo)
  have ht := htail hi hhi
  have hcount : a * Real.sqrt (Real.exp Y) / Y ^ 3 ≤ (E.card : ℝ) := by
    simpa only [Real.exp_half] using ht.1
  have hpos : 0 < a * Real.sqrt (Real.exp Y) / Y ^ 3 := by
    have hY : 0 < Y := by linarith [hcut.1]
    positivity
  refine ⟨hcount, Finset.card_pos.mp (Nat.cast_pos.mp (hpos.trans_le hcount)), ?_, ?_⟩
  · intro e he
    obtain ⟨he0, hehi⟩ := ht.2.2.1 e he
    rw [hhi] at hehi
    exact ⟨div_nonneg he0 (Real.exp_nonneg _), (div_le_one (Real.exp_pos _)).mpr hehi⟩
  · intro e he p
    have hp := Nat.mem_primesLE.mp p.property
    apply positiveSummandTail_mem_mask A N (summandTailCutoff Y) hi p hp.2.pos _ he
    exact (Nat.add_le_add_left hp.1 N).trans hcut.2.2

end Ostmann

end OAI

end
