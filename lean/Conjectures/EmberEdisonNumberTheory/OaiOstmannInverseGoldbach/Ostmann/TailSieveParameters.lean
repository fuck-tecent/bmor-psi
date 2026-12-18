import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledInitialWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailPairDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailLogImbalance
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailSparsePairSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseBandMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/EnumeratedTailSieveEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem enumerated_tail_sieve_energy_budgets (ls : PublishedAdditiveLargeSieve)
    {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite) (N lo X Q : ℕ)
    (hdis : ∀ q, q.Prime → Disjoint (tailResidues A N q) (negTailResidues B N q))
    (hcut : N + Q ≤ lo) (hQ : 1 ≤ Q)
    (hAt : (positiveSummandTail A lo X).Nonempty)
    (hBt : (negativeSummandTail B lo X).Nonempty)
    {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i).Coprime (p j))) (hpQ : ∀ i, p i ≤ Q)
    (K : ℕ)
    (hprod : ∀ T : Finset (Fin n), T.card ≤ K → (∏ i ∈ T, p i) ≤ Q)
    (hsmall : ∀ T : Finset (Fin n), T.card ≤ K →
      (∑ q ∈ T.image p, (q : ℝ)⁻¹) ≤ 1 / 16)
    (R : ℝ) (hR : 0 < R)
    (hP : (∑ q ∈ Nat.primesLE Q,
      |Real.log (((Finset.range q \ tailSupport A N q).card : ℝ) /
        (tailSupport A N q).card)| / q) ≤ R / 16) :
    let S := fun i => tailDensityMask A N (p i)
    let α := (Q : ℝ) / 16 * Real.exp (-R)
    let D := (X + 1 : ℝ) + (Q : ℝ) ^ 2
    let vA := averagedCoordinates (positiveSummandTail A lo X)
      (fun x => tensorPointCoordinates p S (fun i => (x : ZMod (p i))))
    let vB := averagedCoordinates (negativeSummandTail B lo X)
      (fun x => tensorPointCoordinates p (fun i => Finset.univ \ S i)
        (fun i => (x : ZMod (p i))))
    (α * countingVectorNorm (lowModeVector K vA) ^ 2 ≤ D / (summandTail A lo X).card) ∧
    (α * countingVectorNorm (lowModeVector K vB) ^ 2 ≤ D / (summandTail B lo X).card) := by
  let P := Nat.primesLE Q
  let q := primeFamilyEnumeration P
  have hqprime (i : Fin P.card) : (q i).Prime :=
    Nat.prime_of_mem_primesLE (primeFamilyEnumeration_mem P i)
  let (i : Fin P.card) : Fact (q i).Prime := ⟨hqprime i⟩
  have hpmem (i : Fin n) : p i ∈ P := Nat.mem_primesLE.mpr ⟨hpQ i, Fact.out⟩
  let e := finitePrimeFamilyEmbedding P p (prime_family_injective p hc) hpmem
  have he (i : Fin n) : q (e i) = p i :=
    primeFamilyEnumeration_embedding P p (prime_family_injective p hc) hpmem i
  have heprod (T : Finset (Fin n)) (hT : T.card ≤ K) : (∏ i ∈ T, q (e i)) ≤ Q := by
    simpa only [he] using hprod T hT
  have hesmall (T : Finset (Fin n)) (hT : T.card ≤ K) :
      (∑ r ∈ T.image (fun i => q (e i)), (r : ℝ)⁻¹) ≤ 1 / 16 := by
    simpa only [he] using hsmall T hT
  have hPq : (∑ r ∈ Finset.univ.image q,
      |Real.log (((Finset.range r \ tailSupport A N r).card : ℝ) /
        (tailSupport A N r).card)| / r) ≤ R / 16 := by
    simpa only [q, primeFamilyEnumeration_image] using hP
  have hb := tail_sieve_energy_budgets ls hA hB N lo X Q hdis hcut hQ hAt hBt q
    (primeFamilyEnumeration_coprime P (fun r hr => Nat.prime_of_mem_primesLE hr))
    (fun i => Nat.le_of_mem_primesLE (primeFamilyEnumeration_mem P i))
    (fun r hr hle => primeFamilyEnumeration_surjective P r (Nat.mem_primesLE.mpr ⟨hle, hr⟩))
    e K heprod hesmall R hR hPq
  have hpe : (fun i => q (e i)) = p := funext he
  have hea := tail_low_energy_congr (fun i => q (e i)) p hpe A N K (positiveSummandTail A lo X)
  have heb := tail_complement_low_energy_congr (fun i => q (e i)) p hpe A N K (negativeSummandTail B lo X)
  dsimp only at hb
  rw [hea, heb] at hb
  exact hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/TailSieveParameters.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem tailDefectBudget_doubled_exp (a C L : ℝ) :
    tailDefectBudget a C (2 * Real.exp L) =
      20 * L + (24 * Real.log 2 + 4 * C + 2 * Real.log 4 / a) := by
  unfold tailDefectBudget
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
  ring

theorem eventual_sqrt_cutoff_le_tail :
    ∀ᶠ L : ℝ in atTop,
      ⌊Real.exp (Real.exp L / 2)⌋₊ ≤ tailCollisionCutoff (2 * Real.exp L) := by
  have hsmall := eventual_affine_log_le_rpow 5 (Real.log 2) (1 / 6) 1
    (by norm_num) (by norm_num) (by norm_num)
  simp only [Real.rpow_one] at hsmall
  have hlim : Tendsto (fun L : ℝ => 2 * Real.exp L) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop (by norm_num)
  filter_upwards [hlim.eventually (eventual_tailCollisionCutoff 0),
    hlim.eventually hsmall] with L hcut hsmall
  have hb := tailCollisionCutoff_bounds (2 * Real.exp L) hcut.1 hcut.2.1
  have hQ : (0 : ℝ) < tailCollisionCutoff (2 * Real.exp L) := by
    exact_mod_cast hb.1
  have hlog : Real.exp L / 2 ≤ Real.log (tailCollisionCutoff (2 * Real.exp L) : ℝ) := by
    linarith [hb.2.2, Real.exp_pos L]
  have he := (Real.exp_le_exp.mpr hlog)
  rw [Real.exp_log hQ] at he
  exact (Nat.floor_le_floor he).trans_eq (Nat.floor_natCast _)

theorem logLogPrimeBand_subset_sqrt_cutoff (L : ℝ) (hL : 10 ≤ L) :
    logLogPrimeBand L ⊆ Nat.primesLE ⌊Real.exp (Real.exp L / 2)⌋₊ := by
  intro p hp
  obtain ⟨hpp, _, hlog⟩ := logLogPrimeBand_mem hp
  have hhalf : Real.exp ((9 / 10 : ℝ) * L) ≤ Real.exp L / 2 := by
    have htwo : (2 : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * L) := by
      linarith [Real.add_one_le_exp ((1 / 10 : ℝ) * L)]
    have hm := mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg ((9 / 10 : ℝ) * L))
    rw [← Real.exp_add] at hm
    have hid : (9 / 10 : ℝ) * L + (1 / 10 : ℝ) * L = L := by ring
    rw [hid] at hm
    linarith
  refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_, hpp⟩
  exact (Real.log_le_iff_le_exp (by exact_mod_cast hpp.pos)).mp (hlog.trans hhalf)

theorem EventuallyPrimeSumset.sqrt_scale_logarithmic_imbalance_with_disjoint
    (hsize : PublishedSummandSizeBound) {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (C : ℝ) (hM : MertensEstimate C) :
    ∃ N : ℕ, (∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p)) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℝ in atTop,
      ∀ X : ℕ, (X : ℝ) = Real.exp (Real.exp L) →
      ∀ P : Finset ℕ, P ⊆ Nat.primesLE ⌊Real.exp (Real.exp L / 2)⌋₊ →
      (∑ p ∈ P, |Real.log
        (((Finset.range p \ tailSupport A N p).card : ℝ) / (tailSupport A N p).card)| / p) ^ 2 ≤
        4 * (20 * L + (24 * Real.log 2 + 4 * C + 2 * Real.log 4 / a)) *
          primeReciprocalLogConstant C := by
  obtain ⟨N, hN, a, ha, hbudget⟩ := h.tail_logarithmic_imbalance_with_disjoint hsize hA hB C hM
  refine ⟨N, hN, a, ha, ?_⟩
  have hlim : Tendsto (fun L : ℝ => 2 * Real.exp L) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop (by norm_num)
  filter_upwards [hlim.eventually hbudget, eventual_sqrt_cutoff_le_tail] with L hb hcut
  intro X hX P hP
  have hXsq : ((X ^ 2 : ℕ) : ℝ) = Real.exp (2 * Real.exp L) := by
    rw [Nat.cast_pow, hX, ← Real.exp_nat_mul]
    norm_num
  have hsub : P ⊆ Nat.primesLE (tailCollisionCutoff (2 * Real.exp L)) := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE (hP hp)).trans hcut,
      Nat.prime_of_mem_primesLE (hP hp)⟩
  simpa only [tailDefectBudget_doubled_exp] using hb (X ^ 2) hXsq P hsub

theorem eventual_affine_square_budget (d e : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ W : ℝ, W ^ 2 ≤ d * L + e →
      W ≤ L ^ (3 / 4 : ℝ) / 16 := by
  filter_upwards [eventual_square_budget_le_three_quarters (|d| + |e|),
    eventually_ge_atTop (1 : ℝ)] with L hnum hL W hW
  apply hnum W
  have hd := mul_le_mul_of_nonneg_right (le_abs_self d) (by linarith : 0 ≤ L)
  have he := mul_le_mul_of_nonneg_left hL (abs_nonneg e)
  linarith [le_abs_self e]


theorem EventuallyPrimeSumset.sqrt_scale_sieve_log_budget_with_disjoint
    (hsize : PublishedSummandSizeBound) {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (C : ℝ) (hM : MertensEstimate C) :
    ∃ N : ℕ, (∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p)) ∧
      ∀ᶠ L : ℝ in atTop,
      ∀ X : ℕ, (X : ℝ) = Real.exp (Real.exp L) →
      ∀ P : Finset ℕ, P ⊆ Nat.primesLE ⌊Real.exp (Real.exp L / 2)⌋₊ →
      (∑ p ∈ P, |Real.log
        (((Finset.range p \ tailSupport A N p).card : ℝ) / (tailSupport A N p).card)| / p) ≤
          L ^ (3 / 4 : ℝ) / 16 := by
  obtain ⟨N, hN, a, _, hb⟩ := h.sqrt_scale_logarithmic_imbalance_with_disjoint hsize hA hB C hM
  let d := 80 * primeReciprocalLogConstant C
  let e := 4 * (24 * Real.log 2 + 4 * C + 2 * Real.log 4 / a) *
    primeReciprocalLogConstant C
  refine ⟨N, hN, ?_⟩
  filter_upwards [hb, eventual_affine_square_budget d e] with L hb hnum X hX P hP
  apply hnum
  convert hb X hX P hP using 1
  dsimp [d, e]
  ring

theorem EventuallyPrimeSumset.sqrt_scale_logarithmic_imbalance
    (hsize : PublishedSummandSizeBound) {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (C : ℝ) (hM : MertensEstimate C) :
    ∃ N : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℝ in atTop,
      ∀ X : ℕ, (X : ℝ) = Real.exp (Real.exp L) →
      ∀ P : Finset ℕ, P ⊆ Nat.primesLE ⌊Real.exp (Real.exp L / 2)⌋₊ →
      (∑ p ∈ P, |Real.log
        (((Finset.range p \ tailSupport A N p).card : ℝ) / (tailSupport A N p).card)| / p) ^ 2 ≤
        4 * (20 * L + (24 * Real.log 2 + 4 * C + 2 * Real.log 4 / a)) *
          primeReciprocalLogConstant C := by
  obtain ⟨N, _, a, ha, hb⟩ := h.sqrt_scale_logarithmic_imbalance_with_disjoint hsize hA hB C hM
  exact ⟨N, a, ha, hb⟩

theorem EventuallyPrimeSumset.sqrt_scale_sieve_log_budget
    (hsize : PublishedSummandSizeBound) {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (C : ℝ) (hM : MertensEstimate C) :
    ∃ N : ℕ, ∀ᶠ L : ℝ in atTop,
      ∀ X : ℕ, (X : ℝ) = Real.exp (Real.exp L) →
      ∀ P : Finset ℕ, P ⊆ Nat.primesLE ⌊Real.exp (Real.exp L / 2)⌋₊ →
      (∑ p ∈ P, |Real.log
        (((Finset.range p \ tailSupport A N p).card : ℝ) / (tailSupport A N p).card)| / p) ≤
          L ^ (3 / 4 : ℝ) / 16 := by
  obtain ⟨N, _, hb⟩ := h.sqrt_scale_sieve_log_budget_with_disjoint hsize hA hB C hM
  exact ⟨N, hb⟩

end Ostmann

end OAI

end
