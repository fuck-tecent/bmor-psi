import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryProgression.ProgressionBounds
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineApEnvelope.BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget

/-
Adapted from Visio-Vanitas/buchstab-switching, release v3.0 at 9cd39507d69a9b9029674950f834f6fdfc7be926.
The sum identity is from BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertAudit.
-/

open BuchstabSwitchingK2.FiniteSlabs BuchstabSwitchingK2.SmoothExplicitFormula
open scoped Classical

private noncomputable def modeKernel (mode : WeightMode) : ℝ → ℝ :=
  match mode with
  | .quad => ordQuadKernel
  | .linear => cesaroKernel

private theorem modeKernel_one (mode : WeightMode) : modeKernel mode 1 = 0 := by
  cases mode <;> norm_num [modeKernel, ordQuadKernel, cesaroKernel]

private theorem modeKernel_eq_modeWeight (mode : WeightMode) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    modeKernel mode u = modeWeight mode u := by
  cases mode with
  | quad => simp [modeKernel, ordQuadKernel, modeWeight, hu0, hu1]
  | linear => simp [modeKernel, cesaroKernel, modeWeight, hu0.le, hu1]

/-- Exact bridge from `OrdinaryBudget.progressionSumCoprime` to `OrdinaryProgressionBounds.smoothedPsiAPCoprime`
    for BOTH `.quad` and `.linear` and ANY coprime modulus `K`. -/
private theorem progressionSumCoprime_eq_smoothedPsiAPCoprime (mode : WeightMode) (N K d : ℕ) :
    progressionSumCoprime mode N K d = smoothedPsiAPCoprime (modeKernel mode) (N : ℝ) K d N := by
  unfold progressionSumCoprime smoothedPsiAPCoprime vonMangoldtWeight
  rw [Nat.floor_natCast, Finset.sum_filter]
  have hdvd_iff : ∀ n : ℕ, n ≤ N → (n % d = N % d ↔ d ∣ N - n) := fun n hn => by
    constructor
    · intro hmod
      have hle_div : n / d ≤ N / d := Nat.div_le_div_right hn
      refine ⟨N / d - n / d, ?_⟩
      have h1 := Nat.div_add_mod N d
      have h2 := Nat.div_add_mod n d
      have hmul : d * (N / d - n / d) = d * (N / d) - d * (n / d) := Nat.mul_sub_left_distrib d _ _
      lia
    · rintro ⟨k, hk⟩
      have hN : N = n + d * k := by lia
      rw [hN, Nat.add_mul_mod_self_left]
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    have hN_not : N ∉ Finset.Icc 1 (N - 1) := by simp only [Finset.mem_Icc]; lia
    have hrange : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; lia
    have h0_not : 0 ∉ Finset.Icc 1 (N - 1) := by simp only [Finset.mem_Icc]; lia
    rw [hIcc, Finset.sum_insert hN_not, hrange, Finset.sum_insert h0_not]
    have hN_term : (if Nat.Coprime N K ∧ N % d = N % d then
        ArithmeticFunction.vonMangoldt N * modeKernel mode ((N : ℝ) / (N : ℝ)) else 0) = 0 := by
      have hdiv : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hN0)
      simp [hdiv, modeKernel_one]
    have h0_term : (if Nat.Coprime 0 K ∧ d ∣ N - 0 then
        ArithmeticFunction.vonMangoldt 0 * modeWeight mode (((0 : ℕ) : ℝ) / (N : ℝ)) else 0) = 0 := by
      simp
    rw [hN_term, h0_term, zero_add, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN1⟩
    have hn_le : n ≤ N := by lia
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hu0 : 0 < (n : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr (by lia)) hNpos
    have hu1 : (n : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hn_le)
    rw [modeKernel_eq_modeWeight mode hu0 hu1]
    by_cases hc : Nat.Coprime n K ∧ d ∣ N - n
    · have hc' : Nat.Coprime n K ∧ n % d = N % d := ⟨hc.1, (hdvd_iff n hn_le).mpr hc.2⟩
      simp [hc, hc']
    · have hc' : ¬ (Nat.Coprime n K ∧ n % d = N % d) := fun h => hc ⟨h.1, (hdvd_iff n hn_le).mp h.2⟩
      simp [hc, hc']

private theorem progressionRemCoprime_eq_smoothedPsiAPCoprime (mode : WeightMode) (N K d : ℕ) :
    progressionRemCoprime mode N K d =
      smoothedPsiAPCoprime (modeKernel mode) (N : ℝ) K d N -
        modeVolumeX mode (N : ℝ) / (Nat.totient d : ℝ) := by
  unfold progressionRemCoprime
  rw [progressionSumCoprime_eq_smoothedPsiAPCoprime]

set_option maxHeartbeats 2000000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryProgression :
    ∀ (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (N K d : ℕ) [NeZero d],
  Odd d → Nat.Coprime N d → K ≠ 0 → Real.log (d : ℝ) ≤ Real.log (N : ℝ) →
  ((4283 / 100 : ℝ) ≤ Real.log (N : ℝ) →
    |BuchstabSwitchingK2.FiniteSlabs.progressionRemCoprime .linear N K d| ≤
      Real.sqrt (N : ℝ) *
        (max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * Real.log (d : ℝ)) + Real.log (N : ℝ) / 800) +
      Real.log (N : ℝ) * ((K.primeFactors.card - 16 : ℕ) : ℝ)) ∧
  (∀ a b : ℝ, 4283 / 100 ≤ a → a ≤ Real.log (N : ℝ) → Real.log (N : ℝ) ≤ b →
    |BuchstabSwitchingK2.FiniteSlabs.progressionRemCoprime .quad N K d| ≤
      Real.sqrt (N : ℝ) *
        (max (3 / 5 : ℝ) ((50 / 193 : ℝ) * Real.log (d : ℝ) - 115 / 386 +
          (3 / 5 : ℝ) * Real.exp (-Real.log (d : ℝ) / 2)) +
          (3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
          (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2))) := by
  intro hGRH N K d _ hd hcop hK hdN
  refine ⟨?_, ?_⟩
  · intro hN
    rw [progressionRemCoprime_eq_smoothedPsiAPCoprime]
    simpa only [modeKernel, modeVolumeX, modeNormConst] using
      linear_progression_error_bound (N := N) (K := K) (d := d) (r := N) hGRH hd hcop hK hN hdN
  · intro a b ha haN hNb
    rw [progressionRemCoprime_eq_smoothedPsiAPCoprime]
    simpa only [modeKernel, modeVolumeX, modeNormConst] using
      quad_progression_error_bound (N := N) (K := K) (d := d) (r := N) hGRH hd hcop hK ha haN hNb hdN

