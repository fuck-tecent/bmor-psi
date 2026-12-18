import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ReciprocalSupportCauchy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedShiftResidues
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MainWithoutAdditiveSieve
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MertensFromProgression
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SummandSizeFiniteInequality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.NaturalPrimeSupportSieve
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ProgressionPrincipalPNT
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FixedShiftMertensWeights.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Classical BigOperators

noncomputable def fixedShiftPrimeSet (p₀ R : ℕ) : Finset ℕ :=
  Nat.primesLE R \ Nat.primesLE p₀

 theorem mem_fixedShiftPrimeSet {p₀ R p : ℕ} :
    p ∈ fixedShiftPrimeSet p₀ R ↔ p.Prime ∧ p₀ < p ∧ p ≤ R := by
  simp only [fixedShiftPrimeSet, Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpR, hp⟩, hnot⟩
    have hn : ¬ p ≤ p₀ := fun hh => hnot ⟨hh, hp⟩
    exact ⟨hp, by omega, hpR⟩
  · rintro ⟨hp, hlo, hhi⟩
    exact ⟨⟨hhi, hp⟩, by omega⟩

 theorem fixedShiftPrimeSet_harmonic_lower (p₀ : ℕ) :
    ∃ C : ℝ, ∀ R : ℕ, max 2 p₀ ≤ R →
      Real.log (Real.log (R : ℝ)) - C ≤
        ∑ p ∈ fixedShiftPrimeSet p₀ R, 1 / (p : ℝ) := by
  let D := |1 - Real.log (Real.log 2)| +
    (2 * actualProgressionInput.mertensConstant + Real.log 2) / Real.log 2
  have hH : MertensHarmonicEstimate D := actualProgressionInput.mertens.harmonic
  refine ⟨D + ∑ p ∈ Nat.primesLE p₀, 1 / (p : ℝ), ?_⟩
  intro R hR
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
  have hpR : p₀ ≤ R := (le_max_right _ _).trans hR
  have hsub : Nat.primesLE p₀ ⊆ Nat.primesLE R := by
    intro p hp
    obtain ⟨hpp, hpprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpp.trans hpR, hpprime⟩
  have hs := Finset.sum_sdiff (f := fun p : ℕ => 1 / (p : ℝ)) hsub
  have hb := (abs_le.mp (hH R hR2)).1
  simp only [← one_div] at hb
  change (∑ p ∈ fixedShiftPrimeSet p₀ R, 1 / (p : ℝ)) +
    (∑ p ∈ Nat.primesLE p₀, 1 / (p : ℝ)) = _ at hs
  linarith

 theorem fixedShiftPrimeSet_log_upper (p₀ R : ℕ) (hR : 1 ≤ R) :
    (∑ p ∈ fixedShiftPrimeSet p₀ R, Real.log (p : ℝ) / p) ≤
      Real.log (R : ℝ) + actualProgressionInput.mertensConstant := by
  apply le_trans _ (actualProgressionInput.mertens.upper R hR)
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
  intro p hp _
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))
    (Nat.cast_nonneg p)

 theorem fixed_shift_euler_power_lower (p₀ j : ℕ) (hj : j ≤ p₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, max 2 p₀ ≤ R →
      c * Real.log (R : ℝ) ^ j ≤
        ∏ p ∈ fixedShiftPrimeSet p₀ R, (p : ℝ) / ((p : ℝ) - j) := by
  obtain ⟨C, hC⟩ := fixedShiftPrimeSet_harmonic_lower p₀
  refine ⟨Real.exp (-(j : ℝ) * C), Real.exp_pos _, ?_⟩
  intro R hR
  apply fixed_shift_euler_log_lower _ j R C
  · exact_mod_cast (show 1 < R from lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hR))
  · intro p hp
    exact_mod_cast lt_of_le_of_lt hj (mem_fixedShiftPrimeSet.mp hp).2.1
  · exact hC R hR

 theorem fixed_shift_weight_at_power (p₀ j : ℕ) (hj : 1 ≤ j) (hjp : j ≤ p₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop,
      c * Real.log (R : ℝ) ^ j ≤
        ∑ U ∈ boundedSieveSubsets (fixedShiftPrimeSet p₀ R) (R ^ (10 * j)),
          ∏ p ∈ U, (j : ℝ) / ((p : ℝ) - j) := by
  obtain ⟨c, hc, hweight⟩ := fixed_shift_euler_power_lower p₀ j hjp
  refine ⟨c / 2, by positivity, ?_⟩
  have hlog : ∀ᶠ R : ℕ in atTop, actualProgressionInput.mertensConstant ≤ Real.log (R : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [hlog, eventually_ge_atTop (max 2 p₀)] with R hlog hR
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
  have hR1 : 1 ≤ R := by omega
  have hprod : ∀ p ∈ fixedShiftPrimeSet p₀ R, (j : ℝ) < p := by
    intro p hp
    exact_mod_cast lt_of_le_of_lt hjp (mem_fixedShiftPrimeSet.mp hp).2.1
  have hQ : 2 ≤ R ^ (10 * j) := by
    have he : 1 ≤ 10 * j := by omega
    exact hR2.trans (Nat.le_self_pow (by omega : 10 * j ≠ 0) R)
  have hlogR : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR1)
  have hlogQ : Real.log (R ^ (10 * j) : ℕ) = (10 * (j : ℝ)) * Real.log R := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  have hmean : (j : ℝ) * (∑ p ∈ fixedShiftPrimeSet p₀ R, Real.log (p : ℝ) / p) ≤
      Real.log (R ^ (10 * j) : ℕ) / 2 := by
    have hu := mul_le_mul_of_nonneg_left (fixedShiftPrimeSet_log_upper p₀ R hR1)
      (Nat.cast_nonneg (α := ℝ) j)
    rw [hlogQ]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hlogR]
  have hb := fixed_shift_bounded_weight (fixedShiftPrimeSet p₀ R) j (R ^ (10 * j))
    (Nat.cast_nonneg j) hQ hprod hmean
  have hcR := hweight R hR
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FixedShiftPowerCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Classical BigOperators

 theorem fixed_shift_power_count (B : Finset ℕ) (hB : B.Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ M : ℕ, 1 ≤ M →
      ∀ A : Finset (Fin M), A.Nonempty →
      (∀ a ∈ A, R ^ (10 * B.card) < a.val) →
      (∀ a ∈ A, ∀ b ∈ B, (a.val + b).Prime) →
      (A.card : ℝ) * Real.log (R : ℝ) ^ B.card ≤
        C * ((M : ℝ) + ((R ^ (10 * B.card) : ℕ) : ℝ) ^ 2) := by
  let p₀ := max (B.sup id) B.card
  have hj : 1 ≤ B.card := hB.card_pos
  have hjp : B.card ≤ p₀ := le_max_right _ _
  obtain ⟨c, hc, hweights⟩ := fixed_shift_weight_at_power p₀ B.card hj hjp
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  filter_upwards [hweights, eventually_ge_atTop (2 : ℕ)] with R hR hR2
  intro M hM A hA hlarge hprime
  have hRQ : R ≤ R ^ (10 * B.card) := Nat.le_self_pow (by omega) R
  have hQ : 1 ≤ R ^ (10 * B.card) := (by omega : 1 ≤ R).trans hRQ
  have hP : ∀ p ∈ fixedShiftPrimeSet p₀ R, p.Prime :=
    fun p hp => (mem_fixedShiftPrimeSet.mp hp).1
  have hPQ : ∀ p ∈ fixedShiftPrimeSet p₀ R, p ≤ R ^ (10 * B.card) :=
    fun p hp => (mem_fixedShiftPrimeSet.mp hp).2.2.trans hRQ
  have hb : ∀ p ∈ fixedShiftPrimeSet p₀ R, ∀ b ∈ B, b < p := by
    intro p hp b hb
    have hb0 : b ≤ p₀ := (Finset.le_sup (f := id) hb).trans (le_max_left _ _)
    exact hb0.trans_lt (mem_fixedShiftPrimeSet.mp hp).2.1
  have hbc : ∀ p ∈ fixedShiftPrimeSet p₀ R, B.card < p :=
    fun p hp => hjp.trans_lt (mem_fixedShiftPrimeSet.mp hp).2.1
  have hsieve := fixed_shift_sieve_bound B (fixedShiftPrimeSet p₀ R) hM hQ A hA
    hP hPQ hb hbc hlarge hprime
  have hbound := hR.trans hsieve
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hmul := (le_div_iff₀ hAc).mp hbound
  rw [mul_comm c⁻¹ _, ← div_eq_mul_inv]
  apply (le_div_iff₀ hc).mpr
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FixedShiftTailCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Classical BigOperators

 theorem fixed_shift_tail_count (B : Finset ℕ) (hB : B.Nonempty) (C : Set ℕ)
    (N₀ : ℕ) (hprime : ∀ a ∈ C, N₀ ≤ a → ∀ b ∈ B, (a + b).Prime) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let Q := Nat.nthRoot (20 * B.card) N ^ (10 * B.card)
      ((summandTail C (Q + N₀) N).card : ℝ) * Real.log (N : ℝ) ^ B.card ≤ D * N := by
  obtain ⟨D, hD, hcount⟩ := fixed_shift_power_count B hB
  let k := 20 * B.card
  have hk : k ≠ 0 := by dsimp [k]; have := hB.card_pos; omega
  let F : ℝ := (2 * (k : ℝ)) ^ B.card
  have hF : 0 < F := by dsimp [F]; exact pow_pos (by exact_mod_cast (by omega : 0 < 2 * k)) _
  refine ⟨3 * F * D, by positivity, ?_⟩
  have hRcount := (nthRoot_tendsto k hk).eventually hcount
  have hRlarge := (nthRoot_tendsto k hk).eventually (eventually_ge_atTop 2)
  filter_upwards [hRcount, hRlarge, eventually_ge_atTop (2 : ℕ)] with N hN hR hN2
  dsimp only
  let R := Nat.nthRoot k N
  let Q := R ^ (10 * B.card)
  let U := summandTail C (Q + N₀) N
  have hNU : ∀ a ∈ U, a ≤ N := fun a ha => (mem_summandTail C (Q + N₀) N a).mp ha |>.2.2
  let V := naturalIntervalSet U N
  have hcard : V.card = U.card := naturalIntervalSet_card U N hNU
  have hQsq : Q ^ 2 ≤ N := fixedShiftRoot_square_cutoff B.card N hB.card_pos
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogR : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
  have hlog := nthRoot_log_comparison k N hk hN2 hR
  have hpow := pow_le_pow_left₀ hlogN hlog B.card
  rw [mul_pow] at hpow
  change Real.log (N : ℝ) ^ B.card ≤ F * Real.log (R : ℝ) ^ B.card at hpow
  by_cases hU : U.Nonempty
  · have hV : V.Nonempty := by rw [← Finset.card_pos, hcard]; exact hU.card_pos
    have hb := hN (N + 1) (by omega) V hV (by
      intro a ha
      have := (mem_summandTail C (Q + N₀) N a.val).mp (mem_naturalIntervalSet.mp ha)
      change Q < a.val
      omega) (by
      intro a ha b hb
      obtain ⟨haC, hlarge, _⟩ := (mem_summandTail C (Q + N₀) N a.val).mp
        (mem_naturalIntervalSet.mp ha)
      exact hprime a.val haC (by omega) b hb)
    rw [hcard] at hb
    change (U.card : ℝ) * Real.log (R : ℝ) ^ B.card ≤ D *
      (((N + 1 : ℕ) : ℝ) + (Q : ℝ) ^ 2) at hb
    have hsquare : (Q : ℝ) ^ 2 ≤ N := by exact_mod_cast hQsq
    have hb' : (U.card : ℝ) * Real.log (R : ℝ) ^ B.card ≤ D * (3 * (N : ℝ)) := by
      have hNpos : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      push_cast at hb
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) U.card)
    have hf := mul_le_mul_of_nonneg_left hb' hF.le
    change (U.card : ℝ) * Real.log (N : ℝ) ^ B.card ≤ _
    nlinarith
  · have hzero : U.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hU)
    change (U.card : ℝ) * Real.log (N : ℝ) ^ B.card ≤ _
    rw [hzero, Nat.cast_zero, zero_mul]
    positivity

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FixedShiftCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Classical BigOperators

 theorem fixed_shift_count (B : Finset ℕ) (hB : B.Nonempty) (C : Set ℕ)
    (N₀ : ℕ) (hprime : ∀ a ∈ C, N₀ ≤ a → ∀ b ∈ B, (a + b).Prime) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ N : ℕ in atTop,
      ((summandPrefix C N).card : ℝ) ≤ E * N / Real.log (N : ℝ) ^ B.card := by
  obtain ⟨D, hD, htail⟩ := fixed_shift_tail_count B hB C N₀ hprime
  have hsmall := tendsto_natCast_atTop_atTop.eventually
    (sqrt_log_power_initial_small B.card (N₀ : ℝ) (Nat.cast_nonneg N₀))
  refine ⟨D + 1, by positivity, ?_⟩
  filter_upwards [htail, hsmall, eventually_ge_atTop (2 : ℕ)] with N ht hs hN
  let Q := Nat.nthRoot (20 * B.card) N ^ (10 * B.card)
  change ((summandTail C (Q + N₀) N).card : ℝ) * Real.log (N : ℝ) ^ B.card ≤ D * N at ht
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hQsq : Q ^ 2 ≤ N := fixedShiftRoot_square_cutoff B.card N hB.card_pos
  have hQsqrt : (Q : ℝ) ≤ Real.sqrt (N : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hQsq
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL : 0 < Real.log (N : ℝ) ^ B.card := pow_pos hl _
  have hremoved : ((Q : ℝ) + N₀ + 1) * Real.log (N : ℝ) ^ B.card ≤ N := by
    calc
      _ ≤ (Real.sqrt (N : ℝ) + N₀ + 1) * Real.log (N : ℝ) ^ B.card := by
        gcongr
      _ ≤ _ := hs
  have hcard : ((summandPrefix C N).card : ℝ) ≤
      ((Q : ℝ) + N₀ + 1) + (summandTail C (Q + N₀) N).card := by
    exact_mod_cast summandPrefix_card_le_initial_add_tail C (Q + N₀) N
  have hm := mul_le_mul_of_nonneg_right hcard hL.le
  apply (le_div_iff₀ hL).mpr
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SummandLogarithmicUpper.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

 theorem EventuallyPrimeSumset.summand_logarithmic_upper {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hB : B.Infinite) (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ((summandPrefix A N).card : ℝ) ≤ C * N / Real.log (N : ℝ) ^ j := by
  obtain ⟨T, hTB, hcard⟩ := hB.exists_subset_card_eq j
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨N₀, hN⟩ := h.prime_add
  obtain ⟨C, hC, hbound⟩ := fixed_shift_count T hT A N₀ (by
    intro a ha hNa b hb
    exact hN a ha b (hTB hb) (by omega))
  refine ⟨C, hC, ?_⟩
  simpa only [hcard] using hbound

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SummandSizePrimeBand.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Classical BigOperators

 theorem actual_theta_relative_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| ≤ ε * x := by
  let P := actualProgressionInput
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 P.decay P.decay_pos).comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  simp only [Real.rpow_zero, one_mul, Function.comp_def] at ht
  have hCt := ht.const_mul P.errorConstant
  rw [mul_zero] at hCt
  have hsmall := hCt.eventually_lt_const hε
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℝ)] with x he hx
  have hbound := P.principal_theta_bound x hx
  have hm := mul_le_mul_of_nonneg_right he.le (by linarith : 0 ≤ x)
  nlinarith

noncomputable def sizePrimeBand (Q : ℕ) : Finset ℕ := Nat.primesLE (2 * Q) \ Nat.primesLE Q

 theorem mem_sizePrimeBand {Q p : ℕ} :
    p ∈ sizePrimeBand Q ↔ p.Prime ∧ Q < p ∧ p ≤ 2 * Q := by
  simp only [sizePrimeBand, Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hle, hp⟩, hnot⟩
    have hn : ¬ p ≤ Q := fun hh => hnot ⟨hh, hp⟩
    exact ⟨hp, by omega, hle⟩
  · rintro ⟨hp, hlo, hhi⟩
    exact ⟨⟨hhi, hp⟩, by omega⟩

 theorem sizePrimeBand_log_sum (Q : ℕ) :
    (∑ p ∈ sizePrimeBand Q, Real.log (p : ℝ)) =
      Chebyshev.theta (2 * Q : ℕ) - Chebyshev.theta Q := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  have hsub : Nat.primesLE Q ⊆ Nat.primesLE (2 * Q) := by
    intro p hp
    obtain ⟨hpQ, hpprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega, hpprime⟩
  simpa only [sizePrimeBand] using
    eq_sub_of_add_eq (Finset.sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ)) hsub)

 theorem sizePrimeBand_eventual_bounds :
    ∀ᶠ Q : ℕ in atTop, 2 ≤ Q ∧
      (Q : ℝ) / (4 * Real.log (2 * Q)) ≤ (sizePrimeBand Q).card ∧
      (∑ p ∈ sizePrimeBand Q, Real.log (p : ℝ)) ≤ 3 * Q := by
  have ht := actual_theta_relative_small (by norm_num : (0 : ℝ) < 1 / 4)
  have htN := tendsto_natCast_atTop_atTop.eventually ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp htN
  filter_upwards [eventually_ge_atTop (max N 2)] with Q hQ
  have hQ2 : 2 ≤ Q := (le_max_right _ _).trans hQ
  have hQN : N ≤ Q := (le_max_left _ _).trans hQ
  have hQp : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have h1 := hN Q hQN
  have h2 := hN (2 * Q) (by omega)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h2
  have hmass : (Q : ℝ) / 4 ≤ ∑ p ∈ sizePrimeBand Q, Real.log (p : ℝ) := by
    rw [sizePrimeBand_log_sum]
    push_cast
    rw [abs_le] at h1 h2
    nlinarith
  have hupper : (∑ p ∈ sizePrimeBand Q, Real.log (p : ℝ)) ≤ 3 * Q := by
    rw [sizePrimeBand_log_sum]
    push_cast
    rw [abs_le] at h1 h2
    nlinarith
  have hcount : (∑ p ∈ sizePrimeBand Q, Real.log (p : ℝ)) ≤
      (sizePrimeBand Q).card * Real.log (2 * Q) := by
    calc
      _ ≤ ∑ _p ∈ sizePrimeBand Q, Real.log (2 * (Q : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hmem := mem_sizePrimeBand.mp hp
        exact Real.log_le_log (by exact_mod_cast hmem.1.pos) (by exact_mod_cast hmem.2.2)
      _ = _ := by simp
  have hl : 0 < Real.log (2 * (Q : ℝ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * Q))
  refine ⟨hQ2, ?_, hupper⟩
  apply (div_le_iff₀ (by positivity : 0 < 4 * Real.log (2 * (Q : ℝ)))).mpr
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SummandCoverageLower.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Classical BigOperators

 theorem EventuallyPrimeSumset.prime_coverage_card {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) :
    ∃ N₀ : ℕ, ∀ N : ℕ,
      (Nat.primesLE N).card ≤ N₀ + (summandPrefix A N).card * (summandPrefix B N).card := by
  obtain ⟨N₀, hN⟩ := h
  refine ⟨N₀, ?_⟩
  intro N
  let U := (Nat.primesLE N).filter fun p => N₀ ≤ p
  let V := (Nat.primesLE N).filter fun p => ¬ N₀ ≤ p
  have hV : V.card ≤ N₀ := by
    have hsub : V ⊆ Finset.range N₀ := by
      intro p hp
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega)
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hU : U.card ≤ (summandPrefix A N).card * (summandPrefix B N).card := by
    have hsub : U ⊆ ((summandPrefix A N) ×ˢ (summandPrefix B N)).image (fun ab => ab.1 + ab.2) := by
      intro p hp
      obtain ⟨hpN, hpprime⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
      obtain ⟨a, ha, b, hb, hab⟩ :=
        mem_sumset.mp ((hN p (Finset.mem_filter.mp hp).2).mpr hpprime)
      refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨?_, ?_⟩, hab⟩
      · exact (mem_summandPrefix A N a).mpr ⟨ha, by omega⟩
      · exact (mem_summandPrefix B N b).mpr ⟨hb, by omega⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_product _ _))
  have hsplit := Finset.card_filter_add_card_filter_not (s := Nat.primesLE N) (fun p => N₀ ≤ p)
  change U.card + V.card = (Nat.primesLE N).card at hsplit
  omega

 theorem EventuallyPrimeSumset.coverage_product_lower {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) / (4 * Real.log (N : ℝ)) ≤
      ((summandPrefix A N).card : ℝ) * (summandPrefix B N).card := by
  obtain ⟨N₀, hcoverage⟩ := h.prime_coverage_card
  have htheta := tendsto_natCast_atTop_atTop.eventually
    (actual_theta_relative_small (by norm_num : (0 : ℝ) < 1 / 2))
  have hsmall := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).const_mul_left
    (N₀ : ℝ)).bound (by norm_num : (0 : ℝ) < 1 / 4)
  have hsmallN := tendsto_natCast_atTop_atTop.eventually hsmall
  filter_upwards [htheta, hsmallN, eventually_ge_atTop (2 : ℕ)] with N hθ hs hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hNp : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have herr : (N₀ : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) / 4 := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hNp,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N₀) hlog.le), one_div, div_eq_mul_inv, one_mul, mul_comm] using hs
  have hsum : Chebyshev.theta (N : ℝ) ≤ (Nat.primesLE N).card * Real.log (N : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    calc
      _ ≤ ∑ _p ∈ Nat.primesLE N, Real.log (N : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        exact Real.log_le_log (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos)
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).1)
      _ = _ := by simp
  have hc : ((Nat.primesLE N).card : ℝ) ≤ N₀ +
      ((summandPrefix A N).card : ℝ) * (summandPrefix B N).card := by exact_mod_cast hcoverage N
  have hmul := mul_le_mul_of_nonneg_right hc hlog.le
  rw [abs_le] at hθ
  apply (div_le_iff₀ (by positivity : 0 < 4 * Real.log (N : ℝ))).mpr
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SummandLogarithmicLower.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

 theorem EventuallyPrimeSumset.summand_logarithmic_lower {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * Real.log (N : ℝ) ^ k ≤ ((summandPrefix A N).card : ℝ) := by
  obtain ⟨C, hC, hupper⟩ := h.symm.summand_logarithmic_upper hA (k + 1) (by omega)
  refine ⟨1 / (4 * C), by positivity, ?_⟩
  filter_upwards [hupper, h.coverage_product_lower, eventually_ge_atTop (2 : ℕ)]
    with N hu hl hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let a : ℝ := (summandPrefix A N).card
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hx : (N : ℝ) / (4 * Real.log (N : ℝ)) ≤
      a * (C * N / Real.log (N : ℝ) ^ (k + 1)) :=
    hl.trans (mul_le_mul_of_nonneg_left hu ha)
  simp only [← mul_div_assoc] at hx
  have hy := (div_le_div_iff₀ (by positivity : 0 < 4 * Real.log (N : ℝ))
    (pow_pos hlog (k + 1))).mp hx
  have hz : ((N : ℝ) * Real.log (N : ℝ)) * Real.log (N : ℝ) ^ k ≤
      ((N : ℝ) * Real.log (N : ℝ)) * (4 * C * a) := by
    calc
      _ = (N : ℝ) * Real.log (N : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ _ := hy
      _ = _ := by ring
  have hh := (mul_le_mul_iff_right₀ (mul_pos hNp hlog)).mp hz
  change (1 / (4 * C)) * Real.log (N : ℝ) ^ k ≤ a
  rw [one_div, inv_mul_eq_div]
  exact (div_le_iff₀ (by positivity : 0 < 4 * C)).mpr (by nlinarith [hh])

end Ostmann

end OAI

end
