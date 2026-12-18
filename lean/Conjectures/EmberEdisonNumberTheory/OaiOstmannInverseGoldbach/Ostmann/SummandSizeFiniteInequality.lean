import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopConditions
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.UniformTailStability
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityDetectorDyadicCover
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedShiftResidues
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.NaturalPrimeSupportSieve
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ReciprocalSupportCauchy

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/StableSummandTails.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

noncomputable def tailDefectBudget (a C L : ℝ) : ℝ :=
  20 * Real.log L + 4 * C + 4 * Real.log 2 + 2 * Real.log 4 / a

theorem exists_eventual_stable_summand_tails_at (hsize : PublishedSummandSizeBound)
    {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite) (h : EventuallyPrimeSumset A B)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (C : ℝ) (hM : MertensLowerBound C) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℝ in atTop,
      ∀ hi : ℕ, (hi : ℝ) = Real.exp L →
      a * Real.exp (L / 2) / L ^ 3 ≤ (positiveSummandTail A (summandTailCutoff L) hi).card ∧
      a * Real.exp (L / 2) / L ^ 3 ≤ (negativeSummandTail B (summandTailCutoff L) hi).card ∧
      ∀ (P : Finset ℕ), P ⊆ Nat.primesLE (tailCollisionCutoff L) →
      (∀ p ∈ P, p ≠ 2) → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ (t : ℕ → ℤ),
      (∀ p ∈ P, δ ≤ |residueTestMean (tailSupport A N p) (quadraticResidueTest p (t p))|) →
      ∃ ε : ℕ → ℝ,
        (∑ p ∈ P, Real.log (p : ℝ) / p) - 64 * tailDefectBudget a C L / δ ^ 2 ≤
          ∑ p ∈ stableTailPrimes A B N (summandTailCutoff L) hi P δ, Real.log (p : ℝ) / p ∧
        ∀ p ∈ stableTailPrimes A B N (summandTailCutoff L) hi P δ,
          (ε p = 1 ∨ ε p = -1) ∧
          (p : ℝ) / 3 ≤ (tailSupport A N p).card ∧
          ((tailSupport A N p).card : ℝ) ≤ 2 * p / 3 ∧
          (positiveSummandTail A (summandTailCutoff L) hi).card * (δ / 4) ≤
            ∑ n ∈ positiveSummandTail A (summandTailCutoff L) hi, orientedQuadraticValue ε t n p ∧
          (negativeSummandTail B (summandTailCutoff L) hi).card * (δ / 4) ≤
            ∑ n ∈ negativeSummandTail B (summandTailCutoff L) hi, orientedQuadraticValue (fun p => -ε p) t n p := by
  obtain ⟨a, ha, hlarge⟩ := exists_large_summand_tails hsize hA hB h
  refine ⟨a, ha, ?_⟩
  filter_upwards [hlarge, eventual_tailCollisionCutoff N] with L hlarge hcut
  intro hi hhi
  obtain ⟨hsa, hsb, _, _, _⟩ := hlarge hi hhi
  refine ⟨hsa, hsb, ?_⟩
  intro P hPsub hodd δ hδ hδU t hbias
  let lo := summandTailCutoff L
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := Nat.prime_of_mem_primesLE (hPsub hp)
  have hlo (p : ℕ) (hp : p ∈ P) : N + p ≤ lo :=
    (Nat.add_le_add_left (Nat.le_of_mem_primesLE (hPsub hp)) N).trans hcut.2.2
  have hLp : 0 < L := by linarith [hcut.1]
  have hsa' : a * Real.exp (L / 2) / L ^ 3 ≤ (summandTail A lo hi).card := by
    simpa only [positiveSummandTail_card] using hsa
  have hsb' : a * Real.exp (L / 2) / L ^ 3 ≤ (summandTail B lo hi).card := by
    simpa only [negativeSummandTail_card] using hsb
  have hA₀ : (summandTail A lo hi).Nonempty := by
    apply Finset.card_pos.mp
    have hp : (0 : ℝ) < (summandTail A lo hi).card := (by positivity : 0 < a * Real.exp (L / 2) / L ^ 3).trans_le hsa'
    exact_mod_cast hp
  have hB₀ : (summandTail B lo hi).Nonempty := by
    apply Finset.card_pos.mp
    have hp : (0 : ℝ) < (summandTail B lo hi).card := (by positivity : 0 < a * Real.exp (L / 2) / L ^ 3).trans_le hsb'
    exact_mod_cast hp
  have hbudgetAll := uniform_tail_collision_bound hA hB N lo hi a L C ha hcut.1 hcut.2.1
    hhi hcut.2.2 (fun p hp => hN p (Nat.prime_of_mem_primesLE hp)) hsa' hsb' hM
  have hbudget : (∑ p ∈ P, Real.log (p : ℝ) * tailCollisionDefect A N p
      (summandTail A lo hi) (summandTail B lo hi)
      (fun _ => 1 / ((summandTail A lo hi).card : ℝ))
      (fun _ => 1 / ((summandTail B lo hi).card : ℝ))) ≤ tailDefectBudget a C L := by
    apply le_trans _ hbudgetAll
    apply Finset.sum_le_sum_of_subset_of_nonneg hPsub
    intro p hp _
    apply mul_nonneg (Real.log_natCast_nonneg p)
    apply collisionDefect_nonneg
    · exact tailSupport_nonempty hA N p (Nat.prime_of_mem_primesLE hp).pos
    · exact tailSupport_complement_nonempty hB (Nat.prime_of_mem_primesLE hp).pos
        (hN p (Nat.prime_of_mem_primesLE hp))
    · exact (tailSupport_card_add_complement A N p).le
  exact stable_tail_quadratic_bias hA hB N lo hi P δ (tailDefectBudget a C L)
    hδ hδU hP hodd (fun p hp => hN p (hP p hp)) hlo hA₀ hB₀ t hbias hbudget

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/PrimeCoverageWeight.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

 theorem covered_weight_sum_le (P A B : Finset ℕ) (W : ℕ → ℝ)
    (hW : ∀ n, 0 ≤ W n)
    (hcover : ∀ q ∈ P, ∃ a ∈ A, ∃ b ∈ B, a + b = q) :
    (∑ q ∈ P, W q) ≤ ∑ a ∈ A, ∑ b ∈ B, W (a + b) := by
  let f : ℕ × ℕ → ℕ := fun ab => ab.1 + ab.2
  have hsub : P ⊆ (A ×ˢ B).image f := by
    intro q hq
    obtain ⟨a, ha, b, hb, h⟩ := hcover q hq
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, h⟩
  calc
    _ ≤ ∑ q ∈ (A ×ˢ B).image f, W q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hW q)
    _ ≤ ∑ ab ∈ A ×ˢ B, W (f ab) :=
      Finset.sum_image_le_of_nonneg (fun q _ => hW q)
    _ = _ := Finset.sum_product A B (fun ab => W (f ab))

 theorem smooth_covered_weight_le (P A B : Finset ℕ) (W : ℕ → ℝ) (X : ℝ)
    (hX : 1 ≤ X) (hW : ∀ n, 0 ≤ W n)
    (hP : ∀ q ∈ P, 0 < q ∧ (q : ℝ) ≤ X)
    (hcover : ∀ q ∈ P, ∃ a ∈ A, ∃ b ∈ B, a + b = q) :
    (∑ q ∈ P, Real.log q * W q * primeMeanTest (q / X)) ≤
      Real.log X * ∑ a ∈ A, ∑ b ∈ B, W (a + b) := by
  calc
    _ ≤ ∑ q ∈ P, Real.log X * W q := by
      apply Finset.sum_le_sum
      intro q hq
      have hq0 : (0 : ℝ) < q := by exact_mod_cast (hP q hq).1
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hP q hq).1
      calc
        _ ≤ Real.log q * W q * 1 :=
          mul_le_mul_of_nonneg_left (primeMeanTest_le_one _)
            (mul_nonneg (Real.log_nonneg hq1) (hW q))
        _ ≤ Real.log X * W q := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (Real.log_le_log hq0 (hP q hq).2) (hW q)
    _ = Real.log X * ∑ q ∈ P, W q := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (covered_weight_sum_le P A B W hW hcover)
      (Real.log_nonneg hX)

 theorem EventuallyPrimeSumset.smooth_coverage {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) :
    ∃ N : ℕ, ∀ X : ℝ, 1 ≤ X → 2 * N ≤ X → ∀ W : ℕ → ℝ, (∀ n, 0 ≤ W n) →
      (∑ q ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime,
        Real.log q * W q * primeMeanTest (q / X)) ≤
      Real.log X * ∑ a ∈ summandPrefix A ⌊X⌋₊,
        ∑ b ∈ summandPrefix B ⌊X⌋₊, W (a + b) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  intro X hX hNX W hW
  let P := ((Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime).filter
    (fun q : ℕ => primeMeanTest ((q : ℝ) / X) ≠ 0)
  have hsum : (∑ q ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime,
      Real.log q * W q * primeMeanTest (q / X)) =
      ∑ q ∈ P, Real.log q * W q * primeMeanTest (q / X) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnot
    have ht : primeMeanTest (q / X) = 0 := by simpa only [P, Finset.mem_filter, hq, true_and, not_not] using hnot
    rw [ht, mul_zero]
  rw [hsum]
  apply smooth_covered_weight_le P _ _ W X hX hW
  · intro q hq
    have hh := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    exact ⟨(Finset.mem_Ioc.mp hh).1,
      (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hh).2⟩
  · intro q hq
    obtain ⟨hqP, htest⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqr, hprime⟩ := Finset.mem_filter.mp hqP
    have hqX : q ≤ ⌊X⌋₊ := (Finset.mem_Ioc.mp hqr).2
    have hmem : (q : ℝ) / X ∈ Set.Icc (5 / 8 : ℝ) (7 / 8) := by
      by_contra hout
      exact htest (primeMeanTest_zero_outside _ hout)
    have hqN : N ≤ q := by
      have hh := (le_div_iff₀ (show 0 < X by linarith)).mp hmem.1
      have : (N : ℝ) ≤ q := by linarith
      exact_mod_cast this
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sumset.mp ((hN q hqN).mpr hprime)
    exact ⟨a, (mem_summandPrefix A _ _).mpr ⟨ha, by omega⟩,
      b, (mem_summandPrefix B _ _).mpr ⟨hb, by omega⟩, hab⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FixedShiftSieveBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem finiteShiftAllowed_weight (B : Finset ℕ) (p : ℕ) [NeZero p]
    (hB : ∀ b ∈ B, b < p) (hcard : B.card < p) :
    (finiteShiftAllowed B p).Nonempty ∧
      (p : ℝ) / (finiteShiftAllowed B p).card - 1 =
        (B.card : ℝ) / ((p : ℝ) - B.card) := by
  have hsum := finiteShiftAllowed_card B p hB
  have hpos : 0 < (finiteShiftAllowed B p).card := by omega
  have hposR : (0 : ℝ) < (finiteShiftAllowed B p).card := by exact_mod_cast hpos
  have hsumR : ((finiteShiftAllowed B p).card : ℝ) + B.card = p := by exact_mod_cast hsum
  have hd : (0 : ℝ) < (p : ℝ) - B.card := by linarith
  refine ⟨Finset.card_pos.mp hpos, ?_⟩
  field_simp
  nlinarith

 theorem fixed_shift_sieve_bound {M Q : ℕ} (B P : Finset ℕ)
    (hM : 1 ≤ M) (hQ : 1 ≤ Q) (A : Finset (Fin M)) (hA : A.Nonempty)
    (hP : ∀ p ∈ P, p.Prime) (hPQ : ∀ p ∈ P, p ≤ Q) (hB : ∀ p ∈ P, ∀ b ∈ B, b < p)
    (hcard : ∀ p ∈ P, B.card < p)
    (hlarge : ∀ a ∈ A, Q < a.val)
    (hprime : ∀ a ∈ A, ∀ b ∈ B, (a.val + b).Prime) :
    (∑ U ∈ boundedSieveSubsets P Q,
      ∏ p ∈ U, (B.card : ℝ) / ((p : ℝ) - B.card)) ≤
        ((M : ℝ) + (Q : ℝ) ^ 2) / A.card := by
  have hS (p : ℕ) (hp : p ∈ P) : (finiteShiftAllowed B p).Nonempty := by
    let : NeZero p := ⟨(hP p hp).ne_zero⟩
    exact (finiteShiftAllowed_weight B p (hB p hp)
      (hcard p hp)).1
  have h := prime_set_support_sieve P hP
    (finiteShiftAllowed B) hS hQ hM A hA 0 (by
      intro a ha p hp
      let : NeZero p := ⟨(hP p hp).ne_zero⟩
      have hpQ := hPQ p hp
      simpa only [zero_add, Int.cast_natCast] using
        finiteShiftAllowed_mem_of_prime B p a.val (hP p hp)
          (lt_of_le_of_lt hpQ (hlarge a ha)) (hprime a ha))
  convert h using 1
  apply Finset.sum_congr rfl
  intro U hU
  apply Finset.prod_congr rfl
  intro p hp
  have hpP := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 hp
  let : NeZero p := ⟨(hP p hpP).ne_zero⟩
  exact (finiteShiftAllowed_weight B p (hB p hpP) (hcard p hpP)).2.symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SummandSizeFiniteInequality.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem EventuallyPrimeSumset.summand_size_finite_inequality {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hB : B.Nonempty) :
    ∃ N₀ : ℕ, ∀ X Q Y : ℕ, ∀ P : Finset ℕ, ∀ ell : ℝ,
      1 ≤ Q → 1 ≤ Y → 0 ≤ ell →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ Q) →
      (∀ p ∈ P, ell ≤ Real.log (p : ℝ)) →
      (summandTail A (N₀ + Q) X).Nonempty → (summandPrefix B Y).Nonempty →
      ((summandTail A (N₀ + Q) X).card : ℝ) * (ell * (P.card : ℝ) ^ 2) ≤
        (Q : ℝ) * (((X + 1 : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
          (Real.log (Y : ℝ) + (1 / ((summandPrefix B Y).card : ℝ)) *
            ∑ p ∈ P, Real.log (p : ℝ)) := by
  obtain ⟨N₀, hN⟩ := h.tail_full_support_prime_sieve
  refine ⟨N₀, ?_⟩
  intro X Q Y P ell hQ hY hell hP hPQ hlog hU hV
  let m : ℝ := (summandTail A (N₀ + Q) X).card
  let R : ℝ := ((X + 1 : ℕ) : ℝ) + (Q : ℝ) ^ 2
  let H : ℝ := ∑ p ∈ P, Real.log (p : ℝ) / ((occupiedResidues B p).card : ℝ)
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hU.card_pos
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hq : 0 ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hcs := occupied_support_cauchy B hB P hP (Q : ℝ) (R / m) ell hq
    (div_nonneg hR hm.le) hell (fun p hp => by exact_mod_cast hPQ p hp) hlog
    (hN X Q P hQ hP hPQ hU)
  have hcol := summandPrefix_occupied_bound B P Y hY hV hP
  have hmcs := mul_le_mul_of_nonneg_left hcs hm.le
  have heq : m * ((Q : ℝ) * (R / m) * H) = (Q : ℝ) * R * H := by
    field_simp
  change m * (ell * (P.card : ℝ) ^ 2) ≤ _
  change m * (ell * (P.card : ℝ) ^ 2) ≤ m * ((Q : ℝ) * (R / m) * H) at hmcs
  rw [heq] at hmcs
  exact hmcs.trans (mul_le_mul_of_nonneg_left hcol (mul_nonneg hq hR))

end Ostmann

end OAI

end
