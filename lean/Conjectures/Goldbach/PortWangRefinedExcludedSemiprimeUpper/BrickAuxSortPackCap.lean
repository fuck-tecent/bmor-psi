import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxSortPackDefs

/- BrickAuxSortPackCap -/
section

/-! Coefficient and support bounds for the high and low parts of the upper
sieve. Adapted from Goldbach-Proofs contributors (Apache-2.0),
PortWangSieveSbbSameBandPairLowerPremise/MarkCap.lean, using
PortWangSieveS1BaseCountLowerPremise/SieveLayers.lean at
535756d182695a46dcc52db63def774131db933d. -/

open Finset WangSieve Dyadic2k.RI
open WangS1.Split (Bounded Length liftSeed)
open Wang2.Pack (Small Capped mul_item)
open scoped Classical
noncomputable section
namespace EXBrick.Sort

variable {test : Multiset ℝ → Prop} {k D N n : ℕ} {θ : ℝ} {P : Finset ℕ}
  {seed : ArithmeticFunction ℝ} {u : Bool}

private lemma sift_data (h : sift u test k D P n ≠ 0) :
    (large k n ↔ u = true) ∧ rosserPermitted P D true n := by
  change (if large k n ↔ u = true then
    outer test k D P n else 0) ≠ 0 at h
  split at h
  · refine ⟨by assumption, ?_⟩
    change Cut.weight (allow k test) P D n ≠ 0 at h
    have h' := (Cut.weight_ne h).2
    change mainRosser P D true n ≠ 0 at h'
    by_contra hh
    exact h' (by rw [rosser_signed_indicator, ite_eq_right hh])
  · exact (h rfl).elim

private lemma sift_sup (hp : ∀ p ∈ P, Nat.Prime p) :
    HasPrimeSupport P (sift u test k D P) := by
  intro n hn
  obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp (sift_data hn).2.1
  have h := Nat.primeFactors_mono hd hne
  rwa [Nat.primeFactors_prod hp] at h

theorem line_small (f : EXBrick.Sort.Frame θ k D P) (u : Bool)
    (hs : Bounded 0 (liftSeed seed)) :
    Small 1 (line u test k D P seed) := by
  have hseed : Small 0 seed := by
    intro n
    have hi := hs n
    change ‖(seed n : ℂ)‖ ≤ _ at hi
    simpa using hi
  apply hseed.times (J := 0)
  intro n
  rw [pow_zero]
  change |if large k n ↔ u = true then outer test k D P n else 0| ≤ 1
  split
  · exact outer_bound f n
  · norm_num

theorem line_unit (f : EXBrick.Sort.Frame θ k D P) (u : Bool)
    (hs : Wang2.Pack.Unit N seed) (hc : ∀ p ∈ P, ¬ p ∣ N) :
    Wang2.Pack.Unit N (line u test k D P seed) := by
  exact hs.times fun _ hn => prime_support_coprime hc (sift_sup f.prime) hn

private lemma line_cap_of (hl : Length k (1/100000) (liftSeed seed)) {a b : ℝ}
    (hcap : ∀ d, sift u test k D P d ≠ 0 → (d:ℝ) ≤ (2^k:ℝ)^a)
    (hab : 1/100000 + a ≤ b) :
    Capped (2^k) b (line u test k D P seed) := by
  intro n hn
  unfold line at hn
  obtain ⟨z,d,rfl,hz,hd⟩ := mul_item hn
  have hz' := hl z (by simpa [liftSeed] using hz)
  refine ⟨by positivity, ?_⟩
  push_cast
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hab)
  rw [Real.rpow_add (by positivity)]
  exact mul_le_mul hz' (hcap d hd) (by positivity) (by positivity)

theorem line_capped (f : EXBrick.Sort.Frame θ k D P) (u : Bool) (hθ : θ ≤ 0.595)
    (hl : Length k (1/100000) (liftSeed seed)) :
    Capped (2^k) 0.595 (line u test k D P seed) := by
  apply line_cap_of hl (a := θ - 1/100000)
  · intro d hd
    have hd' : (d : ℝ) < D := Nat.cast_lt.mpr (sift_data hd).2.2.1
    exact hd'.le.trans f.cost
  · linarith

theorem line_low_capped (f : EXBrick.Sort.Frame θ k D P) (hk : 0 < k)
    (hl : Length k (1/100000) (liftSeed seed)) :
    Wang2.Pack.Capped (2^k) 0.49501 (line false test k D P seed) := by
  apply line_cap_of hl (a := 0.495)
  · intro d hd
    have he := sift_data hd
    have hs : ¬large k d := fun h => Bool.false_ne_true (he.1.mp h)
    have hsum : ∑ p ∈ d.primeFactors, Wang2.Sort.bin k p ≤ 0.495 := by
      change ¬0.495 ≤ ∑ p ∈ d.primeFactors, Wang2.Sort.bin k p at hs
      linarith
    have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
    rw [Nat.primeFactors_prod f.prime] at hsq
    have hprod := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd
      (Nat.mem_divisors.mp he.2.1).1)
    have hpos : (0:ℝ) < 2^k := by positivity
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hsum)
    rw [Real.rpow_sum_of_pos hpos]
    nth_rw 1 [← hprod]
    push_cast
    refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
    intro p hp
    exact JointTenth.Sort.bin_covers hk (f.cap p (sift_sup f.prime d hd hp))
  · linarith

end EXBrick.Sort
end

end
