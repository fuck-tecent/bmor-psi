import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhBase

/-!
# Fouvry–Iwaniec (1997): Pillar 3 — GRH Type II Bilinear Dispersion Theorem

Assembles `typeII_grh_buchstab_bound` by summing `box_siftedSumDiv_upper` over the geometric
box partition `geomGrid (z0 - 1)` covering `[z0, z1)` with `z0 = ⌊X^{8/100}⌋₊`,
`z1 = ⌊X^{496/1000}⌋₊`, and `X' = X + X / 25000`.
-/

open scoped BigOperators Classical
open Filter Topology ArithmeticFunction GaussianChen

namespace FouvryIwaniec1997

/-- Global Mertens bound on the summed inverse Gaussian norms across all geometric boxes `j < J`. -/
private lemma typeII_mertens_Z_sum (X a z1 J : ℕ) (Cup Cmert : ℝ)
    (hCup : 0 < Cup) (hCmert : 0 < Cmert)
    (hmert : ∀ (x y : ℕ), 2 ≤ x → x ≤ y →
      |(∑ π ∈ gPrimeAnnulus x y, (1 : ℝ) / (gnorm π : ℝ)) -
        Real.log (Real.log (y : ℝ) / Real.log (x : ℝ))| ≤ Cmert / Real.log (x : ℝ))
    (hX_100k : 100000 ≤ X) (ha_1M : 1000000 ≤ a)
    (ha_ge_pow : (X : ℝ) ^ (7 / 100 : ℝ) ≤ (a : ℝ))
    (hz1_le_pow : (z1 : ℝ) ≤ (X : ℝ) ^ (496 / 1000 : ℝ))
    (hNJ_le_2z1 : geomGrid a J ≤ 2 * z1)
    (he2a : (1000000 : ℝ) * (Cup + Cmert + 1) / Real.log (X : ℝ) ≤ 1 / 10000)
    (he2b : (1000 : ℝ) ≤ Real.log (X : ℝ))
    (he4 : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 224000 : ℝ)) :
    ∑ j ∈ Finset.range J, ∑ z ∈ oddEvenPrimes (geomGrid a j) (geomGrid a (j + 1)),
      (1 : ℝ) / (gnorm z : ℝ) ≤ 10 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hNJ_ge_a : a ≤ geomGrid a J := by have := geomGrid_ge a J; omega
  let Z : ℕ → Finset GaussianInt := fun j => oddEvenPrimes (geomGrid a j) (geomGrid a (j + 1))
  have hZ_disj : ∀ j1 ∈ Finset.range J, ∀ j2 ∈ Finset.range J, j1 ≠ j2 → Disjoint (Z j1) (Z j2) := by
    intro j1 _ j2 _ hne
    rw [Finset.disjoint_left]; intro z h1 h2
    have hi1 := mem_oddEvenPrimes.1 h1; have hi2 := mem_oddEvenPrimes.1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : geomGrid a (j1 + 1) ≤ geomGrid a j2 := (geomGrid_strictMono a).monotone (by omega); omega
    · have : geomGrid a (j2 + 1) ≤ geomGrid a j1 := (geomGrid_strictMono a).monotone (by omega); omega
  have hZ_sub : (Finset.range J).biUnion Z ⊆ oddEvenPrimes a (geomGrid a J) := by
    refine Finset.biUnion_subset.2 fun j hj z hz => ?_
    have hjlt := Finset.mem_range.1 hj
    have hzi := mem_oddEvenPrimes.1 hz
    have ha_le : a ≤ geomGrid a j := by have := geomGrid_ge a j; omega
    have hNJ : geomGrid a (j + 1) ≤ geomGrid a J := (geomGrid_strictMono a).monotone (by omega)
    exact mem_oddEvenPrimes.2 ⟨hzi.1, by omega, by omega, hzi.2.2.2.1, hzi.2.2.2.2⟩
  change ∑ j ∈ Finset.range J, ∑ z ∈ Z j, (1 : ℝ) / (gnorm z : ℝ) ≤ 10
  rw [← Finset.sum_biUnion hZ_disj]
  have h1 : ∑ z ∈ (Finset.range J).biUnion Z, (1 : ℝ) / (gnorm z : ℝ) ≤
      ∑ z ∈ oddEvenPrimes a (geomGrid a J), (1 : ℝ) / (gnorm z : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hZ_sub (fun _ _ _ => by positivity)
  have h2 := sum_oddEvenPrimes_inv_gnorm_le a (geomGrid a J) (by omega) hNJ_ge_a
  have h3 := (abs_le.1 (hmert a (geomGrid a J + 1) (by omega) (by omega))).2
  have hlog_a : (7 / 100 : ℝ) * Real.log (X : ℝ) ≤ Real.log (a : ℝ) := by
    have := Real.log_le_log (by positivity) ha_ge_pow; rwa [Real.log_rpow hXpos] at this
  have hlog_NJ : Real.log ((geomGrid a J + 1 : ℕ) : ℝ) ≤ (55 / 100 : ℝ) * Real.log (X : ℝ) := by
    have hle : ((geomGrid a J + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (55 / 100 : ℝ) := by
      have h4 : (4 : ℝ) ≤ (X : ℝ) ^ (54 / 1000 : ℝ) :=
        he4.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      have hmul : (X : ℝ) ^ (496 / 1000 : ℝ) * (X : ℝ) ^ (54 / 1000 : ℝ) = (X : ℝ) ^ (55 / 100 : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      have hNJ2 : ((geomGrid a J + 1 : ℕ) : ℝ) ≤ 2 * (z1 : ℝ) + 1 := by exact_mod_cast (show geomGrid a J + 1 ≤ 2 * z1 + 1 by omega)
      have h1pow : (1 : ℝ) ≤ (X : ℝ) ^ (496 / 1000 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
      nlinarith [hz1_le_pow]
    calc Real.log ((geomGrid a J + 1 : ℕ) : ℝ) ≤ Real.log ((X : ℝ) ^ (55 / 100 : ℝ)) :=
            Real.log_le_log (by positivity) hle
      _ = (55 / 100 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hXpos _
  have hratio : Real.log ((geomGrid a J + 1 : ℕ) : ℝ) / Real.log (a : ℝ) ≤ 8 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hlog8 : Real.log 8 ≤ 21 / 10 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  have herr_m : Cmert / Real.log (a : ℝ) ≤ 1 / 10 := by
    have h1' : Cmert / Real.log (a : ℝ) ≤ Cmert / ((7 / 100 : ℝ) * Real.log (X : ℝ)) :=
      div_le_div_of_nonneg_left hCmert.le (by linarith) hlog_a
    have h2' : Cmert / ((7 / 100 : ℝ) * Real.log (X : ℝ)) ≤ 1000000 * (Cup + Cmert + 1) / Real.log (X : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hlogX_pos]; nlinarith [hCup, hCmert, hlogX_pos]
    linarith [he2a]
  have hll : Real.log (Real.log ((geomGrid a J + 1 : ℕ) : ℝ) / Real.log (a : ℝ)) ≤ 21 / 10 :=
    (Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < geomGrid a J + 1))) (by linarith)) hratio).trans hlog8
  linarith

set_option maxHeartbeats 800000 in
/-- Main-term cleanup: replaces `(zs j - 1)/(zs j - 2)` by `1` and trims `[z1, geomGrid a J]`
with total error `≤ (1 / 1000) * (X / log X)`. -/
private lemma typeII_main_term_sum (X z0 z1 J : ℕ) (zs : ℕ → ℕ) (Cup Cmert : ℝ)
    (hCup : 0 < Cup) (hCmert : 0 < Cmert)
    (hZ_up : ∀ (N0 N1 : ℕ), 16 ≤ N0 → N0 < N1 →
      ((oddEvenPrimes N0 N1).card : ℝ) * Real.log (N0 : ℝ) ≤
        2 * ((N1 - N0 : ℕ) : ℝ) + Cup * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ))
    (hX_100k : 100000 ≤ X) (ha_1M : 1000000 ≤ z0 - 1) (hz0_lt_z1 : z0 < z1)
    (hz1_le_pow : (z1 : ℝ) ≤ (X : ℝ) ^ (496 / 1000 : ℝ))
    (hz1_ge_pow : (X : ℝ) ^ (496 / 1000 : ℝ) / 2 ≤ (z1 : ℝ))
    (hNJ_ge : z1 ≤ geomGrid (z0 - 1) J)
    (hNJ_le : geomGrid (z0 - 1) J ≤ z1 + z1 / 50000)
    (hNJ_le_2z1 : geomGrid (z0 - 1) J ≤ 2 * z1)
    (he1a : (1000000 : ℝ) ≤ (X : ℝ) ^ (7 / 100 : ℝ))
    (he2a : (1000000 : ℝ) * (Cup + Cmert + 1) / Real.log (X : ℝ) ≤ 1 / 10000)
    (he2b : (1000 : ℝ) ≤ Real.log (X : ℝ))
    (he3 : (10 ^ 10 : ℝ) * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (1 / 224000 : ℝ) ≤ 1 / 10000)
    (he4 : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 224000 : ℝ))
    (hzs_5 : ∀ j ∈ Finset.range J, 5 ≤ zs j)
    (hzs_lo : ∀ j ∈ Finset.range J, (X : ℝ) ^ (1 / 224000 : ℝ) / 2 ≤ (zs j : ℝ)) :
    let a := z0 - 1
    let X' := X + X / 25000
    let Pj : ℕ → Finset ℕ := fun j =>
      (Finset.Ioc (geomGrid a j) (geomGrid a (j + 1))).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
    ∑ j ∈ Finset.range J, (1 / 2) * partialBias z0 * (((zs j : ℝ) - 1) / ((zs j : ℝ) - 2)) *
        (∑ p ∈ Pj j, ((ballSiftedDiv X' p p).card : ℝ)) ≤
      (1 / 2) * partialBias z0 * (∑ p ∈ (Finset.Ico z0 z1).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
        ((ballSiftedDiv X' p p).card : ℝ)) +
      (1 / 1000) * ((X : ℝ) / Real.log (X : ℝ)) := by
  intro a X' Pj
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hP_disj : ∀ j1 ∈ Finset.range J, ∀ j2 ∈ Finset.range J, j1 ≠ j2 → Disjoint (Pj j1) (Pj j2) := by
    intro j1 _ j2 _ hne
    rw [Finset.disjoint_left]; intro p h1 h2
    have hi1 := Finset.mem_Ioc.1 (Finset.mem_filter.1 h1).1
    have hi2 := Finset.mem_Ioc.1 (Finset.mem_filter.1 h2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : geomGrid a (j1 + 1) ≤ geomGrid a j2 := (geomGrid_strictMono a).monotone (by omega); omega
    · have : geomGrid a (j2 + 1) ≤ geomGrid a j1 := (geomGrid_strictMono a).monotone (by omega); omega
  have hP_biU : (Finset.range J).biUnion Pj =
      (Finset.Ioc a (geomGrid a J)).filter (fun p => Nat.Prime p ∧ p % 4 = 1) := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc, Pj]
    constructor
    · rintro ⟨j, hj, ⟨h1, h2⟩, hpr, hp4⟩
      have ha_le : a ≤ geomGrid a j := by have := geomGrid_ge a j; omega
      have hNJ : geomGrid a (j + 1) ≤ geomGrid a J := (geomGrid_strictMono a).monotone (by omega)
      exact ⟨⟨by omega, by omega⟩, hpr, hp4⟩
    · rintro ⟨⟨h1, h2⟩, hpr, hp4⟩
      have hex : ∃ k : ℕ, p ≤ geomGrid a k := ⟨J, h2⟩
      set k := Nat.find hex
      have hk_ge : p ≤ geomGrid a k := Nat.find_spec hex
      have hk_pos : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by omega
        rw [hk0, geomGrid] at hk_ge; omega
      have hk_le : k ≤ J := Nat.find_min' hex h2
      have hprev : geomGrid a (k - 1) < p := lt_of_not_ge (Nat.find_min hex (by omega))
      refine ⟨k - 1, by omega, ⟨hprev, ?_⟩, hpr, hp4⟩
      rwa [show k - 1 + 1 = k by omega]
  have hoddEven_card_X' : ((oddEvenBall X').card : ℝ) ≤ 4 * (X : ℝ) := by
    have hc := (abs_le.1 (oddEvenBall_congruence_card X' (d := 1) one_ne_zero isCoprime_one_right)).2
    have hfilt : (oddEvenBall X').filter (fun w => (1 : GaussianInt) ∣ w) = oddEvenBall X' := by ext w; simp
    rw [hfilt, gnorm_one, Nat.cast_one, div_one, div_one] at hc
    have hX'le : (X' : ℝ) ≤ (25001 / 25000 : ℝ) * (X : ℝ) := by
      have h1 : ((X / 25000 : ℕ) : ℝ) ≤ (X : ℝ) / 25000 := by
        have : ((X / 25000 : ℕ) : ℝ) * 25000 ≤ (X : ℝ) := by exact_mod_cast Nat.div_mul_le_self X 25000
        linarith
      dsimp only [X']; push_cast; linarith
    have hsq : Real.sqrt (X' : ℝ) ≤ (X' : ℝ) / 100 := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have : (10000 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast (by dsimp only [X']; omega : 10000 ≤ X')
      nlinarith
    have hpi : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
    have hX100 : (100000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_100k
    nlinarith
  have hrew : ∀ j ∈ Finset.range J,
      (1 / 2) * partialBias z0 * (((zs j : ℝ) - 1) / ((zs j : ℝ) - 2)) *
        (∑ p ∈ Pj j, ((ballSiftedDiv X' p p).card : ℝ)) ≤
      (1 / 2) * partialBias z0 * (∑ p ∈ Pj j, ((ballSiftedDiv X' p p).card : ℝ)) +
      (3 / ((X : ℝ) ^ (1 / 224000 : ℝ))) * (∑ p ∈ Pj j, ((ballSiftedDiv X' p p).card : ℝ)) := by
    intro j hj
    have hzs_lo_j := hzs_lo j hj
    have hzs_5_j : (5 : ℝ) ≤ (zs j : ℝ) := by exact_mod_cast hzs_5 j hj
    have hzs_sub_pos : (0 : ℝ) < (zs j : ℝ) - 2 := by linarith
    have hsplit : ((zs j : ℝ) - 1) / ((zs j : ℝ) - 2) = 1 + 1 / ((zs j : ℝ) - 2) := by
      field_simp [hzs_sub_pos.ne']; ring
    have hinv : 1 / ((zs j : ℝ) - 2) ≤ 4 / (X : ℝ) ^ (1 / 224000 : ℝ) := by
      have hden : (X : ℝ) ^ (1 / 224000 : ℝ) / 4 ≤ (zs j : ℝ) - 2 := by linarith
      calc 1 / ((zs j : ℝ) - 2) ≤ 1 / ((X : ℝ) ^ (1 / 224000 : ℝ) / 4) :=
              one_div_le_one_div_of_le (by positivity) hden
        _ = 4 / (X : ℝ) ^ (1 / 224000 : ℝ) := by ring
    have hpb_le : partialBias z0 ≤ 3 / 2 := (partialBias_bounds z0).2
    have hpb_nn : 0 ≤ partialBias z0 := by linarith [(partialBias_bounds z0).1]
    have hs_nn : 0 ≤ ∑ p ∈ Pj j, ((ballSiftedDiv X' p p).card : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    rw [hsplit]
    have h1 : (1 / 2) * partialBias z0 * (1 / ((zs j : ℝ) - 2)) ≤ 3 / (X : ℝ) ^ (1 / 224000 : ℝ) := by
      have hm := mul_le_mul (show (1 / 2) * partialBias z0 ≤ 3 / 4 by linarith) hinv (by positivity) (by norm_num)
      exact hm.trans_eq (by ring)
    nlinarith
  have hsum1 := (Finset.sum_le_sum hrew).trans (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.sum_biUnion hP_disj, hP_biU])
  have hexcess_zs : (3 / (X : ℝ) ^ (1 / 224000 : ℝ)) *
        (∑ p ∈ (Finset.Ioc a (geomGrid a J)).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
          ((ballSiftedDiv X' p p).card : ℝ)) ≤
      (1 / 2000) * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hdisj_sum : ∑ p ∈ (Finset.Ioc a (geomGrid a J)).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
        ((ballSiftedDiv X' p p).card : ℝ) ≤ 4 * (X : ℝ) := by
      have h1 : (∑ p ∈ (Finset.Ioc a (geomGrid a J)).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
          (ballSiftedDiv X' p p).card) ≤ (oddEvenBall X').card :=
        sum_ballSiftedDiv_le_card_oddEvenBall X' _ (fun p hp => (Finset.mem_filter.1 hp).2.1)
      exact (by exact_mod_cast h1 : _ ≤ ((oddEvenBall X').card : ℝ)).trans hoddEven_card_X'
    have hstep : 12 * Real.log (X : ℝ) / (X : ℝ) ^ (1 / 224000 : ℝ) ≤ 1 / 2000 := by
      have hl3 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by
        have : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
        calc Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ 1 := (pow_one _).symm
          _ ≤ (Real.log (X : ℝ)) ^ 3 := pow_le_pow_right₀ this (by norm_num)
      have h1 : 12 * Real.log (X : ℝ) / (X : ℝ) ^ (1 / 224000 : ℝ) ≤
          (10 ^ 10 : ℝ) * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (1 / 224000 : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      linarith [he3]
    calc (3 / (X : ℝ) ^ (1 / 224000 : ℝ)) * _
        ≤ (3 / (X : ℝ) ^ (1 / 224000 : ℝ)) * (4 * (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hdisj_sum (by positivity)
      _ = (12 * Real.log (X : ℝ) / (X : ℝ) ^ (1 / 224000 : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by
            field_simp [hlogX_pos.ne', (show (X : ℝ) ^ (1 / 224000 : ℝ) ≠ 0 by positivity)]; ring
      _ ≤ (1 / 2000) * ((X : ℝ) / Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
  set P_ex := (Finset.Icc z1 (geomGrid a J)).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  have hP_split : (Finset.Ioc a (geomGrid a J)).filter (fun p => Nat.Prime p ∧ p % 4 = 1) =
      (Finset.Ico z0 z1).filter (fun p => Nat.Prime p ∧ p % 4 = 1) ∪ P_ex := by
    ext p; simp only [P_ex, a, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpr⟩; by_cases h : p < z1
      · left; exact ⟨⟨by omega, h⟩, hpr⟩
      · right; exact ⟨⟨by omega, h2⟩, hpr⟩
    · rintro (⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩) <;> exact ⟨⟨by omega, by omega⟩, hpr⟩
  have hP_sdisj : Disjoint ((Finset.Ico z0 z1).filter (fun p => Nat.Prime p ∧ p % 4 = 1)) P_ex := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [P_ex, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
  have hextra_p : (1 / 2) * partialBias z0 * (∑ p ∈ P_ex, ((ballSiftedDiv X' p p).card : ℝ)) ≤
      (1 / 2000) * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hz1_pos : (0 : ℝ) < (z1 : ℝ) := by exact_mod_cast (by omega : 0 < z1)
    have hX'le : (X' : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by dsimp only [X']; omega : X' ≤ 2 * X)
    have hpt : ∀ p ∈ P_ex, ((ballSiftedDiv X' p p).card : ℝ) ≤ 6 * (X : ℝ) / (z1 : ℝ) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpI, hpr, hp4⟩
      have hz1p : (z1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hpI).1
      have hsub : ballSiftedDiv X' p p ⊆ (oddEvenBall X').filter (fun w => p ∣ gnorm w) :=
        fun w hw => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2.1⟩
      have hc : ((ballSiftedDiv X' p p).card : ℝ) ≤ (((oddEvenBall X').filter (fun w => p ∣ gnorm w)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hb := card_oddEvenBall_dvd_prime_le X' p hpr (by omega)
      rw [if_pos hp4] at hb
      have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
      have hrat_ge : (1000 : ℝ) ≤ (X : ℝ) / (z1 : ℝ) := by
        rw [le_div_iff₀ hz1_pos]
        have h1 : (X : ℝ) ^ (496 / 1000 : ℝ) * (X : ℝ) ^ (504 / 1000 : ℝ) = (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        have h2 : (1000000 : ℝ) ≤ (X : ℝ) ^ (504 / 1000 : ℝ) :=
          he1a.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
        nlinarith [hz1_le_pow]
      have hdiv1 : (Real.pi / 2) * (X' : ℝ) / (p : ℝ) ≤ 4 * (X : ℝ) / (z1 : ℝ) := by
        calc (Real.pi / 2) * (X' : ℝ) / (p : ℝ) ≤ (2 * (2 * (X : ℝ))) / (z1 : ℝ) :=
                div_le_div₀ (by positivity) (by nlinarith [hpi, hX'le]) hz1_pos hz1p
          _ = 4 * (X : ℝ) / (z1 : ℝ) := by ring
      have hsq1 : 20 * Real.sqrt ((X' : ℝ) / (p : ℝ)) ≤ (X : ℝ) / (z1 : ℝ) := by
        have h1 : (X' : ℝ) / (p : ℝ) ≤ 2 * (X : ℝ) / (z1 : ℝ) :=
          div_le_div₀ (by positivity) hX'le hz1_pos hz1p
        have h2 : Real.sqrt ((X' : ℝ) / (p : ℝ)) ≤ Real.sqrt (2 * (X : ℝ) / (z1 : ℝ)) := Real.sqrt_le_sqrt h1
        have h3 : 20 * Real.sqrt (2 * (X : ℝ) / (z1 : ℝ)) ≤ (X : ℝ) / (z1 : ℝ) := by
          have hsq : (20 * Real.sqrt (2 * (X : ℝ) / (z1 : ℝ))) ^ 2 ≤ ((X : ℝ) / (z1 : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have hrew : (20 : ℝ) ^ 2 * (2 * (X : ℝ) / (z1 : ℝ)) = 800 * ((X : ℝ) / (z1 : ℝ)) := by ring
            have hr2 : (1000 : ℝ) * ((X : ℝ) / (z1 : ℝ)) ≤ ((X : ℝ) / (z1 : ℝ)) ^ 2 := by nlinarith only [hrat_ge]
            linarith only [hrew, hr2, hrat_ge]
          nlinarith only [hsq, Real.sqrt_nonneg (2 * (X : ℝ) / (z1 : ℝ)), hrat_ge]
        linarith
      have h46 : 4 * (X : ℝ) / (z1 : ℝ) + (X : ℝ) / (z1 : ℝ) + (X : ℝ) / (z1 : ℝ) = 6 * (X : ℝ) / (z1 : ℝ) := by ring
      linarith only [hc, hb, hdiv1, hsq1, hrat_ge, h46]
    have hPex_card : (P_ex.card : ℝ) ≤ (z1 : ℝ) / (15000 * Real.log (X : ℝ)) := by
      have h4 : 4 * P_ex.card = (oddEvenPrimes (z1 - 1) (geomGrid a J)).card := by
        have heq : P_ex = (Finset.Ioc (z1 - 1) (geomGrid a J)).filter (fun p => Nat.Prime p ∧ p % 4 = 1) := by
          ext p; simp only [P_ex, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          constructor <;> rintro ⟨⟨h1, h2⟩, hpr⟩ <;> exact ⟨⟨by omega, h2⟩, hpr⟩
        rw [heq, oddEvenPrimes_card_eq_four_mul (z1 - 1) (geomGrid a J) (by omega)]
      by_cases hNJ_gt : z1 - 1 < geomGrid a J
      · have hu := hZ_up (z1 - 1) (geomGrid a J) (by omega) hNJ_gt
        have hlog_z1 : (1 / 4 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((z1 - 1 : ℕ) : ℝ) := by
          have h1 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ ((z1 - 1 : ℕ) : ℝ) := by
            have h2 : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (246 / 1000 : ℝ) = (X : ℝ) ^ (496 / 1000 : ℝ) := by
              rw [← Real.rpow_add hXpos]; norm_num
            have h3 : (4 : ℝ) ≤ (X : ℝ) ^ (246 / 1000 : ℝ) :=
              he4.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
            have h4' : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
            rw [Nat.cast_sub (by omega), Nat.cast_one]; nlinarith [hz1_ge_pow]
          have := Real.log_le_log (by positivity) h1; rwa [Real.log_rpow hXpos] at this
        have hgap_ex : ((geomGrid a J - (z1 - 1) : ℕ) : ℝ) ≤ (z1 : ℝ) / 40000 := by
          have h1 : geomGrid a J - (z1 - 1) ≤ z1 / 50000 + 1 := by dsimp only [a]; omega
          have h2 : ((z1 / 50000 : ℕ) : ℝ) ≤ (z1 : ℝ) / 50000 := by
            have : ((z1 / 50000 : ℕ) : ℝ) * 50000 ≤ (z1 : ℝ) := by exact_mod_cast Nat.div_mul_le_self z1 50000
            linarith
          have h3 : (1000000 : ℝ) ≤ (z1 : ℝ) := by exact_mod_cast (by omega : 1000000 ≤ z1)
          have h4' : ((geomGrid a J - (z1 - 1) : ℕ) : ℝ) ≤ ((z1 / 50000 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
          linarith
        have herr_ex : Cup * (geomGrid a J : ℝ) / (Real.log ((z1 - 1 : ℕ) : ℝ)) ^ (16 : ℝ) ≤ (z1 : ℝ) / 100000 := by
          have hNJ2 : (geomGrid a J : ℝ) ≤ 2 * (z1 : ℝ) := by exact_mod_cast hNJ_le_2z1
          have h1 : Real.log ((z1 - 1 : ℕ) : ℝ) ≤ (Real.log ((z1 - 1 : ℕ) : ℝ)) ^ (16 : ℝ) := by
            have hge1 : (1 : ℝ) ≤ Real.log ((z1 - 1 : ℕ) : ℝ) := by linarith
            calc Real.log ((z1 - 1 : ℕ) : ℝ) = (Real.log ((z1 - 1 : ℕ) : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (Real.log ((z1 - 1 : ℕ) : ℝ)) ^ (16 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
          have h2 : Cup / (Real.log ((z1 - 1 : ℕ) : ℝ)) ^ (16 : ℝ) ≤ 1 / 200000 := by
            calc Cup / (Real.log ((z1 - 1 : ℕ) : ℝ)) ^ (16 : ℝ)
                ≤ Cup / ((1 / 4 : ℝ) * Real.log (X : ℝ)) :=
                    div_le_div_of_nonneg_left hCup.le (by linarith) (hlog_z1.trans h1)
              _ = (4 * Cup) / Real.log (X : ℝ) := by ring
              _ ≤ (1000000 * (Cup + Cmert + 1) / Real.log (X : ℝ)) / 100 := by
                    rw [div_div, div_le_div_iff₀ hlogX_pos (by positivity)]; nlinarith [hCup, hCmert, hlogX_pos]
              _ ≤ 1 / 200000 := by linarith [he2a]
          have h3 : Cup * (geomGrid a J : ℝ) / (Real.log ((z1 - 1 : ℕ) : ℝ)) ^ (16 : ℝ) =
              (geomGrid a J : ℝ) * (Cup / (Real.log ((z1 - 1 : ℕ) : ℝ)) ^ (16 : ℝ)) := by ring
          rw [h3]; nlinarith
        have hZ_up_R : (P_ex.card : ℝ) * Real.log (X : ℝ) ≤ (z1 : ℝ) / 15000 := by
          have h4R : ((oddEvenPrimes (z1 - 1) (geomGrid a J)).card : ℝ) = 4 * (P_ex.card : ℝ) := by exact_mod_cast h4.symm
          rw [h4R] at hu
          have hle1 : 4 * (P_ex.card : ℝ) * ((1 / 4 : ℝ) * Real.log (X : ℝ)) ≤
              4 * (P_ex.card : ℝ) * Real.log ((z1 - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_z1 (by positivity)
          have hrew : (P_ex.card : ℝ) * Real.log (X : ℝ) =
              4 * (P_ex.card : ℝ) * ((1 / 4 : ℝ) * Real.log (X : ℝ)) := by ring
          linarith
        rw [le_div_iff₀ (by positivity)]
        have hrew2 : (P_ex.card : ℝ) * (15000 * Real.log (X : ℝ)) = 15000 * ((P_ex.card : ℝ) * Real.log (X : ℝ)) := by ring
        linarith
      · have hemp : P_ex = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
          have := Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1; omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    have hsum_ex := (Finset.sum_le_sum hpt).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    have hpb_le : (1 / 2) * partialBias z0 ≤ 3 / 4 := by linarith [(partialBias_bounds z0).2]
    calc (1 / 2) * partialBias z0 * (∑ p ∈ P_ex, ((ballSiftedDiv X' p p).card : ℝ))
        ≤ (3 / 4) * ((P_ex.card : ℝ) * (6 * (X : ℝ) / (z1 : ℝ))) :=
            mul_le_mul hpb_le hsum_ex (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
      _ ≤ (3 / 4) * (((z1 : ℝ) / (15000 * Real.log (X : ℝ))) * (6 * (X : ℝ) / (z1 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPex_card (by positivity)) (by norm_num)
      _ = (3 / 10000) * ((X : ℝ) / Real.log (X : ℝ)) := by field_simp [hz1_pos.ne', hlogX_pos.ne']; ring
      _ ≤ (1 / 2000) * ((X : ℝ) / Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hsum2 : ∑ j ∈ Finset.range J, (1 / 2) * partialBias z0 * (((zs j : ℝ) - 1) / ((zs j : ℝ) - 2)) *
        (∑ p ∈ Pj j, ((ballSiftedDiv X' p p).card : ℝ)) ≤
      (1 / 2) * partialBias z0 *
        (∑ p ∈ (Finset.Ioc a (geomGrid a J)).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
          ((ballSiftedDiv X' p p).card : ℝ)) +
      (1 / 2000) * ((X : ℝ) / Real.log (X : ℝ)) := by linarith only [hsum1, hexcess_zs]
  rw [hP_split, Finset.sum_union hP_sdisj, mul_add] at hsum2
  linarith only [hsum2, hextra_p]

/-- Summed Cauchy–Schwarz dispersion error across all boxes `j < J`. -/
private lemma typeII_cs_sum_bound (X a J : ℕ) (zs : ℕ → ℕ)
    (hX_100k : 100000 ≤ X) (he2b : (1000 : ℝ) ≤ Real.log (X : ℝ))
    (he4 : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 224000 : ℝ))
    (hsum_inv_Z : ∑ j ∈ Finset.range J, ∑ z ∈ oddEvenPrimes (geomGrid a j) (geomGrid a (j + 1)),
      (1 : ℝ) / (gnorm z : ℝ) ≤ 10)
    (hN_le_2N : ∀ j ∈ Finset.range J, geomGrid a (j + 1) ≤ 2 * geomGrid a j)
    (hzs_lo : ∀ j ∈ Finset.range J, (X : ℝ) ^ (1 / 224000 : ℝ) / 2 ≤ (zs j : ℝ))
    (hV0_le : ∀ j ∈ Finset.range J, sieveV0 (zs j) ≤ 6 / Real.log (zs j : ℝ)) :
    ∑ j ∈ Finset.range J, (1 / (10 : ℝ) ^ 12) *
        (((X / geomGrid a j : ℕ) : ℝ) *
          ((oddEvenPrimes (geomGrid a j) (geomGrid a (j + 1))).card : ℝ) * sieveV1 (zs j)) ≤
      (1 / 1000) * ((X : ℝ) / Real.log (X : ℝ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hpt : ∀ j ∈ Finset.range J,
      (1 / (10 : ℝ) ^ 12) * (((X / geomGrid a j : ℕ) : ℝ) *
          ((oddEvenPrimes (geomGrid a j) (geomGrid a (j + 1))).card : ℝ) * sieveV1 (zs j)) ≤
        ((1 / 100000 : ℝ) / Real.log (X : ℝ)) * (X : ℝ) *
          (∑ z ∈ oddEvenPrimes (geomGrid a j) (geomGrid a (j + 1)), (1 : ℝ) / (gnorm z : ℝ)) := by
    intro j hj
    have hV1_le : sieveV1 (zs j) ≤ 9 / Real.log (zs j : ℝ) := by
      have h1 : sieveV1 (zs j) ≤ (3 / 2) * sieveV0 (zs j) := by
        have ha : sieveV1 (zs j) / sieveV0 (zs j) ≤ partialBias (zs j) := by
          rw [sieveV1_eq_sieveProdA, ← partialBias_mul_sieveProdB, div_le_iff₀ (sieveV0_pos _)]
          exact mul_le_mul_of_nonneg_left (sieveProdB_le_sieveV0 _) (by linarith [(partialBias_bounds (zs j)).1])
        exact (div_le_iff₀ (sieveV0_pos _)).1 (ha.trans (partialBias_bounds (zs j)).2)
      calc sieveV1 (zs j) ≤ (3 / 2) * sieveV0 (zs j) := h1
        _ ≤ (3 / 2) * (6 / Real.log (zs j : ℝ)) := mul_le_mul_of_nonneg_left (hV0_le j hj) (by norm_num)
        _ = 9 / Real.log (zs j : ℝ) := by ring
    have hlog_zs : (1 / 448000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (zs j : ℝ) := by
      have h1 : (X : ℝ) ^ (1 / 448000 : ℝ) ≤ (zs j : ℝ) := by
        have h2 : (X : ℝ) ^ (1 / 448000 : ℝ) * (X : ℝ) ^ (1 / 448000 : ℝ) = (X : ℝ) ^ (1 / 224000 : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        have h3 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 448000 : ℝ) := by
          nlinarith [h2, he4, (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ (1 / 448000 : ℝ))]
        have h4 : 2 * (X : ℝ) ^ (1 / 448000 : ℝ) ≤ (X : ℝ) ^ (1 / 224000 : ℝ) := by
          nlinarith [h2, h3, (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ (1 / 448000 : ℝ))]
        linarith [hzs_lo j hj]
      have := Real.log_le_log (by positivity) h1; rwa [Real.log_rpow hXpos] at this
    have hV1_X : sieveV1 (zs j) ≤ 5000000 / Real.log (X : ℝ) := by
      calc sieveV1 (zs j) ≤ 9 / Real.log (zs j : ℝ) := hV1_le
        _ ≤ 9 / ((1 / 448000 : ℝ) * Real.log (X : ℝ)) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog_zs
        _ = 4032000 / Real.log (X : ℝ) := by ring
        _ ≤ 5000000 / Real.log (X : ℝ) := div_le_div_of_nonneg_right (by norm_num) hlogX_pos.le
    have hMZ : ((X / geomGrid a j : ℕ) : ℝ) * ((oddEvenPrimes (geomGrid a j) (geomGrid a (j + 1))).card : ℝ) ≤
        2 * (X : ℝ) * ∑ z ∈ oddEvenPrimes (geomGrid a j) (geomGrid a (j + 1)), (1 : ℝ) / (gnorm z : ℝ) := by
      have hconst : ((X / geomGrid a j : ℕ) : ℝ) * ((oddEvenPrimes (geomGrid a j) (geomGrid a (j + 1))).card : ℝ) =
          ∑ _z ∈ oddEvenPrimes (geomGrid a j) (geomGrid a (j + 1)), ((X / geomGrid a j : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hconst, Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have hzi := mem_oddEvenPrimes.1 hz
      have hgn_pos : (0 : ℝ) < (gnorm z : ℝ) := by exact_mod_cast (by have := hzi.2.1; omega : 0 < gnorm z)
      have hM_mul : ((X / geomGrid a j : ℕ) : ℝ) * (geomGrid a j : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self X (geomGrid a j)
      have hgn_le : (gnorm z : ℝ) ≤ 2 * (geomGrid a j : ℝ) := by
        exact_mod_cast (hzi.2.2.1.trans (hN_le_2N j hj))
      have hmul : ((X / geomGrid a j : ℕ) : ℝ) * (gnorm z : ℝ) ≤ 2 * (X : ℝ) := by nlinarith
      have hdiv := (le_div_iff₀ hgn_pos).2 hmul
      linarith [show 2 * (X : ℝ) * (1 / (gnorm z : ℝ)) = 2 * (X : ℝ) / (gnorm z : ℝ) by ring]
    have hprod := mul_le_mul hMZ hV1_X (sieveV1_pos _).le (by positivity)
    calc (1 / (10 : ℝ) ^ 12) * (((X / geomGrid a j : ℕ) : ℝ) *
            ((oddEvenPrimes (geomGrid a j) (geomGrid a (j + 1))).card : ℝ) * sieveV1 (zs j))
        ≤ (1 / (10 : ℝ) ^ 12) * ((2 * (X : ℝ) *
            ∑ z ∈ oddEvenPrimes (geomGrid a j) (geomGrid a (j + 1)), (1 : ℝ) / (gnorm z : ℝ)) *
            (5000000 / Real.log (X : ℝ))) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = ((1 / 100000 : ℝ) / Real.log (X : ℝ)) * (X : ℝ) *
            (∑ z ∈ oddEvenPrimes (geomGrid a j) (geomGrid a (j + 1)), (1 : ℝ) / (gnorm z : ℝ)) := by ring
  have hsum : ∑ j ∈ Finset.range J, (1 / (10 : ℝ) ^ 12) *
        (((X / geomGrid a j : ℕ) : ℝ) *
          ((oddEvenPrimes (geomGrid a j) (geomGrid a (j + 1))).card : ℝ) * sieveV1 (zs j)) ≤
      ((1 / 100000 : ℝ) / Real.log (X : ℝ)) * (X : ℝ) *
        ∑ j ∈ Finset.range J, ∑ z ∈ oddEvenPrimes (geomGrid a j) (geomGrid a (j + 1)), (1 : ℝ) / (gnorm z : ℝ) :=
    (Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm
  calc _ ≤ ((1 / 100000 : ℝ) / Real.log (X : ℝ)) * (X : ℝ) * 10 :=
          hsum.trans (mul_le_mul_of_nonneg_left hsum_inv_Z (by positivity))
    _ = (1 / 10000) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    _ ≤ (1 / 1000) * ((X : ℝ) / Real.log (X : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

set_option maxHeartbeats 800000 in
/-- Summed `Q1`, `Q3`, and diagonal error terms across all boxes `j < J`. -/
private lemma typeII_q_diag_sum_bound (X a z1 J : ℕ) (Cup Cmert : ℝ)
    (hCup : 0 < Cup) (hCmert : 0 < Cmert)
    (hZ_up : ∀ (N0 N1 : ℕ), 16 ≤ N0 → N0 < N1 →
      ((oddEvenPrimes N0 N1).card : ℝ) * Real.log (N0 : ℝ) ≤
        2 * ((N1 - N0 : ℕ) : ℝ) + Cup * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ))
    (hX_100k : 100000 ≤ X) (ha_1M : 1000000 ≤ a)
    (ha_ge_pow : (X : ℝ) ^ (7 / 100 : ℝ) ≤ (a : ℝ))
    (hz1_le_pow : (z1 : ℝ) ≤ (X : ℝ) ^ (496 / 1000 : ℝ))
    (hz1_pos_nat : 1 ≤ z1)
    (hNj_lt : ∀ j < J, geomGrid a j < z1)
    (hNJ_le_2z1 : geomGrid a J ≤ 2 * z1)
    (hJ_bound : (J : ℝ) ≤ 200000 * Real.log (X : ℝ))
    (he2a : (1000000 : ℝ) * (Cup + Cmert + 1) / Real.log (X : ℝ) ≤ 1 / 10000)
    (he2b : (1000 : ℝ) ≤ Real.log (X : ℝ))
    (he3 : (10 ^ 10 : ℝ) * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (1 / 224000 : ℝ) ≤ 1 / 10000)
    (hsum_inv_Z : ∑ j ∈ Finset.range J, ∑ z ∈ oddEvenPrimes (geomGrid a j) (geomGrid a (j + 1)),
      (1 : ℝ) / (gnorm z : ℝ) ≤ 10) :
    let N := geomGrid a
    let M : ℕ → ℕ := fun j => X / N j
    let Pj : ℕ → Finset ℕ := fun j => (Finset.Ioc (N j) (N (j + 1))).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
    let Q1 : ℕ → Finset ℕ := fun j => (Finset.Ico (N j) (N (j + 1))).filter (fun q => Nat.Prime q ∧ q % 4 = 1)
    let Q3 : ℕ → Finset ℕ := fun j => (Finset.Ico (N j) (N (j + 1))).filter (fun q => Nat.Prime q ∧ q % 4 = 3 ∧ q ^ 2 ≤ M j)
    (∑ j ∈ Finset.range J, (3 / 2) * ((Pj j).card : ℝ) *
        (((Q1 j).card : ℝ) * ((Real.pi / 2) * (M j : ℝ) / (N j : ℝ) + 20 * Real.sqrt ((M j : ℝ) / (N j : ℝ)) + 58) +
         ((Q3 j).card : ℝ) * ((Real.pi / 4) * (M j : ℝ) / (N j : ℝ) ^ 2 + 10 * Real.sqrt ((M j : ℝ) / (N j : ℝ) ^ 2) + 29))) +
    (∑ j ∈ Finset.range J, (3 / 2) * ((Pj j).card : ℝ) *
        ((Real.pi / 2) * (M j : ℝ) / (N j : ℝ) + 20 * Real.sqrt ((M j : ℝ) / (N j : ℝ)) + 58)) ≤
    (3 / 1000) * ((X : ℝ) / Real.log (X : ℝ)) := by
  intro N M Pj Q1 Q3
  let Z : ℕ → Finset GaussianInt := fun j => oddEvenPrimes (N j) (N (j + 1))
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hPj_Q1_up : ∀ j ∈ Finset.range J,
      ((Pj j).card : ℝ) ≤ (N j : ℝ) / (6500 * Real.log (X : ℝ)) ∧
      ((Q1 j).card : ℝ) ≤ (N j : ℝ) / (6000 * Real.log (X : ℝ)) ∧
      ((Pj j).card : ℝ) ≤ (N j : ℝ) / 50000 ∧
      ((Q3 j).card : ℝ) ≤ (N j : ℝ) / 50000 + 1 ∧
      ((Pj j).card : ℝ) / (N j : ℝ) ≤ (1 / 2) * ∑ z ∈ Z j, (1 : ℝ) / (gnorm z : ℝ) := by
    intro j hj
    have hst := geomGrid_step_bounds a j (by omega)
    have hNj_ge_a : a ≤ N j := by dsimp only [N]; have := geomGrid_ge a j; omega
    have hN1_le_2N : N (j + 1) ≤ 2 * N j := by dsimp only [N]; omega
    have hNj_pos : (0 : ℝ) < (N j : ℝ) := by exact_mod_cast (by omega : 0 < N j)
    have hlogNj : (7 / 100 : ℝ) * Real.log (X : ℝ) ≤ Real.log (N j : ℝ) := by
      have := Real.log_le_log (by positivity) (ha_ge_pow.trans (show (a : ℝ) ≤ (N j : ℝ) by exact_mod_cast hNj_ge_a))
      rwa [Real.log_rpow hXpos] at this
    have hZ_u := hZ_up (N j) (N (j + 1)) (by omega) hst.1
    have hZ4 : ((Z j).card : ℝ) = 4 * ((Pj j).card : ℝ) := by
      exact_mod_cast oddEvenPrimes_card_eq_four_mul (N j) (N (j + 1)) (by omega)
    have hgap_le : ((N (j + 1) - N j : ℕ) : ℝ) ≤ (N j : ℝ) / 50000 := by
      have h1 : N (j + 1) - N j = N j / 50000 := by dsimp only [N]; omega
      rw [h1]
      have : ((N j / 50000 : ℕ) : ℝ) * 50000 ≤ (N j : ℝ) := by exact_mod_cast Nat.div_mul_le_self (N j) 50000
      linarith
    have herr_u : Cup * (N (j + 1) : ℝ) / (Real.log (N j : ℝ)) ^ (16 : ℝ) ≤ (N j : ℝ) / 500000 := by
      have hN12 : (N (j + 1) : ℝ) ≤ 2 * (N j : ℝ) := by exact_mod_cast hN1_le_2N
      have hge1 : (1 : ℝ) ≤ Real.log (N j : ℝ) := by linarith
      have hp16 : Real.log (N j : ℝ) ≤ (Real.log (N j : ℝ)) ^ (16 : ℝ) := by
        calc Real.log (N j : ℝ) = (Real.log (N j : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (Real.log (N j : ℝ)) ^ (16 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
      have hc1 : Cup / (Real.log (N j : ℝ)) ^ (16 : ℝ) ≤ 1 / 1000000 := by
        calc Cup / (Real.log (N j : ℝ)) ^ (16 : ℝ) ≤ Cup / ((7 / 100 : ℝ) * Real.log (X : ℝ)) :=
                div_le_div_of_nonneg_left hCup.le (by linarith) (hlogNj.trans hp16)
          _ ≤ (1000000 * (Cup + Cmert + 1) / Real.log (X : ℝ)) / 100 := by
                rw [div_div, div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith [hCup, hCmert, hlogX_pos]
          _ ≤ 1 / 1000000 := by linarith [he2a]
      have hrew : Cup * (N (j + 1) : ℝ) / (Real.log (N j : ℝ)) ^ (16 : ℝ) =
          (N (j + 1) : ℝ) * (Cup / (Real.log (N j : ℝ)) ^ (16 : ℝ)) := by ring
      rw [hrew]; nlinarith
    have hPj_bd : ((Pj j).card : ℝ) ≤ (N j : ℝ) / (6500 * Real.log (X : ℝ)) := by
      rw [hZ4] at hZ_u
      have h1 : 4 * ((Pj j).card : ℝ) * ((7 / 100 : ℝ) * Real.log (X : ℝ)) ≤
          4 * ((Pj j).card : ℝ) * Real.log (N j : ℝ) :=
        mul_le_mul_of_nonneg_left hlogNj (by positivity)
      have hrew : ((Pj j).card : ℝ) * (6500 * Real.log (X : ℝ)) =
          (6500 / (28 / 100 : ℝ)) * (4 * ((Pj j).card : ℝ) * ((7 / 100 : ℝ) * Real.log (X : ℝ))) := by ring
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hQ1_bd : ((Q1 j).card : ℝ) ≤ (N j : ℝ) / (6000 * Real.log (X : ℝ)) := by
      have hsub : Q1 j ⊆ insert (N j) (Pj j) := by
        intro q hq; rcases Finset.mem_filter.1 hq with ⟨hqI, hpr, hq4⟩
        rcases Finset.mem_Ico.1 hqI with ⟨h1, h2⟩
        by_cases heq : q = N j
        · exact Finset.mem_insert.2 (Or.inl heq)
        · exact Finset.mem_insert.2 (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, by omega⟩, hpr, hq4⟩))
      have hc : ((Q1 j).card : ℝ) ≤ ((Pj j).card : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have h1_le : (1 : ℝ) ≤ (N j : ℝ) / (100000 * Real.log (X : ℝ)) := by
        rw [le_div_iff₀ (by positivity), one_mul]
        have hlog_le_pow : 100000 * Real.log (X : ℝ) ≤ (X : ℝ) ^ (7 / 100 : ℝ) := by
          have h1 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by
            have : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
            calc Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ 1 := (pow_one _).symm
              _ ≤ (Real.log (X : ℝ)) ^ 3 := pow_le_pow_right₀ this (by norm_num)
          have h2 : (X : ℝ) ^ (1 / 224000 : ℝ) ≤ (X : ℝ) ^ (7 / 100 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          have h3 : (10 ^ 10 : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤ (1 / 10000 : ℝ) * (X : ℝ) ^ (1 / 224000 : ℝ) :=
            (div_le_iff₀ (by positivity)).1 he3
          nlinarith
        exact hlog_le_pow.trans (ha_ge_pow.trans (show (a : ℝ) ≤ (N j : ℝ) by exact_mod_cast hNj_ge_a))
      have hadd : (N j : ℝ) / (6500 * Real.log (X : ℝ)) + (N j : ℝ) / (100000 * Real.log (X : ℝ)) ≤
          (N j : ℝ) / (6000 * Real.log (X : ℝ)) := by
        have : (1 / 6500 : ℝ) + 1 / 100000 ≤ 1 / 6000 := by norm_num
        have hrew1 : (N j : ℝ) / (6500 * Real.log (X : ℝ)) + (N j : ℝ) / (100000 * Real.log (X : ℝ)) =
            ((1 / 6500 : ℝ) + 1 / 100000) * ((N j : ℝ) / Real.log (X : ℝ)) := by ring
        have hrew2 : (N j : ℝ) / (6000 * Real.log (X : ℝ)) = (1 / 6000 : ℝ) * ((N j : ℝ) / Real.log (X : ℝ)) := by ring
        rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_right this (by positivity)
      linarith
    have hPj_50k : ((Pj j).card : ℝ) ≤ (N j : ℝ) / 50000 := by
      have hsub : Pj j ⊆ Finset.Ioc (N j) (N (j + 1)) := Finset.filter_subset _ _
      have hc : (Pj j).card ≤ N (j + 1) - N j := (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioc])
      exact (by exact_mod_cast hc : ((Pj j).card : ℝ) ≤ ((N (j + 1) - N j : ℕ) : ℝ)).trans hgap_le
    have hQ3_50k : ((Q3 j).card : ℝ) ≤ (N j : ℝ) / 50000 + 1 := by
      have hsub : Q3 j ⊆ Finset.Ico (N j) (N (j + 1)) := Finset.filter_subset _ _
      have hc : (Q3 j).card ≤ N (j + 1) - N j := (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico])
      exact ((by exact_mod_cast hc : ((Q3 j).card : ℝ) ≤ ((N (j + 1) - N j : ℕ) : ℝ)).trans hgap_le).trans (by linarith)
    have hPj_inv : ((Pj j).card : ℝ) / (N j : ℝ) ≤ (1 / 2) * ∑ z ∈ Z j, (1 : ℝ) / (gnorm z : ℝ) := by
      have h1 : ∑ z ∈ Z j, (1 : ℝ) / (2 * (N j : ℝ)) ≤ ∑ z ∈ Z j, (1 : ℝ) / (gnorm z : ℝ) := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hzi := mem_oddEvenPrimes.1 hz
        exact one_div_le_one_div_of_le (by exact_mod_cast (by have := hzi.2.1; omega : 0 < gnorm z))
          (by exact_mod_cast (hzi.2.2.1.trans hN1_le_2N))
      rw [Finset.sum_const, nsmul_eq_mul, hZ4] at h1
      have hrew : 4 * ((Pj j).card : ℝ) * (1 / (2 * (N j : ℝ))) = 2 * (((Pj j).card : ℝ) / (N j : ℝ)) := by ring
      linarith
    exact ⟨hPj_bd, hQ1_bd, hPj_50k, hQ3_50k, hPj_inv⟩
  have hbox_err : ∀ j ∈ Finset.range J,
      (3 / 2) * ((Pj j).card : ℝ) *
          (((Q1 j).card : ℝ) * ((Real.pi / 2) * (M j : ℝ) / (N j : ℝ) + 20 * Real.sqrt ((M j : ℝ) / (N j : ℝ)) + 58) +
           ((Q3 j).card : ℝ) * ((Real.pi / 4) * (M j : ℝ) / (N j : ℝ) ^ 2 + 10 * Real.sqrt ((M j : ℝ) / (N j : ℝ) ^ 2) + 29)) +
      (3 / 2) * ((Pj j).card : ℝ) *
          ((Real.pi / 2) * (M j : ℝ) / (N j : ℝ) + 20 * Real.sqrt ((M j : ℝ) / (N j : ℝ)) + 58) ≤
      ((1 / 4000 : ℝ) * ((X : ℝ) / Real.log (X : ℝ))) * (∑ z ∈ Z j, (1 : ℝ) / (gnorm z : ℝ)) +
      (200 * (Real.sqrt (X : ℝ) + (z1 : ℝ))) * (N j : ℝ) +
      (200 * (X : ℝ) / (X : ℝ) ^ (7 / 100 : ℝ)) := by
    intro j hj
    obtain ⟨_, hQ1_l, hPj_5, hQ3_5, hPj_inv⟩ := hPj_Q1_up j hj
    have hjlt := Finset.mem_range.1 hj
    have hNj_ge_a : a ≤ N j := by dsimp only [N]; have := geomGrid_ge a j; omega
    have hNj_pos : (0 : ℝ) < (N j : ℝ) := by exact_mod_cast (by omega : 0 < N j)
    have hNj_le_z1 : (N j : ℝ) ≤ (z1 : ℝ) := by exact_mod_cast (hNj_lt j hjlt).le
    have hMN_leX : (M j : ℝ) * (N j : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_mul_le_self X (N j)
    have hM_le_XN : (M j : ℝ) ≤ (X : ℝ) / (N j : ℝ) := (le_div_iff₀ hNj_pos).2 hMN_leX
    have hsq_MN : Real.sqrt ((M j : ℝ) / (N j : ℝ)) ≤ Real.sqrt (X : ℝ) / (N j : ℝ) := by
      calc Real.sqrt ((M j : ℝ) / (N j : ℝ)) ≤ Real.sqrt ((X : ℝ) / (N j : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by rw [sq, ← div_div]; exact div_le_div_of_nonneg_right hM_le_XN hNj_pos.le)
        _ = Real.sqrt (X : ℝ) / (N j : ℝ) := by rw [Real.sqrt_div hXpos.le, Real.sqrt_sq hNj_pos.le]
    have hpi : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
    have ht_Q1_main : (3 / 2) * ((Pj j).card : ℝ) * ((Q1 j).card : ℝ) * ((Real.pi / 2) * (M j : ℝ) / (N j : ℝ)) ≤
        ((1 / 4000 : ℝ) * ((X : ℝ) / Real.log (X : ℝ))) * (∑ z ∈ Z j, (1 : ℝ) / (gnorm z : ℝ)) := by
      have h1 : (3 / 2) * ((Pj j).card : ℝ) * ((Q1 j).card : ℝ) * ((Real.pi / 2) * (M j : ℝ) / (N j : ℝ)) =
          (3 * Real.pi / 4) * (((Pj j).card : ℝ) / (N j : ℝ)) * (((Q1 j).card : ℝ) / (N j : ℝ)) * ((M j : ℝ) * (N j : ℝ)) := by
        field_simp [hNj_pos.ne']; ring
      rw [h1]
      have hQ1_div : ((Q1 j).card : ℝ) / (N j : ℝ) ≤ 1 / (6000 * Real.log (X : ℝ)) := by
        rw [div_le_iff₀ hNj_pos]
        linarith [show (N j : ℝ) / (6000 * Real.log (X : ℝ)) = 1 / (6000 * Real.log (X : ℝ)) * (N j : ℝ) by ring]
      have hpi3 : (3 * Real.pi / 4) ≤ 3 := by linarith
      have h2' : (3 * Real.pi / 4) * (((Pj j).card : ℝ) / (N j : ℝ)) * (((Q1 j).card : ℝ) / (N j : ℝ)) * ((M j : ℝ) * (N j : ℝ)) ≤
          3 * ((1 / 2) * ∑ z ∈ Z j, (1 : ℝ) / (gnorm z : ℝ)) * (1 / (6000 * Real.log (X : ℝ))) * (X : ℝ) :=
        mul_le_mul (mul_le_mul (mul_le_mul hpi3 hPj_inv (by positivity) (by norm_num)) hQ1_div (by positivity) (by positivity)) hMN_leX (by positivity) (by positivity)
      have h3' : (3 : ℝ) * ((1 / 2) * ∑ z ∈ Z j, (1 : ℝ) / (gnorm z : ℝ)) * (1 / (6000 * Real.log (X : ℝ))) * (X : ℝ) =
          ((1 / 4000 : ℝ) * ((X : ℝ) / Real.log (X : ℝ))) * (∑ z ∈ Z j, (1 : ℝ) / (gnorm z : ℝ)) := by ring
      linarith
    have hPj_leN : ((Pj j).card : ℝ) ≤ (N j : ℝ) := hPj_5.trans (by linarith)
    have hQ1_leN : ((Q1 j).card : ℝ) ≤ (N j : ℝ) := hQ1_l.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith)
    have ht_Q1_lo : (3 / 2) * ((Pj j).card : ℝ) * ((Q1 j).card : ℝ) * (20 * Real.sqrt ((M j : ℝ) / (N j : ℝ)) + 58) ≤
        (100 * (Real.sqrt (X : ℝ) + (z1 : ℝ))) * (N j : ℝ) := by
      have h1 : ((Pj j).card : ℝ) * ((Q1 j).card : ℝ) * Real.sqrt ((M j : ℝ) / (N j : ℝ)) ≤ Real.sqrt (X : ℝ) * (N j : ℝ) := by
        have ha := mul_le_mul (mul_le_mul hPj_leN hQ1_leN (by positivity) hNj_pos.le) hsq_MN (Real.sqrt_nonneg _) (by positivity)
        have hb : (N j : ℝ) * (N j : ℝ) * (Real.sqrt (X : ℝ) / (N j : ℝ)) = Real.sqrt (X : ℝ) * (N j : ℝ) := by
          field_simp [hNj_pos.ne']
        linarith
      have h2 : ((Pj j).card : ℝ) * ((Q1 j).card : ℝ) ≤ (z1 : ℝ) * (N j : ℝ) := by
        have hm := mul_le_mul hPj_leN hQ1_leN (by positivity) hNj_pos.le
        nlinarith only [hm, hNj_le_z1, hNj_pos]
      have hexp : (3 / 2) * ((Pj j).card : ℝ) * ((Q1 j).card : ℝ) * (20 * Real.sqrt ((M j : ℝ) / (N j : ℝ)) + 58) =
          30 * (((Pj j).card : ℝ) * ((Q1 j).card : ℝ) * Real.sqrt ((M j : ℝ) / (N j : ℝ))) +
          87 * (((Pj j).card : ℝ) * ((Q1 j).card : ℝ)) := by ring
      have hrhs : (100 * (Real.sqrt (X : ℝ) + (z1 : ℝ))) * (N j : ℝ) =
          100 * (Real.sqrt (X : ℝ) * (N j : ℝ)) + 100 * ((z1 : ℝ) * (N j : ℝ)) := by ring
      have hnn1 : 0 ≤ Real.sqrt (X : ℝ) * (N j : ℝ) := by positivity
      have hnn2 : 0 ≤ (z1 : ℝ) * (N j : ℝ) := by positivity
      linarith only [hexp, hrhs, h1, h2, hnn1, hnn2]
    have hNj_ge_pow : (X : ℝ) ^ (7 / 100 : ℝ) ≤ (N j : ℝ) := ha_ge_pow.trans (by exact_mod_cast hNj_ge_a)
    have hX_div_Nj : (X : ℝ) / (N j : ℝ) ≤ (X : ℝ) / (X : ℝ) ^ (7 / 100 : ℝ) :=
      div_le_div_of_nonneg_left hXpos.le (by positivity) hNj_ge_pow
    have ht_Q3 : (3 / 2) * ((Pj j).card : ℝ) * ((Q3 j).card : ℝ) *
          ((Real.pi / 4) * (M j : ℝ) / (N j : ℝ) ^ 2 + 10 * Real.sqrt ((M j : ℝ) / (N j : ℝ) ^ 2) + 29) ≤
        (50 * (Real.sqrt (X : ℝ) + (z1 : ℝ))) * (N j : ℝ) + 50 * ((X : ℝ) / (X : ℝ) ^ (7 / 100 : ℝ)) := by
      have hQ3_leN : ((Q3 j).card : ℝ) ≤ (N j : ℝ) := by
        have h100 : (100 : ℝ) ≤ (N j : ℝ) := by exact_mod_cast (by omega : 100 ≤ N j)
        linarith
      have hsq2 : Real.sqrt ((M j : ℝ) / (N j : ℝ) ^ 2) ≤ Real.sqrt (X : ℝ) / (N j : ℝ) := by
        refine (Real.sqrt_le_sqrt ?_).trans hsq_MN
        exact div_le_div_of_nonneg_left (by positivity) hNj_pos
          (by nlinarith [show (1 : ℝ) ≤ (N j : ℝ) by exact_mod_cast (by omega : 1 ≤ N j)])
      have h1 : ((Pj j).card : ℝ) * ((Q3 j).card : ℝ) * ((Real.pi / 4) * (M j : ℝ) / (N j : ℝ) ^ 2) ≤ (X : ℝ) / (N j : ℝ) := by
        have ha : ((Pj j).card : ℝ) * ((Q3 j).card : ℝ) ≤ (N j : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul hPj_leN hQ3_leN (by positivity) hNj_pos.le
        have hb : (Real.pi / 4) * (M j : ℝ) / (N j : ℝ) ^ 2 ≤ (X : ℝ) / (N j : ℝ) ^ 3 := by
          have hpi1 : Real.pi / 4 ≤ 1 := by linarith
          calc (Real.pi / 4) * (M j : ℝ) / (N j : ℝ) ^ 2 ≤ (M j : ℝ) / (N j : ℝ) ^ 2 :=
                  div_le_div_of_nonneg_right (by nlinarith) (by positivity)
            _ ≤ ((X : ℝ) / (N j : ℝ)) / (N j : ℝ) ^ 2 := div_le_div_of_nonneg_right hM_le_XN (by positivity)
            _ = (X : ℝ) / (N j : ℝ) ^ 3 := by ring
        have hc := mul_le_mul ha hb (by positivity) (by positivity)
        have hd : (N j : ℝ) ^ 2 * ((X : ℝ) / (N j : ℝ) ^ 3) = (X : ℝ) / (N j : ℝ) := by field_simp [hNj_pos.ne']
        linarith
      have h2 : ((Pj j).card : ℝ) * ((Q3 j).card : ℝ) * Real.sqrt ((M j : ℝ) / (N j : ℝ) ^ 2) ≤ Real.sqrt (X : ℝ) * (N j : ℝ) := by
        have ha := mul_le_mul (mul_le_mul hPj_leN hQ3_leN (by positivity) hNj_pos.le) hsq2 (Real.sqrt_nonneg _) (by positivity)
        have hb : (N j : ℝ) * (N j : ℝ) * (Real.sqrt (X : ℝ) / (N j : ℝ)) = Real.sqrt (X : ℝ) * (N j : ℝ) := by
          field_simp [hNj_pos.ne']
        linarith
      have h3 : ((Pj j).card : ℝ) * ((Q3 j).card : ℝ) ≤ (z1 : ℝ) * (N j : ℝ) := by
        have hm := mul_le_mul hPj_leN hQ3_leN (by positivity) hNj_pos.le
        nlinarith only [hm, hNj_le_z1, hNj_pos]
      have hexp : (3 / 2) * ((Pj j).card : ℝ) * ((Q3 j).card : ℝ) *
            ((Real.pi / 4) * (M j : ℝ) / (N j : ℝ) ^ 2 + 10 * Real.sqrt ((M j : ℝ) / (N j : ℝ) ^ 2) + 29) =
          (3 / 2) * (((Pj j).card : ℝ) * ((Q3 j).card : ℝ) * ((Real.pi / 4) * (M j : ℝ) / (N j : ℝ) ^ 2)) +
          15 * (((Pj j).card : ℝ) * ((Q3 j).card : ℝ) * Real.sqrt ((M j : ℝ) / (N j : ℝ) ^ 2)) +
          (87 / 2) * (((Pj j).card : ℝ) * ((Q3 j).card : ℝ)) := by ring
      have hrhs : (50 * (Real.sqrt (X : ℝ) + (z1 : ℝ))) * (N j : ℝ) + 50 * ((X : ℝ) / (X : ℝ) ^ (7 / 100 : ℝ)) =
          50 * (Real.sqrt (X : ℝ) * (N j : ℝ)) + 50 * ((z1 : ℝ) * (N j : ℝ)) +
          50 * ((X : ℝ) / (X : ℝ) ^ (7 / 100 : ℝ)) := by ring
      have hnn1 : 0 ≤ Real.sqrt (X : ℝ) * (N j : ℝ) := by positivity
      have hnn2 : 0 ≤ (z1 : ℝ) * (N j : ℝ) := by positivity
      have hnn3 : 0 ≤ (X : ℝ) / (X : ℝ) ^ (7 / 100 : ℝ) := by positivity
      linarith only [hexp, hrhs, h1, h2, h3, hX_div_Nj, hnn1, hnn2, hnn3]
    have ht_diag : (3 / 2) * ((Pj j).card : ℝ) *
          ((Real.pi / 2) * (M j : ℝ) / (N j : ℝ) + 20 * Real.sqrt ((M j : ℝ) / (N j : ℝ)) + 58) ≤
        (50 * (Real.sqrt (X : ℝ) + (z1 : ℝ))) * (N j : ℝ) + 50 * ((X : ℝ) / (X : ℝ) ^ (7 / 100 : ℝ)) := by
      have h1 : ((Pj j).card : ℝ) * ((Real.pi / 2) * (M j : ℝ) / (N j : ℝ)) ≤ 2 * ((X : ℝ) / (N j : ℝ)) := by
        have ha := mul_le_mul hPj_leN (div_le_div_of_nonneg_right
          (show (Real.pi / 2) * (M j : ℝ) ≤ 2 * ((X : ℝ) / (N j : ℝ)) by nlinarith only [hpi, hM_le_XN, hXpos, hNj_pos, (by positivity : (0 : ℝ) ≤ (M j : ℝ))]) hNj_pos.le) (by positivity) hNj_pos.le
        have hb : (N j : ℝ) * (2 * ((X : ℝ) / (N j : ℝ)) / (N j : ℝ)) = 2 * ((X : ℝ) / (N j : ℝ)) := by field_simp [hNj_pos.ne']
        linarith only [ha, hb]
      have h2 : ((Pj j).card : ℝ) * Real.sqrt ((M j : ℝ) / (N j : ℝ)) ≤ Real.sqrt (X : ℝ) * (N j : ℝ) := by
        have ha := mul_le_mul hPj_leN hsq_MN (Real.sqrt_nonneg _) hNj_pos.le
        have hb : (N j : ℝ) * (Real.sqrt (X : ℝ) / (N j : ℝ)) = Real.sqrt (X : ℝ) := by field_simp [hNj_pos.ne']
        have hN1 : (1 : ℝ) ≤ (N j : ℝ) := by exact_mod_cast (by omega : 1 ≤ N j)
        nlinarith only [ha, hb, hN1, Real.sqrt_nonneg (X : ℝ)]
      have h3 : 87 * ((Pj j).card : ℝ) ≤ (z1 : ℝ) * (N j : ℝ) := by
        have hz1_1 : (1 : ℝ) ≤ (z1 : ℝ) := by exact_mod_cast hz1_pos_nat
        nlinarith only [hPj_5, hz1_1, hNj_pos]
      have hexp : (3 / 2) * ((Pj j).card : ℝ) *
            ((Real.pi / 2) * (M j : ℝ) / (N j : ℝ) + 20 * Real.sqrt ((M j : ℝ) / (N j : ℝ)) + 58) =
          (3 / 2) * (((Pj j).card : ℝ) * ((Real.pi / 2) * (M j : ℝ) / (N j : ℝ))) +
          30 * (((Pj j).card : ℝ) * Real.sqrt ((M j : ℝ) / (N j : ℝ))) +
          87 * ((Pj j).card : ℝ) := by ring
      have hrhs : (50 * (Real.sqrt (X : ℝ) + (z1 : ℝ))) * (N j : ℝ) + 50 * ((X : ℝ) / (X : ℝ) ^ (7 / 100 : ℝ)) =
          50 * (Real.sqrt (X : ℝ) * (N j : ℝ)) + 50 * ((z1 : ℝ) * (N j : ℝ)) +
          50 * ((X : ℝ) / (X : ℝ) ^ (7 / 100 : ℝ)) := by ring
      have hnn1 : 0 ≤ Real.sqrt (X : ℝ) * (N j : ℝ) := by positivity
      have hnn2 : 0 ≤ (z1 : ℝ) * (N j : ℝ) := by positivity
      have hnn3 : 0 ≤ (X : ℝ) / (X : ℝ) ^ (7 / 100 : ℝ) := by positivity
      linarith only [hexp, hrhs, h1, h2, h3, hX_div_Nj, hnn1, hnn2, hnn3]
    have hlhs_eq : (3 / 2) * ((Pj j).card : ℝ) *
          (((Q1 j).card : ℝ) * ((Real.pi / 2) * (M j : ℝ) / (N j : ℝ) + 20 * Real.sqrt ((M j : ℝ) / (N j : ℝ)) + 58) +
           ((Q3 j).card : ℝ) * ((Real.pi / 4) * (M j : ℝ) / (N j : ℝ) ^ 2 + 10 * Real.sqrt ((M j : ℝ) / (N j : ℝ) ^ 2) + 29)) +
        (3 / 2) * ((Pj j).card : ℝ) *
          ((Real.pi / 2) * (M j : ℝ) / (N j : ℝ) + 20 * Real.sqrt ((M j : ℝ) / (N j : ℝ)) + 58) =
        (3 / 2) * ((Pj j).card : ℝ) * ((Q1 j).card : ℝ) * ((Real.pi / 2) * (M j : ℝ) / (N j : ℝ)) +
        (3 / 2) * ((Pj j).card : ℝ) * ((Q1 j).card : ℝ) * (20 * Real.sqrt ((M j : ℝ) / (N j : ℝ)) + 58) +
        (3 / 2) * ((Pj j).card : ℝ) * ((Q3 j).card : ℝ) *
          ((Real.pi / 4) * (M j : ℝ) / (N j : ℝ) ^ 2 + 10 * Real.sqrt ((M j : ℝ) / (N j : ℝ) ^ 2) + 29) +
        (3 / 2) * ((Pj j).card : ℝ) *
          ((Real.pi / 2) * (M j : ℝ) / (N j : ℝ) + 20 * Real.sqrt ((M j : ℝ) / (N j : ℝ)) + 58) := by ring
    have hrhs_eq : (200 * (X : ℝ) / (X : ℝ) ^ (7 / 100 : ℝ)) = 200 * ((X : ℝ) / (X : ℝ) ^ (7 / 100 : ℝ)) := by ring
    have hnnX : 0 ≤ (X : ℝ) / (X : ℝ) ^ (7 / 100 : ℝ) := by positivity
    linarith only [hlhs_eq, hrhs_eq, ht_Q1_main, ht_Q1_lo, ht_Q3, ht_diag, hnnX]
  have hsum_all := Finset.sum_le_sum hbox_err
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_all
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_all
  have hp1 : (1 / 4000 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) * (∑ j ∈ Finset.range J, ∑ z ∈ Z j, (1 : ℝ) / (gnorm z : ℝ)) ≤
      (5 / 2000) * ((X : ℝ) / Real.log (X : ℝ)) := by
    calc _ ≤ (1 / 4000 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) * 10 :=
            mul_le_mul_of_nonneg_left hsum_inv_Z (by positivity)
      _ = (5 / 2000) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
  have hp2 : 200 * (Real.sqrt (X : ℝ) + (z1 : ℝ)) * (∑ j ∈ Finset.range J, (N j : ℝ)) ≤
      (1 / 4000) * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hgeom := sum_geomGrid_le a J (by omega)
    have hz1_sq : (z1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact hz1_le_pow.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    have hNJ_pow : (N J : ℝ) ≤ 2 * (X : ℝ) ^ (496 / 1000 : ℝ) := by
      have : (N J : ℝ) ≤ 2 * (z1 : ℝ) := by exact_mod_cast hNJ_le_2z1
      linarith
    have hpow_prod : Real.sqrt (X : ℝ) * (X : ℝ) ^ (496 / 1000 : ℝ) = (X : ℝ) / (X : ℝ) ^ (4 / 1000 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos, eq_div_iff (by positivity), ← Real.rpow_add hXpos]
      norm_num
    have hpow_le : (10 ^ 8 : ℝ) * Real.log (X : ℝ) / (X : ℝ) ^ (4 / 1000 : ℝ) ≤ 1 / 4000 := by
      have hl3 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by
        have : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
        calc Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ 1 := (pow_one _).symm
          _ ≤ (Real.log (X : ℝ)) ^ 3 := pow_le_pow_right₀ this (by norm_num)
      have hxp : (X : ℝ) ^ (1 / 224000 : ℝ) ≤ (X : ℝ) ^ (4 / 1000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have h1 : (10 ^ 8 : ℝ) * Real.log (X : ℝ) / (X : ℝ) ^ (4 / 1000 : ℝ) ≤
          (10 ^ 10 : ℝ) * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (1 / 224000 : ℝ) :=
        div_le_div₀ (by positivity) (by nlinarith) (by positivity) hxp
      linarith [he3]
    calc 200 * (Real.sqrt (X : ℝ) + (z1 : ℝ)) * (∑ j ∈ Finset.range J, (N j : ℝ))
        ≤ 200 * (2 * Real.sqrt (X : ℝ)) * (100000 * (2 * (X : ℝ) ^ (496 / 1000 : ℝ))) :=
            mul_le_mul (by linarith) (hgeom.trans (mul_le_mul_of_nonneg_left hNJ_pow (by norm_num)))
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 80000000 * (Real.sqrt (X : ℝ) * (X : ℝ) ^ (496 / 1000 : ℝ)) := by ring
      _ ≤ 10 ^ 8 * ((X : ℝ) / (X : ℝ) ^ (4 / 1000 : ℝ)) := by
            rw [hpow_prod]; nlinarith [(by positivity : (0 : ℝ) ≤ (X : ℝ) / (X : ℝ) ^ (4 / 1000 : ℝ))]
      _ = ((10 ^ 8 : ℝ) * Real.log (X : ℝ) / (X : ℝ) ^ (4 / 1000 : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by
            field_simp [hlogX_pos.ne', (show (X : ℝ) ^ (4 / 1000 : ℝ) ≠ 0 by positivity)]
      _ ≤ (1 / 4000) * ((X : ℝ) / Real.log (X : ℝ)) := mul_le_mul_of_nonneg_right hpow_le (by positivity)
  have hp3 : (J : ℝ) * (200 * (X : ℝ) / (X : ℝ) ^ (7 / 100 : ℝ)) ≤
      (1 / 4000) * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hpow_le : (4 * 10 ^ 7 : ℝ) * (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ (7 / 100 : ℝ) ≤ 1 / 4000 := by
      have hl3 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      have hxp : (X : ℝ) ^ (1 / 224000 : ℝ) ≤ (X : ℝ) ^ (7 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have h1 : (4 * 10 ^ 7 : ℝ) * (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ (7 / 100 : ℝ) ≤
          (10 ^ 10 : ℝ) * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (1 / 224000 : ℝ) :=
        div_le_div₀ (by positivity) (by nlinarith) (by positivity) hxp
      linarith [he3]
    calc (J : ℝ) * (200 * (X : ℝ) / (X : ℝ) ^ (7 / 100 : ℝ))
        ≤ (200000 * Real.log (X : ℝ)) * (200 * (X : ℝ) / (X : ℝ) ^ (7 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_right hJ_bound (by positivity)
      _ = ((4 * 10 ^ 7 : ℝ) * (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ (7 / 100 : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by
            field_simp [hlogX_pos.ne', (show (X : ℝ) ^ (7 / 100 : ℝ) ≠ 0 by positivity)]; ring
      _ ≤ (1 / 4000) * ((X : ℝ) / Real.log (X : ℝ)) := mul_le_mul_of_nonneg_right hpow_le (by positivity)
  linarith

set_option maxHeartbeats 800000 in
/-- **Pillar 3 Main Theorem (`typeII_grh_buchstab_bound`)**:
For all sufficiently large `X`, setting `z0 = ⌊X^{8/100}⌋₊`, `z1 = ⌊X^{496/1000}⌋₊`, `X' = X + X / 25000`:
`∑_{z0 ≤ p < z1, p ≡ 1 (4)} siftedSumDiv X p p`
`≤ (1 / 2) * partialBias z0 * (∑_{z0 ≤ p < z1, p ≡ 1 (4)} (ballSiftedDiv X' p p).card)`
`  + (1 / 100) * partialBias z0 * (X / log X)`. -/
theorem typeII_grh_buchstab_bound :
    ∃ X₀ : ℕ, 10000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z0 := ⌊(X : ℝ) ^ (8 / 100 : ℝ)⌋₊
      let z1 := ⌊(X : ℝ) ^ (496 / 1000 : ℝ)⌋₊
      let X' := X + X / 25000
      ∑ p ∈ (Finset.Ico z0 z1).filter (fun p => Nat.Prime p ∧ p % 4 = 1), siftedSumDiv X p p ≤
        (1 / 2) * partialBias z0 *
          (∑ p ∈ (Finset.Ico z0 z1).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
            ((ballSiftedDiv X' p p).card : ℝ)) +
        (1 / 100) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := by
  obtain ⟨X_disp, hX_disp, hdisp_all⟩ := dispersion_siftedBall
  obtain ⟨Cup, hCup, hZ_up⟩ := oddEvenPrimes_card_upper
  obtain ⟨Cmert, hCmert, hmert⟩ := gMertens_sum_inv_error
  have hE1 : ∀ᶠ x : ℝ in atTop,
      (1000000 : ℝ) ≤ x ^ (7 / 100 : ℝ) ∧ x ^ (7 / 100 : ℝ) + 2 ≤ x ^ (8 / 100 : ℝ) ∧
      x ^ (8 / 100 : ℝ) + 2 ≤ x ^ (496 / 1000 : ℝ) := by
    have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 100)).eventually (eventually_ge_atTop (1000000 : ℝ))
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually (eventually_ge_atTop (4 : ℝ))
    filter_upwards [h1, h2, eventually_ge_atTop (10000 : ℝ)] with x hx1 hx2 hx10
    have hx1' : (1 : ℝ) ≤ x := by linarith
    have ha : x ^ (7 / 100 : ℝ) * x ^ (1 / 100 : ℝ) = x ^ (8 / 100 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
    have hb : x ^ (8 / 100 : ℝ) * x ^ (416 / 1000 : ℝ) = x ^ (496 / 1000 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
    have hc : (4 : ℝ) ≤ x ^ (416 / 1000 : ℝ) := hx2.trans (Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num))
    have h8 : (1000000 : ℝ) ≤ x ^ (8 / 100 : ℝ) := by nlinarith
    exact ⟨hx1, by nlinarith, by nlinarith⟩
  have hE2 : ∀ᶠ x : ℝ in atTop,
      (1000000 : ℝ) * (Cup + Cmert + 1) / Real.log x ≤ 1 / 10000 ∧ (1000 : ℝ) ≤ Real.log x := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1000 (10 ^ 10 * (Cup + Cmert + 1))))] with x hx
    have h1 : (1000 : ℝ) ≤ Real.log x := (le_max_left _ _).trans hx
    have h2 : 10 ^ 10 * (Cup + Cmert + 1) ≤ Real.log x := (le_max_right _ _).trans hx
    refine ⟨?_, h1⟩
    rw [div_le_iff₀ (by linarith)]; nlinarith [hCup, hCmert]
  have hE3 : ∀ᶠ x : ℝ in atTop,
      (10 ^ 10 : ℝ) * (Real.log x) ^ 3 / x ^ (1 / 224000 : ℝ) ≤ 1 / 10000 := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / (4 * 224000) by norm_num)
    have h2 := h1.bound (show (0 : ℝ) < 1 by norm_num)
    have h3 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / (4 * 224000) by norm_num)).eventually
      (eventually_ge_atTop ((10 ^ 14 : ℝ)))
    filter_upwards [h2, h3, eventually_ge_atTop (4 : ℝ)] with x hx hbig hx4
    have hxpos : 0 < x := by linarith
    have hlpos : 0 < Real.log x := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg hlpos.le, Real.norm_of_nonneg (by positivity), one_mul] at hx
    have hpow : (Real.log x) ^ 3 ≤ x ^ (3 / (4 * 224000) : ℝ) := by
      calc (Real.log x) ^ 3 ≤ (x ^ (1 / (4 * 224000) : ℝ)) ^ 3 := pow_le_pow_left₀ hlpos.le hx 3
        _ = x ^ (3 / (4 * 224000) : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
    have hprod : x ^ (3 / (4 * 224000) : ℝ) * x ^ (1 / (4 * 224000) : ℝ) = x ^ (1 / 224000 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hxpos _), ← hprod]
    have h1' := mul_le_mul hbig hpow (by positivity) (by positivity)
    linarith
  have hE4 : ∀ᶠ x : ℝ in atTop, (4 : ℝ) ≤ x ^ (1 / 224000 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 224000)).eventually (eventually_ge_atTop (4 : ℝ))
  have hAll := hE1.and (hE2.and (hE3.and hE4))
  rw [Filter.eventually_atTop] at hAll
  obtain ⟨X_thr, hX_thr⟩ := hAll
  let X₀ : ℕ := max (max 100000 X_disp) ⌈X_thr⌉₊
  refine ⟨X₀, by dsimp [X₀]; omega, fun X hX => ?_⟩
  intro z0 z1 X'
  have hX_disp_le : X_disp ≤ X := ((le_max_right 100000 X_disp).trans (le_max_left _ _)).trans hX
  have hX_100k : 100000 ≤ X := ((le_max_left 100000 X_disp).trans (le_max_left _ _)).trans hX
  have hX_ge : X_thr ≤ (X : ℝ) := (Nat.le_ceil X_thr).trans (by exact_mod_cast (le_max_right _ _).trans hX)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  obtain ⟨⟨he1a, he1b, he1c⟩, ⟨he2a, he2b⟩, he3, he4⟩ := hX_thr (X : ℝ) hX_ge
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hz0_lo : (X : ℝ) ^ (7 / 100 : ℝ) + 1 ≤ (z0 : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((X : ℝ) ^ (8 / 100 : ℝ))
    dsimp only [z0]; linarith
  have ha_ge_pow : (X : ℝ) ^ (7 / 100 : ℝ) ≤ ((z0 - 1 : ℕ) : ℝ) := by
    have hz0_ge2 : 2 ≤ z0 := by
      have : (2 : ℝ) ≤ (z0 : ℝ) := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have ha_1M : 1000000 ≤ z0 - 1 := by
    have : (1000000 : ℝ) ≤ ((z0 - 1 : ℕ) : ℝ) := he1a.trans ha_ge_pow
    exact_mod_cast this
  have hz0_lt_z1 : z0 < z1 := by
    have h1 : (z0 : ℝ) ≤ (X : ℝ) ^ (8 / 100 : ℝ) := Nat.floor_le (by positivity)
    have h2 := Nat.lt_floor_add_one ((X : ℝ) ^ (496 / 1000 : ℝ))
    have h3 : (z0 : ℝ) + 1 < (z1 : ℝ) := by dsimp only [z1]; linarith
    exact_mod_cast (show (z0 : ℝ) < (z1 : ℝ) by linarith)
  have hz1_le_pow : (z1 : ℝ) ≤ (X : ℝ) ^ (496 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hz1_ge_pow : (X : ℝ) ^ (496 / 1000 : ℝ) / 2 ≤ (z1 : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((X : ℝ) ^ (496 / 1000 : ℝ))
    dsimp only [z1]; linarith
  set a : ℕ := z0 - 1
  have hexJ : ∃ k : ℕ, z1 ≤ geomGrid a k := ⟨z1, by have := geomGrid_ge a z1; omega⟩
  classical
  set J : ℕ := Nat.find hexJ
  have hNJ_ge : z1 ≤ geomGrid a J := Nat.find_spec hexJ
  have hJ_pos : 1 ≤ J := by
    by_contra h0
    have hJ0 : J = 0 := by omega
    rw [hJ0, geomGrid] at hNJ_ge; omega
  have hNj_lt : ∀ j < J, geomGrid a j < z1 := fun j hj => lt_of_not_ge (Nat.find_min hexJ hj)
  have hNJ_le : geomGrid a J ≤ z1 + z1 / 50000 := by
    have hprev := hNj_lt (J - 1) (by omega)
    have hst := (geomGrid_step_bounds a (J - 1) (by omega)).2.2.2
    rw [show J - 1 + 1 = J by omega] at hst
    have hdiv_le : geomGrid a (J - 1) / 50000 ≤ z1 / 50000 := Nat.div_le_div_right hprev.le
    omega
  have hNJ_le_2z1 : geomGrid a J ≤ 2 * z1 := by omega
  have hJ_bound : (J : ℝ) ≤ 200000 * Real.log (X : ℝ) := by
    have hprev := hNj_lt (J - 1) (by omega)
    have hexp := geomGrid_exp_lower a (J - 1) (by omega)
    have hle_X : (geomGrid a (J - 1) : ℝ) ≤ (X : ℝ) := by
      have : (geomGrid a (J - 1) : ℝ) ≤ (z1 : ℝ) := by exact_mod_cast hprev.le
      have hpow : (X : ℝ) ^ (496 / 1000 : ℝ) ≤ (X : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (496 / 1000 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
      linarith
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
    have hpow_le : (1 + 1 / (100000 : ℝ)) ^ (J - 1) ≤ (X : ℝ) := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1 / 100000) (J - 1)]
    have hlog_pow := Real.log_le_log (by positivity) hpow_le
    rw [Real.log_pow] at hlog_pow
    have hlog_step : (1 / (150000 : ℝ)) ≤ Real.log (1 + 1 / (100000 : ℝ)) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 100000)
      norm_num at h1 ⊢; linarith
    have hJm1 : ((J - 1 : ℕ) : ℝ) ≤ 150000 * Real.log (X : ℝ) := by nlinarith
    rw [Nat.cast_sub hJ_pos, Nat.cast_one] at hJm1
    linarith
  let N : ℕ → ℕ := geomGrid a
  let M : ℕ → ℕ := fun j => X / N j
  let zs : ℕ → ℕ := fun j => max 5 ⌊(M j : ℝ) ^ (1 / 112000 : ℝ)⌋₊
  let Z : ℕ → Finset GaussianInt := fun j => oddEvenPrimes (N j) (N (j + 1))
  let Pj : ℕ → Finset ℕ := fun j => (Finset.Ioc (N j) (N (j + 1))).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  let Q1 : ℕ → Finset ℕ := fun j => (Finset.Ico (N j) (N (j + 1))).filter (fun q => Nat.Prime q ∧ q % 4 = 1)
  let Q3 : ℕ → Finset ℕ := fun j => (Finset.Ico (N j) (N (j + 1))).filter (fun q => Nat.Prime q ∧ q % 4 = 3 ∧ q ^ 2 ≤ M j)
  have hbox_facts : ∀ j ∈ Finset.range J,
      (5 ≤ zs j ∧ N (j + 1) ≤ 2 * N j ∧
       (X : ℝ) ^ (1 / 224000 : ℝ) / 2 ≤ (zs j : ℝ) ∧
       sieveV0 (zs j) ≤ 6 / Real.log (zs j : ℝ) ∧
       ∑ p ∈ Pj j, siftedSumDiv X p p ≤
         (1 / 2) * partialBias z0 * (((zs j : ℝ) - 1) / ((zs j : ℝ) - 2)) *
           (∑ p ∈ Pj j, ((ballSiftedDiv X' p p).card : ℝ)) +
         (1 / (10 : ℝ) ^ 12) * ((M j : ℝ) * ((Z j).card : ℝ) * sieveV1 (zs j)) +
         (3 / 2) * ((Pj j).card : ℝ) *
           (((Q1 j).card : ℝ) * ((Real.pi / 2) * (M j : ℝ) / (N j : ℝ) + 20 * Real.sqrt ((M j : ℝ) / (N j : ℝ)) + 58) +
            ((Q3 j).card : ℝ) * ((Real.pi / 4) * (M j : ℝ) / (N j : ℝ) ^ 2 + 10 * Real.sqrt ((M j : ℝ) / (N j : ℝ) ^ 2) + 29)) +
         (3 / 2) * ((Pj j).card : ℝ) * ((Real.pi / 2) * (M j : ℝ) / (N j : ℝ) + 20 * Real.sqrt ((M j : ℝ) / (N j : ℝ)) + 58)) := by
    intro j hj
    have hjlt : j < J := Finset.mem_range.1 hj
    have hNj_ge_a : a ≤ N j := by dsimp only [N]; have := geomGrid_ge a j; omega
    have hNj_ge_pow : (X : ℝ) ^ (7 / 100 : ℝ) ≤ (N j : ℝ) := ha_ge_pow.trans (by exact_mod_cast hNj_ge_a)
    have hNj_le_pow : (N j : ℝ) ≤ (X : ℝ) ^ (496 / 1000 : ℝ) :=
      (show (N j : ℝ) ≤ (z1 : ℝ) by exact_mod_cast (hNj_lt j hjlt).le).trans hz1_le_pow
    have hst := geomGrid_step_bounds a j (by omega)
    have hd := hdisp_all X (N j) (N (j + 1)) hX_disp_le hNj_ge_pow hNj_le_pow hst.1 hst.2.1 hst.2.2.1
    have hMN1 : (X / N j) * N (j + 1) ≤ X' := by
      have hMN0 : (X / N j) * N j ≤ X := Nat.div_mul_le_self X (N j)
      have hdiv50 : (X / N j) * (N j / 50000) ≤ X / 50000 := by
        refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
        have h1 : (N j / 50000) * 50000 ≤ N j := Nat.div_mul_le_self (N j) 50000
        have h2 : (X / N j) * (N j / 50000) * 50000 = (X / N j) * ((N j / 50000) * 50000) := by ring
        rw [h2]; exact (Nat.mul_le_mul_left _ h1).trans hMN0
      have h50_25 : X / 50000 ≤ X / 25000 := Nat.div_le_div_left (by norm_num) (by norm_num)
      dsimp only [X', N] at hMN0 hdiv50 ⊢
      rw [hst.2.2.2, mul_add]; omega
    have hzs_5 : 5 ≤ zs j := le_max_left _ _
    have hzs_z0 : zs j ≤ z0 := hd.2.2.2.2
    have hzs_Nj : zs j ≤ N j := by
      have hz0_le : z0 ≤ a + 1 := by omega
      by_cases hj0 : j = 0
      · subst hj0
        have h1 : (zs 0 : ℝ) ≤ (X : ℝ) ^ (7 / 100 : ℝ) := by
          have hM0_le : (M 0 : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X (N 0)
          have hM0_pos : (0 : ℝ) < (M 0 : ℝ) := by
            have : 1 ≤ M 0 := Nat.div_pos (by
              have hlt : N 0 < z1 := hNj_lt 0 hjlt
              have hzx : (z1 : ℝ) ≤ (X : ℝ) := hz1_le_pow.trans
                ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (496 / 1000 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one]))
              have : z1 ≤ X := by exact_mod_cast hzx
              omega) (by omega)
            exact_mod_cast this
          have hfl_le : (⌊(M 0 : ℝ) ^ (1 / 112000 : ℝ)⌋₊ : ℝ) ≤ (X : ℝ) ^ (1 / 112000 : ℝ) :=
            (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow hM0_pos.le hM0_le (by norm_num))
          have hpow_le : (X : ℝ) ^ (1 / 112000 : ℝ) ≤ (X : ℝ) ^ (7 / 100 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          have h5_le : (5 : ℝ) ≤ (X : ℝ) ^ (7 / 100 : ℝ) := by linarith
          dsimp only [zs]; push_cast; exact max_le h5_le (hfl_le.trans hpow_le)
        exact_mod_cast (h1.trans hNj_ge_pow)
      · have : a + 1 ≤ N j := by dsimp only [N]; have := geomGrid_ge a j; omega
        omega
    have hM_sqrtX : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (M j : ℝ) := by
      have hNj_pos : (0 : ℝ) < (N j : ℝ) := by exact_mod_cast (by omega : 0 < N j)
      have hdiv : (X : ℝ) / (N j : ℝ) - 1 ≤ (M j : ℝ) := by
        have h1 : (X : ℝ) < ((M j + 1 : ℕ) : ℝ) * (N j : ℝ) := by
          rw [mul_comm]
          exact_mod_cast Nat.lt_mul_div_succ X (by omega : 0 < N j)
        push_cast at h1; rw [sub_le_iff_le_add, div_le_iff₀ hNj_pos]; linarith
      have hxn : (X : ℝ) ^ (504 / 1000 : ℝ) ≤ (X : ℝ) / (N j : ℝ) := by
        rw [le_div_iff₀ hNj_pos]
        calc (X : ℝ) ^ (504 / 1000 : ℝ) * (N j : ℝ)
            ≤ (X : ℝ) ^ (504 / 1000 : ℝ) * (X : ℝ) ^ (496 / 1000 : ℝ) :=
                mul_le_mul_of_nonneg_left hNj_le_pow (by positivity)
          _ = (X : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
      have hmul : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (4 / 1000 : ℝ) = (X : ℝ) ^ (504 / 1000 : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      have h4pow : (4 : ℝ) ≤ (X : ℝ) ^ (4 / 1000 : ℝ) :=
        he4.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      have h12 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
      nlinarith
    have hzs_lo : (X : ℝ) ^ (1 / 224000 : ℝ) / 2 ≤ (zs j : ℝ) := by
      have h1 : (X : ℝ) ^ (1 / 224000 : ℝ) = ((X : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 112000 : ℝ) := by
        rw [← Real.rpow_mul hXpos.le]; norm_num
      have h2 := Real.rpow_le_rpow (by positivity) hM_sqrtX (by norm_num : (0 : ℝ) ≤ 1 / 112000)
      linarith [hd.2.2.2.1]
    have hN1_2N0 : N (j + 1) ≤ 2 * N j := by dsimp only [N]; omega
    have hbox := box_siftedSumDiv_upper X (N j) (N (j + 1)) X' z0 (zs j) (by omega) hst.1 hN1_2N0
      hzs_5 hzs_z0 hzs_Nj hMN1 hd.1 hd.2.1
    exact ⟨hzs_5, hN1_2N0, hzs_lo, hd.2.2.1, hbox⟩
  have hP_disj : ∀ j1 ∈ Finset.range J, ∀ j2 ∈ Finset.range J, j1 ≠ j2 → Disjoint (Pj j1) (Pj j2) := by
    intro j1 _ j2 _ hne
    rw [Finset.disjoint_left]; intro p h1 h2
    have hi1 := Finset.mem_Ioc.1 (Finset.mem_filter.1 h1).1
    have hi2 := Finset.mem_Ioc.1 (Finset.mem_filter.1 h2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : N (j1 + 1) ≤ N j2 := (geomGrid_strictMono a).monotone (by omega); omega
    · have : N (j2 + 1) ≤ N j1 := (geomGrid_strictMono a).monotone (by omega); omega
  have hP_biU : (Finset.range J).biUnion Pj =
      (Finset.Ioc a (N J)).filter (fun p => Nat.Prime p ∧ p % 4 = 1) := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc, Pj]
    constructor
    · rintro ⟨j, hj, ⟨h1, h2⟩, hpr, hp4⟩
      have ha_le : a ≤ N j := by dsimp only [N]; have := geomGrid_ge a j; omega
      have hNJ : N (j + 1) ≤ N J := (geomGrid_strictMono a).monotone (by omega)
      exact ⟨⟨by omega, by omega⟩, hpr, hp4⟩
    · rintro ⟨⟨h1, h2⟩, hpr, hp4⟩
      have hex : ∃ k : ℕ, p ≤ N k := ⟨J, h2⟩
      set k := Nat.find hex
      have hk_ge : p ≤ N k := Nat.find_spec hex
      have hk_pos : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by omega
        rw [hk0] at hk_ge; dsimp only [N, geomGrid] at hk_ge; omega
      have hk_le : k ≤ J := Nat.find_min' hex h2
      have hprev : N (k - 1) < p := lt_of_not_ge (Nat.find_min hex (by omega))
      refine ⟨k - 1, by omega, ⟨hprev, ?_⟩, hpr, hp4⟩
      rwa [show k - 1 + 1 = k by omega]
  have hIco_sub : (Finset.Ico z0 z1).filter (fun p => Nat.Prime p ∧ p % 4 = 1) ⊆
      (Finset.Ioc a (N J)).filter (fun p => Nat.Prime p ∧ p % 4 = 1) := by
    intro p hp; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at hp ⊢
    have hNJ_ge' : z1 ≤ N J := hNJ_ge
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hlhs_le : ∑ p ∈ (Finset.Ico z0 z1).filter (fun p => Nat.Prime p ∧ p % 4 = 1), siftedSumDiv X p p ≤
      ∑ j ∈ Finset.range J, ∑ p ∈ Pj j, siftedSumDiv X p p := by
    rw [← Finset.sum_biUnion hP_disj, hP_biU]
    exact Finset.sum_le_sum_of_subset_of_nonneg hIco_sub (fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hsum_boxes := Finset.sum_le_sum fun j hj => (hbox_facts j hj).2.2.2.2
  simp only [Finset.sum_add_distrib] at hsum_boxes
  have hsum_inv_Z := typeII_mertens_Z_sum X a z1 J Cup Cmert hCup hCmert hmert
    hX_100k ha_1M ha_ge_pow hz1_le_pow hNJ_le_2z1 he2a he2b he4
  have hMain_sum := typeII_main_term_sum X z0 z1 J zs Cup Cmert hCup hCmert hZ_up
    hX_100k ha_1M hz0_lt_z1 hz1_le_pow hz1_ge_pow hNJ_ge hNJ_le hNJ_le_2z1
    he1a he2a he2b he3 he4 (fun j hj => (hbox_facts j hj).1) (fun j hj => (hbox_facts j hj).2.2.1)
  have hCS_sum := typeII_cs_sum_bound X a J zs hX_100k he2b he4 hsum_inv_Z
    (fun j hj => (hbox_facts j hj).2.1) (fun j hj => (hbox_facts j hj).2.2.1)
    (fun j hj => (hbox_facts j hj).2.2.2.1)
  have hQ_diag_sum := typeII_q_diag_sum_bound X a z1 J Cup Cmert hCup hCmert hZ_up
    hX_100k ha_1M ha_ge_pow hz1_le_pow (by omega) hNj_lt hNJ_le_2z1 hJ_bound he2a he2b he3 hsum_inv_Z
  have hpb_half : (1 / 2 : ℝ) ≤ partialBias z0 := (partialBias_bounds z0).1
  have h5_le : (5 / 1000 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) ≤
      (1 / 100) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := by
    have : (5 / 1000 : ℝ) ≤ (1 / 100) * partialBias z0 := by linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  linarith

end FouvryIwaniec1997
