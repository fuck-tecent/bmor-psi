import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickSieve

/- BrickAuxLowCertTest -/
section

/-! Passing from positive divisor sums to the congruence test on either side
of the centre. Adapted from Wang2.Count.residue in WeakChenLi2026S2SieveLower/
CentralCount.lean (Goldbach-Proofs 64cc7901, Apache-2.0), based on logtrusoul's
RoughSemiprimeJointTenth/CentralCount.lean (535756d1, Apache-2.0). -/

open Finset Filter Dyadic2k.RI WangSieve
open Wang2.Pack (Weight Capped)
open BB.Blocks (Site)

namespace EXBrick

lemma testSum_of_diff {k L m n : ℕ} {w : Weight} (hc : Capped (2^k) 0.595 w)
    (hn : n ≠ 0) (hd : ∀ d, m % d = L % d ↔ d ∣ n) :
    testSum k L m w = divisorSum w n := by
  simp only [testSum, mul_ite, mul_one, mul_zero, ← sum_filter, divisorSum]
  apply sum_subset
  · intro d h
    exact Nat.mem_divisors.mpr ⟨(hd d).mp (mem_filter.mp h).2, hn⟩
  · intro d h hh
    by_contra he
    have h1 : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast (by positivity : 0 < (2:ℕ)^k)
    have h2 : d ≤ 2^k := Nat.cast_le.mp (((hc d he).le.trans
      (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.595:ℝ) ≤ 1))).trans_eq
        (Real.rpow_one _))
    exact hh (mem_filter.mpr ⟨mem_Icc.mpr ⟨Wang2.Pack.pos he,h2⟩,
      (hd d).mpr (Nat.mem_divisors.mp h).1⟩)

lemma testSum_nonneg {k L : ℕ} {w : Weight} (hc : Capped (2^k) 0.595 w)
    (hp : ∀ n : ℕ, n ≠ 0 → 0 ≤ divisorSum w n) :
    ∀ m : ℕ, m ≠ L → 0 ≤ testSum k L m w := by
  intro m hm
  rcases hm.lt_or_gt with h | h
  · have hn := (Nat.sub_pos_of_lt h).ne'
    rw [testSum_of_diff hc hn (fun _ => Nat.modEq_iff_dvd' h.le)]
    exact hp _ hn
  · have hn := (Nat.sub_pos_of_lt h).ne'
    rw [testSum_of_diff hc hn (fun _ => eq_comm.trans (Nat.modEq_iff_dvd' h.le))]
    exact hp _ hn

private lemma cap_lt :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L → ((2^k:ℕ):ℝ)^(0.595:ℝ) < (L:ℝ)^(0.7:ℝ) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.105)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_on_block (ht.eventually_gt_atTop ((2:ℝ)^(0.595:ℝ)))] with k h L s
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr s.pos
  have ht' : (2:ℝ)^(0.595:ℝ) < (L:ℝ)^(0.105:ℝ) := h L s.low
  calc
    ((2^k:ℕ):ℝ)^(0.595:ℝ) ≤ (2*(L:ℝ))^(0.595:ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast s.low) (by norm_num)
    _ = (2:ℝ)^(0.595:ℝ) * (L:ℝ)^(0.595:ℝ) :=
      Real.mul_rpow (by norm_num) hp.le
    _ < (L:ℝ)^(0.105:ℝ) * (L:ℝ)^(0.595:ℝ) :=
      mul_lt_mul_of_pos_right ht' (by positivity)
    _ = (L:ℝ)^(0.7:ℝ) := by rw [← Real.rpow_add hp]; norm_num

theorem point_hit :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L → ∀ w : Weight, Capped (2^k) 0.595 w →
      (∀ n : ℕ, n ≠ 0 → 0 ≤ divisorSum w n) → w 1 = 1 →
      (∀ m : ℕ, m ≠ L → 0 ≤ testSum k L m w) ∧
      (∀ m : ℕ, m < L → (L-m).Prime → (L:ℝ)^(0.7:ℝ) ≤ (L-m:ℕ) →
        1 ≤ testSum k L m w) := by
  filter_upwards [cap_lt] with k hh L s w hc hp h1
  refine ⟨testSum_nonneg hc hp, ?_⟩
  intro m hm hpr hbig
  have hz : w (L-m) = 0 := by
    by_contra he
    exact (hh L s).not_ge (hbig.trans (hc _ he).le)
  rw [testSum_of_diff hc hpr.ne_zero (fun _ => Nat.modEq_iff_dvd' hm.le),
    divisorSum, hpr.divisors, sum_insert (by simpa using hpr.ne_one.symm), sum_singleton,
    h1, hz, add_zero]

end EXBrick

end
