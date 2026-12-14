import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxLowCertTest

/- BrickAuxLowCert -/
section

/-! A single Rosser upper weight. We use the level and density arguments
from WangSieve in PortWangSieveS1BaseCountLowerPremise (Sieve.lean,
Density.lean and MainTerm.lean, Goldbach-Proofs). At sieve parameter three
the Euler constants cancel and the limiting cost is 25/3. -/

open Finset Filter Dyadic2k.RI WangSieve
open Wang2.Pack (Weight Capped Small)
open BB.Blocks (Site)
noncomputable section

namespace EXBrick

private lemma upper_ratio :
    ∀ᶠ N : ℕ in atTop, densityRatio 0.16 N * (upperThree + 0.01) ≤ 8.99 := by
  apply ((densityRatio_tendsto (by norm_num : (0:ℝ) < 0.16) (by norm_num)).mul_const
    (upperThree + 0.01)).eventually_le_const
  have h : densityLimit 0.16 * upperThree = 25/3 := by
    rw [densityLimit, upperThree, Real.exp_neg]
    field_simp
    norm_num
  have he : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  have hd : densityLimit 0.16 ≤ 12.5 := by
    rw [densityLimit, div_le_iff₀ (by norm_num)]
    linarith only [he]
  linarith

private lemma low_mass :
    ∀ᶠ N : ℕ in atTop,
      oddTotientMass ⌊(N:ℝ)^(0.49:ℝ)⌋₊
        (rosserArithmeticWeight (primeSet 0.16 N) ⌊(N:ℝ)^(0.49:ℝ)⌋₊ true) ≤
        8.99 * brPrice N := by
  filter_upwards [upper_ratio, band_upper_mass (by norm_num : (0:ℝ) < 0.16)
    (by norm_num : (0.16:ℝ) * 3 < 0.49) (by norm_num : (0:ℝ) < 0.01),
    eventually_gt_atTop 1] with N hratio hmass hN
  have hset : WangSieve.band 0 0.16 N = primeSet 0.16 N := by
    ext p
    rw [band_mem, primeSet_mem, Real.rpow_zero]
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.1, by exact_mod_cast h.1.one_lt,h.2.2.2⟩⟩
  specialize hmass 0
  rw [hset] at hmass
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hs : 0 < sing N := by linarith [sing_half N]
  refine hmass.trans ?_
  calc
    _ = (densityRatio 0.16 N * (upperThree + 0.01)) * brPrice N := by
      unfold densityRatio brPrice
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (div_nonneg hs.le hl.le)

private lemma upper_point {P : Finset ℕ} {D : ℕ} (hp : ∀ p ∈ P, p.Prime)
    (hd : ∀ p ∈ P, p < D) (h1 : 1 < D) :
    (∀ n : ℕ, n ≠ 0 → 0 ≤ divisorSum (rosserArithmeticWeight P D true) n) ∧
      rosserArithmeticWeight P D true 1 = 1 := by
  have hi (n : ℕ) (hn : n ≠ 0) :
      sieveSetIndicator P n ≤ divisorSum (rosserArithmeticWeight P D true) n :=
    (rosser_divisor_sum_sandwich P D hn hp hd h1).2
  constructor
  · intro n hn
    exact le_trans (by unfold sieveSetIndicator; split <;> norm_num) (hi n hn)
  · refine le_antisymm ((le_abs_self _).trans (rosserArithmeticWeight_abs_le_one _ _ _ _)) ?_
    have h := hi 1 one_ne_zero
    rwa [sieveSetIndicator, ite_eq_left (fun p h => (hp p h).not_dvd_one),
      divisorSum, Nat.divisors_one, sum_singleton] at h

private lemma upper_small (P : Finset ℕ) (D : ℕ) :
    Small 1 (rosserArithmeticWeight P D true) := by
  intro n
  by_cases hn : n = 0
  · simp [hn]
  rw [pow_one]
  refine (rosserArithmeticWeight_abs_le_one _ _ _ _).trans ?_
  exact_mod_cast card_pos.mpr (show n.divisors.Nonempty from ⟨1, Nat.one_mem_divisors.mpr hn⟩)

theorem low_cert :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L →
      ∃ w : Weight, Cert k L w 8.99 ∧ Capped (2^k) 0.49501 w := by
  filter_upwards [point_hit, eventually_on_block low_mass,
    eventually_on_block (cut_level (by norm_num : (0:ℝ) ≤ 0.16) zero_lt_one
      (by norm_num : (0.16:ℝ) * 1 < 0.49)),
    eventually_on_block ((floor_power_tendsto (by norm_num : (0:ℝ) < 0.49)).eventually_ge_atTop 2)]
    with k htest hm hcut hlev L s
  let P := primeSet 0.16 L
  let D := ⌊(L:ℝ)^(0.49:ℝ)⌋₊
  let w := rosserArithmeticWeight P D true
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ Odd p :=
    ⟨(primeSet_mem.mp hp).1, (primeSet_mem.mp hp).2.1⟩
  have hd (p : ℕ) (hp : p ∈ P) : p < D := by
    have hu := hcut L s.low
    rw [div_one, Real.rpow_one] at hu
    exact (Nat.cast_lt (α := ℝ)).mp ((primeSet_mem.mp hp).2.2.2.trans_lt hu)
  have hU : Wang2.Pack.Unit L w :=
    fun _ h => prime_support_coprime (S:=P) (fun _ hp => (primeSet_mem.mp hp).2.2.1)
      (fun _ hv => (rosserArithmeticWeight_support P D true hP hv).2.2.2) h
  have hH : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast s.scale.le
  have he : (L:ℝ)^(0.49:ℝ) ≤ ((2^k:ℕ):ℝ)^(0.49:ℝ) :=
    Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr s.high) (by norm_num)
  have hcap (u : ℝ) (hu : 0.49 ≤ u) : Capped (2^k) u w := by
    intro n hn
    have ht : n < D := (rosserArithmeticWeight_support P D true hP hn).2.2.1
    exact ⟨by positivity, (Nat.cast_le.mpr ht.le).trans
      ((Nat.floor_le (by positivity)).trans
        (he.trans (Real.rpow_le_rpow_of_exponent_le hH hu)))⟩
  obtain ⟨hp,h1⟩ := upper_point (fun p hp => (hP p hp).1) hd (hlev L s.low)
  obtain ⟨hpos,hhit⟩ := htest L s w (hcap _ (by norm_num)) hp h1
  refine ⟨w, ⟨hU,upper_small P D,hpos,hhit,?_⟩,hcap _ (by norm_num)⟩
  have hD : D ≤ 2^k := Nat.floor_le_of_le (he.trans
    ((Real.rpow_le_rpow_of_exponent_le hH (by norm_num : (0.49:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)))
  rw [BB.Count.Price, oddMass_extend hD (rosser_support hP le_rfl)]
  exact hm L s.low

end EXBrick
end

end
