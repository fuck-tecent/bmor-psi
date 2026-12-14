import Conjectures.EmberEdisonNumberTheory.PrimeGap186FromPhysicalIntegrals.TrialSieveMoments

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted from https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean.
-/

private alias gap186AddLeAdd := add_le_add
private alias gap186AddPow := add_pow
private alias gap186IntegralComplexOfReal := integral_complex_ofReal
private alias gap186IntegralOneDivOfPos := integral_one_div_of_pos
private alias gap186MapNeZero := map_ne_zero
private alias gap186MulInvRev := mul_inv_rev
private alias gap186NeZeroOfDvdNeZero := ne_zero_of_dvd_ne_zero
private alias gap186NegApply := neg_apply
private alias gap186PermOfProdEqProd := perm_of_prod_eq_prod
private abbrev gap186Primorial := primorial
private alias gap186SumApply := sum_apply
private alias gap186TendstoRpowAtTop := tendsto_rpow_atTop
private alias gap186TsumSubtype := tsum_subtype

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace PrimeGap186.PhysicalIntegralBridge

theorem trial_sieve_margin_gt_one_div_50000 :
    (500103 : ℚ) / 500000 - 1 - (2624989 : ℚ) / 10 ^ 7 * (697 : ℚ) / 10 ^ 6 =
        (230382667 : ℚ) / 10 ^ 13 ∧
      (230382667 : ℚ) / 10 ^ 13 > 1 / 50000 := by
  norm_num

theorem primeGapLiminf_le_186_of_infinite_admissibleTuple_translates
    (hinf : Set.Infinite {n : ℕ |
      2 ≤ (PrimeGap186.admissibleTuple.filter fun h => Nat.Prime (n + h)).card}) :
    primeGapLiminf ≤ (186 : EReal) := by
  apply Filter.liminf_le_of_frequently_le'
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hNn⟩ := hinf.exists_gt (Nat.nth Nat.Prime N)
  change 2 ≤ (PrimeGap186.admissibleTuple.filter (fun h ↦ (n + h).Prime)).card at hn
  obtain ⟨p, q, hnp, hpq, hp, hq, hgap⟩ :=
    exists_prime_pair_of_two_prime_translates_admissibleTuple n hn
  have hqbound : q ≤ p + 186 := by omega
  have hnext : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ≤ q := by
    rw [← Nat.nth_count hq]
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.count_strict_mono hp hpq)
  refine ⟨Nat.count Nat.Prime p, ?_, ?_⟩
  · apply (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp
    rw [Nat.nth_count hp]
    exact hNn.le.trans hnp
  · rw [Nat.nth_count hp]
    apply EReal.sub_le_of_le_add'
    exact_mod_cast hnext.trans hqbound

section

open scoped ContDiff

open Classical in

theorem exists_smooth_selberg_profiles_with_positive_first_moment
    {𝓗 : Finset ℕ}
    {h𝓗_card : 𝓗.card = 40}
    {h𝓗_admissible : ∀ p : ℕ, p.Prime →
      ∃ a ∈ Finset.range p, a ∉ 𝓗.image (fun h => h % p)}
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (hNumerics :
      (∀ j : Fin outerOrderTwoBounds.length,
        physicalSourceOuterRoot 0 j.val /
            ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
          ((outerOrderTwoBounds.get j).2.1 : ℝ) / (10 : ℝ) ^ 18 ∧
        physicalSourceOuterFace 0 j.val /
            ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
          ((outerOrderTwoBounds.get j).2.2.1 : ℝ) / (10 : ℝ) ^ 18) ∧
      (∀ j : Fin outerOrderFiveHalvesBounds.length,
        physicalSourceOuterRoot 1 j.val /
            ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
          ((outerOrderFiveHalvesBounds.get j).2.1 : ℝ) / (10 : ℝ) ^ 18 ∧
        physicalSourceOuterFace 1 j.val /
            ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
          ((outerOrderFiveHalvesBounds.get j).2.2.1 : ℝ) / (10 : ℝ) ^ 18) ∧
      (∀ j : Fin innerBaseOrderTwoBounds.length,
        physicalSourceInnerMass 2 j.val /
            ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
          ((innerBaseOrderTwoBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) ∧
      (∀ j : Fin innerBaseOrderFiveHalvesBounds.length,
        physicalSourceInnerMass 3 j.val /
            ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
          ((innerBaseOrderFiveHalvesBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) ∧
      (∀ j : Fin innerEnlargedOrderTwoBounds.length,
        physicalSourceInnerMass 4 j.val /
            ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
          ((innerEnlargedOrderTwoBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) ∧
      (∀ j : Fin innerEnlargedOrderFiveHalvesBounds.length,
        physicalSourceInnerMass 5 j.val /
            ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
          ((innerEnlargedOrderFiveHalvesBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) ∧
      (23685317816 : ℝ) / (10 : ℝ) ^ 24 ≤ trialIH ∧
      trialIH ≤ (23685317890 : ℝ) / (10 : ℝ) ^ 24 ∧
      (90248755123 : ℝ) / (10 : ℝ) ^ 24 ≤ trialJLambdaH) :
    let ρ : ℝ := 2624989 / 10000000
    let κ : ℝ := (19037 / 100000 : ℝ) / ρ
    let h : Fin 40 → ℕ :=
      𝓗.orderEmbOfFin h𝓗_card
    let W : ℝ → ℕ := fun x =>
      presievingModulus 𝓗 x
    let R : ℝ → ℝ := fun x => x ^ ρ
    let B : ℝ → ℝ := fun x =>
      fragmentNormalization (W x) (R x)
    let q : ℝ → ℕ := fun x =>
      ∏ p ∈ fragmentPrimes (W x) (R x) κ, p
    ∃ (m : ℕ) (a : Fin (m + 2) → ℝ)
      (F : (Fin 40 → Fin (m + 1) → ℝ) → ℝ),
      StrictMono a ∧ a 0 = 0 ∧ a (Fin.last (m + 1)) = κ ∧
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      ∀ N : ℕ, ∃ x : ℝ, (N : ℝ) < x ∧ 1 < x ∧
        ∃ v : ℕ, v < W x ∧ (∀ j : Fin 40, Nat.Coprime (v + h j) (W x)) ∧
          let T : Finset (Fin 40 → ℕ) :=
            (Fintype.piFinset (fun _ : Fin 40 => (q x).divisors)).filter
              (fun r => Squarefree (∏ j : Fin 40, r j))
          let X : (Fin 40 → ℕ) → Fin 40 → Fin (m + 1) → ℝ :=
            fun r j => fragmentBandMasses a
              (primeLogConfiguration (R x) (r j))
          let y : (Fin 40 → ℕ) →₀ ℝ :=
            ∑ r ∈ T, Finsupp.single r (F (X r) / B x ^ 40)
          let D : Finset (Fin 40 → ℕ) :=
            y.support.biUnion (fun r =>
              Fintype.piFinset (fun j : Fin 40 => (r j).divisors))
          let A : ℕ → ℝ := fun n =>
            ∑ d ∈ D, if ∀ j : Fin 40, d j ∣ n + h j then
              selbergCoefficient y d else 0
          let S : Finset ℕ :=
            (Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊).filter (fun n => Nat.ModEq (W x) n v)
          0 < ∑ n ∈ S,
            (((𝓗.filter (fun h => (n + h).Prime)).card : ℝ) - 1) *
              A n ^ 2 := by
  intro ρ κ h W R B q
  obtain ⟨m, a, F, H, ha, ha0, haLast, hF, hFc, hH, hG,
    hFsource, hHsource, _hFmem, hpositive⟩ :=
      trial_source_supported_smooth_profiles_positive hNumerics
  let G : Fin 3 → Fin 40 → (Fin 40 → Fin (m + 1) → ℝ) → ℝ :=
    fun b i v => H b (i.removeNth v) * F v
  let D : Fin 40 → (Fin 40 → Fin (m + 1) → ℝ) → ℝ :=
    fun i v => G 1 i v - G 0 i v
  obtain ⟨_hFm, hGdata, hDdata, _hGne, _hDne,
    _C, _hC, _hFbound, _hGbound, _hDbound, hSample, hFib⟩ :=
      canonical40_correction_profile_data
        a F H hF hFc hH hG hFsource hHsource
  have hmargin :=
    canonical40_source_profile_signed_margin
      a F H hF hFc hH hFsource (by
        simpa only [show (10 : ℝ) ^ (7 : ℕ) = 10000000 by norm_num] using hpositive)
  have hOld (i : Fin 40) := (hFib i).2.1
  have hCross (i : Fin 40) := (hFib i).2.2.1
  have hSelf (i : Fin 40) := (hFib i).2.2.2
  refine ⟨m, a, F, ha, ha0, haLast, hF, hFc, ?_⟩
  exact canonical40_fixed_source_positive_first_moment
    (𝓗 := 𝓗) (h𝓗_card := h𝓗_card) (h𝓗_admissible := h𝓗_admissible)
    hDeligne a ha ha0 haLast F (G 0) D hF hFc
    (fun i => ⟨(hGdata 0 i).1, (hGdata 0 i).2.1⟩)
    (fun i => ⟨(hDdata i).1, (hDdata i).2.1⟩)
    hSample (by simpa only [hOld, hCross, hSelf] using hmargin)

end

open Classical in

theorem infinite_two_prime_translates_of_admissible_card_eq_40
    (hRankThree : RankThreeKloostermanBound186)
    (hCorrelation : RankTwoKloostermanCorrelationBound186)
    (hIntegrals : PhysicalIntegralBounds)
    (𝓗 : Finset ℕ)
    (h𝓗_card : 𝓗.card = 40)
    (h𝓗_admissible : ∀ p : ℕ, p.Prime →
      ∃ a ∈ Finset.range p, a ∉ 𝓗.image (fun h => h % p)) :
    Set.Infinite {n : ℕ |
      2 ≤ (𝓗.filter (fun h => (n + h).Prime)).card} := by
  have hrealization :=
    exists_smooth_selberg_profiles_with_positive_first_moment
      (𝓗 := 𝓗) (h𝓗_card := h𝓗_card) (h𝓗_admissible := h𝓗_admissible)
      ⟨hRankThree, hCorrelation⟩ hIntegrals
  dsimp only at hrealization
  obtain ⟨_, _, _, _, _, _, _, _, hlarge⟩ := hrealization
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨x, hNx, hx1, v, hv, hcop, hpositive⟩ := hlarge N
  obtain ⟨n, hn, htwo⟩ :=
    weighted_prime_detection (𝓗 := 𝓗) _ _
      (fun _ _ => sq_nonneg _) hpositive
  have hxn : x ≤ (n : ℝ) :=
    (Nat.le_ceil x).trans
      (Nat.cast_le.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1)
  refine ⟨n, htwo, ?_⟩
  exact_mod_cast hNx.trans_le hxn

theorem infinite_int_prime_translates_of_nat {k j : ℕ}
    (hNat : ∀ H : Finset ℕ, H.card = k →
      (∀ p : ℕ, p.Prime → ∃ a ∈ Finset.range p,
        a ∉ H.image (fun h => h % p)) →
      Set.Infinite {n : ℕ | j ≤ (H.filter (fun h => (n + h).Prime)).card})
    (H : Finset ℤ) (hcard : H.card = k)
    (hadm : ∀ p : ℕ, p.Prime → ∃ a : ZMod p, ∀ h ∈ H, (h : ZMod p) ≠ a) :
    Set.Infinite {n : ℤ | j ≤ (H.filter (fun h => (n + h).toNat.Prime)).card} := by
  classical
  obtain ⟨b, hb⟩ := H.bddBelow
  let f : ℤ → ℕ := fun h => (h - b).toNat
  have hf (h : ℤ) (hh : h ∈ H) : (f h : ℤ) = h - b :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hb hh))
  have hinj : Set.InjOn f H := by
    intro h hh g hg heq
    have := hf h hh
    have := hf g hg
    omega
  have hnat := hNat (H.image f) (by rwa [Finset.card_image_of_injOn hinj])
  have hshift : ∀ p : ℕ, p.Prime → ∃ a ∈ Finset.range p,
      a ∉ (H.image f).image (fun h => h % p) := by
    intro p hp
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨a, ha⟩ := hadm p hp
    refine ⟨(a - (b : ZMod p)).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    intro hmem
    rw [Finset.image_image] at hmem
    obtain ⟨h, hh, hmod⟩ := Finset.mem_image.mp hmem
    have hcast : (f h : ZMod p) = a - (b : ZMod p) := by
      simpa using congrArg (fun r : ℕ => (r : ZMod p)) hmod
    apply ha h hh
    have hfcast := congrArg (fun z : ℤ => (z : ZMod p)) (hf h hh)
    simpa [hcast] using hfcast.symm
  refine Set.infinite_of_injOn_mapsTo (f := fun n : ℕ => (n : ℤ) - b) ?_ ?_
    (hnat hshift)
  · intro n _ m _ heq
    exact Int.natCast_inj.mp (sub_left_injective heq)
  · intro n hn
    change j ≤ (H.filter (fun h => ((n : ℤ) - b + h).toNat.Prime)).card
    change j ≤ ((H.image f).filter (fun h => (n + h).Prime)).card at hn
    rw [Finset.filter_image, Finset.card_image_of_injOn
      (hinj.mono (Finset.filter_subset _ _))] at hn
    convert hn using 1
    congr 1
    apply Finset.filter_congr
    intro h hh
    have heq : ((n : ℤ) - b + h).toNat = n + f h := by
      have := hf h hh
      omega
    rw [heq]

theorem dhl_40_2
    (hRankThree : RankThreeKloostermanBound186)
    (hCorrelation : RankTwoKloostermanCorrelationBound186)
    (hIntegrals : PhysicalIntegralBounds)
    (H : Finset ℤ) (hcard : H.card = 40)
    (hadm : ∀ p : ℕ, p.Prime → ∃ a : ZMod p, ∀ h ∈ H, (h : ZMod p) ≠ a) :
    Set.Infinite {n : ℤ | 2 ≤ (H.filter (fun h => (n + h).toNat.Prime)).card} :=
  infinite_int_prime_translates_of_nat
    (infinite_two_prime_translates_of_admissible_card_eq_40 hRankThree hCorrelation hIntegrals)
    H hcard hadm

theorem infinite_two_prime_translates_admissibleTuple
    (hRankThree : RankThreeKloostermanBound186)
    (hCorrelation : RankTwoKloostermanCorrelationBound186)
    (hIntegrals : PhysicalIntegralBounds) :
    Set.Infinite {n : ℕ |
      2 ≤ (PrimeGap186.admissibleTuple.filter (fun h => (n + h).Prime)).card} :=
  infinite_two_prime_translates_of_admissible_card_eq_40 hRankThree hCorrelation hIntegrals
    PrimeGap186.admissibleTuple admissibleTuple_card admissibleTuple_admissible

open Classical in

theorem primeGapLiminf_le_186
    (hRankThree : RankThreeKloostermanBound186)
    (hCorrelation : RankTwoKloostermanCorrelationBound186)
    (hIntegrals : PhysicalIntegralBounds) :
    primeGapLiminf ≤ (186 : EReal) :=
  primeGapLiminf_le_186_of_infinite_admissibleTuple_translates
    (infinite_two_prime_translates_admissibleTuple hRankThree hCorrelation hIntegrals)

end PrimeGap186.PhysicalIntegralBridge
