import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsCount
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuLeafDist
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuLeafMain

section PsLeafDefsScope

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from WuLeafDist.lean by Goldbach-Proofs contributors, tazocin,
179912877bbcea1146409ff2eb00f3fa9d2e7521.
Use the fixed positive even shift and the truncated interval.
-/

noncomputable section
namespace PS
open Finset Filter WangSieve Dyadic2k.RI WuChen WuChen.Mesh WuChen.Leaf

def DistUpper (k n : ℕ) (xs : List ℕ) (d z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → η < min z (1/100000) →
    ∀ᶠ N : ℕ in atTop, Special k N → ∀ aU, Seed η N aU →
      let w := leafUpper n N xs η z d aU
      weighted k N w ≤ (N:ℝ) * oddTotientMass (leafLevel n N xs d) w + ε * base N

def DistLower (k n : ℕ) (xs : List ℕ) (d z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → η < min z (1/100000) →
    ∀ᶠ N : ℕ in atTop, Special k N → ∀ aL aU, Seed η N aL → Seed η N aU →
      let w := leafLower n N xs η z d aL aU
      (N:ℝ) * oddTotientMass (leafLevel n N xs d) w - ε * base N ≤ weighted k N w

def target (k n N : ℕ) (xs : List ℕ) (z : ℝ) : ℝ :=
  ∑ m ∈ dom N, ArithmeticFunction.vonMangoldt m *
    ((xs.map fun i => hits (cellPrimes n N i) (m-2*k)).prod *
      sieveSetIndicator (primeSet z N) (m-2*k))

end PS
end

end PsLeafDefsScope

section PsLeafScope

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from WuLeaf.lean and WuLeafMain.lean by Goldbach-Proofs
contributors, tazocin, 179912877bbcea1146409ff2eb00f3fa9d2e7521.
The density and tolerance arguments there adapt the Wang sieve estimates
from Goldbach-Proofs, PortWangSieveS1BaseCountLowerPremise at
c6a5a42cd0b842eec733443a0beacaa839792dba.
Here the level can reach 5/8. The pointwise sieve is applied after
removing a fixed positive even shift on the truncated interval.
-/

noncomputable section
namespace PS

open Finset Filter WangSieve Dyadic2k.RI WuChen WuChen.Mesh WuChen.Leaf
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open scoped Topology
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

private theorem tolerance {f : ℝ → ℝ} (hc : Continuous f) {z t ε : ℝ}
    (hz : 0 < z) (hz' : z ≤ 1) (hε : 0 < ε) (hf : densityLimit z * f 0 = t) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      ∀ᶠ N : ℕ in atTop,
        (t - ε) * sing N / Real.log N ≤ rosserDensityProduct (primeSet z N) * f e ∧
        rosserDensityProduct (primeSet z N) * f e ≤ (t + ε) * sing N / Real.log N := by
  have hcont : Continuous (fun e => densityLimit z * f e) := continuous_const.mul hc
  have ha : ∀ᶠ e : ℝ in 𝓝 (0:ℝ), t - ε < densityLimit z * f e :=
    hcont.continuousAt.eventually (lt_mem_nhds (by
      change t - ε < densityLimit z * f 0
      rw [hf]
      exact sub_lt_self _ hε))
  have hb : ∀ᶠ e : ℝ in 𝓝 (0:ℝ), densityLimit z * f e < t + ε :=
    hcont.continuousAt.eventually (gt_mem_nhds (by
      change densityLimit z * f 0 < t + ε
      rw [hf]
      exact lt_add_of_pos_right _ hε))
  obtain ⟨r,hr,hc'⟩ := Metric.eventually_nhds_iff.mp (ha.and hb)
  refine ⟨r/2, half_pos hr, ?_⟩
  intro e he he'
  have hdist : dist e 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos he]
    linarith only [hr,he']
  have h := (densityRatio_tendsto hz hz').mul_const (f e)
  filter_upwards [h.eventually_const_le (hc' hdist).1,
    h.eventually_le_const (hc' hdist).2, eventually_gt_atTop 1] with N h1 h2 hN
  have hs : 0 < sing N := by linarith only [sing_half N]
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hid : densityRatio z N * f e * (sing N / Real.log N) =
      rosserDensityProduct (primeSet z N) * f e := by
    unfold densityRatio
    field_simp
  rw [← hid, mul_div_assoc (t - ε), mul_div_assoc (t + ε)]
  exact ⟨mul_le_mul_of_nonneg_right h1 (div_pos hs hl).le,
    mul_le_mul_of_nonneg_right h2 (div_pos hs hl).le⟩

theorem upper_closed {d z ε : ℝ} (hz : 0 < z) (hz' : z ≤ 152/1000)
    (hd : 2*z ≤ d) (_hd' : d ≤ 625/1000) (hε : 0 < ε) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      ∀ η : ℝ, 0 < η → η < min z (1/100000) →
      ∀ᶠ N : ℕ in atTop, ∀ aL aU, SeedPair η e N aL aU →
      ∀ M : ℕ, smallLevel N * ⌊(N:ℝ)^d⌋₊ ≤ M →
      oddTotientMass M (aU * rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true) ≤
        (Ideal.plus d z + ε) * sing N / Real.log N := by
  have hc : Continuous (upperRate (d/z)) := by unfold upperRate; fun_prop
  have hf : densityLimit z * upperRate (d/z) 0 = Ideal.plus d z := by
    have ht : 1 < d/z := (lt_div_iff₀ hz).mpr (by linarith)
    rw [density_eq hz, Ideal.plus_as_upper (by linarith) hz, Ideal.upper_eq ht, upperRate,
      Real.exp_zero, add_zero, one_mul]
  obtain ⟨e₀, h₀, h⟩ := tolerance hc hz (by linarith) hε hf
  refine ⟨e₀, h₀, ?_⟩
  intro e he he' η _ hη
  filter_upwards [h e he he', joined hz hd he] with N ht hm aL aU hs M hM
  exact (hm η (lt_min_iff.mp hη).1.le aL aU hs M hM).2.trans ht.2

theorem lower_closed {d z ε : ℝ} (hz : 0 < z) (hz' : z ≤ 152/1000)
    (hd : 2*z ≤ d) (_hd' : d ≤ 625/1000) (hε : 0 < ε) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      ∀ η : ℝ, 0 < η → η < min z (1/100000) →
      ∀ᶠ N : ℕ in atTop, ∀ aL aU, SeedPair η e N aL aU →
      ∀ M : ℕ, smallLevel N * ⌊(N:ℝ)^d⌋₊ ≤ M →
      (-Ideal.minus d z - ε) * sing N / Real.log N ≤
        oddTotientMass M (presievedLower aL aU
          (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ false)
          (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true)) := by
  have hc : Continuous (lowerRate (d/z)) := by unfold lowerRate; fun_prop
  have hf : densityLimit z * lowerRate (d/z) 0 = -Ideal.minus d z := by
    rw [density_eq hz, Ideal.minus, neg_neg]
    simp [lowerRate]
  obtain ⟨e₀, h₀, h⟩ := tolerance hc hz (by linarith) hε hf
  refine ⟨e₀, h₀, ?_⟩
  intro e he he' η _ hη
  filter_upwards [h e he he', joined hz hd he] with N ht hm aL aU hs M hM
  exact ht.1.trans (hm η (lt_min_iff.mp hη).1.le aL aU hs M hM).1

private theorem shift_cut (k : ℕ) : ∀ᶠ N : ℕ in atTop, 2*k ≤ cut N := by
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 99999/100000 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop ((2*k:ℕ):ℝ)] with N hN
  exact Nat.le_floor hN

private theorem special_one {k N : ℕ} (hk : 1 ≤ k) (h : Special k N) : 1 ≤ N := by
  obtain ⟨l,hl,rfl⟩ := h
  exact Nat.mul_pos (Nat.mul_pos (by decide) hk) hl.pos

variable {n N : ℕ} {xs : List ℕ} {η z d e : ℝ} {aL aU : ArithmeticFunction ℝ}

theorem sandwich (k : ℕ) (hshift : 2*k ≤ cut N) (hN : 1 ≤ N) (hn : xs.Nodup) (hx : ∀ i ∈ xs, z ≤ bot n i)
    (hη : η < z) (hs : SeedPair η e N aL aU) (hD : 1 < ⌊(N:ℝ)^d⌋₊)
    (hcut : ∀ p ∈ band η z N, p < ⌊(N:ℝ)^d⌋₊) :
    PS.weighted k N (leafLower n N xs η z d aL aU) ≤ PS.target k n N xs z ∧
      PS.target k n N xs z ≤ PS.weighted k N (leafUpper n N xs η z d aU) := by
  unfold PS.weighted PS.target
  constructor
  · refine sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
    exact (leaf_pointwise hN hn hx hη.le hs hcut hD
      (Nat.sub_ne_zero_of_lt (hshift.trans_lt (mem_Ioc.mp hm).1))).1
  refine sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
  exact (leaf_pointwise hN hn hx hη.le hs hcut hD
    (Nat.sub_ne_zero_of_lt (hshift.trans_lt (mem_Ioc.mp hm).1))).2

theorem weighted_upper (k : ℕ) (hk : 1 ≤ k) (hz : 1/100000 ≤ z) (hz' : z ≤ 152/1000)
    (hd : 2*z ≤ d) (hd' : d ≤ 625/1000) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, z ≤ bot n i) (ht : ∀ i ∈ xs, top n i ≤ 1)
    (hdist : PS.DistUpper k n xs d z) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Special k N →
      PS.target k n N xs z ≤ (Ideal.plus d z * (xs.map (wt n)).prod + ε) * base N := by
  have hpos : 0 < z := by linarith only [hz]
  obtain ⟨δ,hδ,hfinal⟩ := normalize hpos hx ht (Ideal.plus d z) hε
  obtain ⟨e,he,hmain⟩ := PS.upper_closed hpos hz' hd hd' hδ
  obtain ⟨η,hη,hη',hseed⟩ := exists_seed_pair he
  have hηz := hη'.trans_le hz
  have hc := lt_min hηz hη'
  filter_upwards [hfinal, hmain e he le_rfl η hη hc, hseed, level_ready hpos hd,
    hdist (ε/2) (half_pos hε) η hη hc, shift_cut k]
    with N hf hm hs hdistr hd' hshift hsp
  have hN := special_one hk hsp
  obtain ⟨aL,aU,hpair⟩ := hs
  have hp := (PS.sandwich k hshift hN hn hx hηz hpair hdistr.1 (hdistr.2 η)).2
  refine hp.trans ((hd' hsp aU hpair.upper).trans ?_)
  rw [leafUpper_mass hN hn hx hηz hpair]
  exact hf _ (hm aL aU hpair _ le_rfl)

theorem weighted_lower (k : ℕ) (hk : 1 ≤ k) (hz : 1/100000 ≤ z) (hz' : z ≤ 152/1000)
    (hd : 2*z ≤ d) (hd' : d ≤ 625/1000) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, z ≤ bot n i) (ht : ∀ i ∈ xs, top n i ≤ 1)
    (hdist : PS.DistLower k n xs d z) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Special k N →
      -PS.target k n N xs z ≤ (Ideal.minus d z * (xs.map (wt n)).prod + ε) * base N := by
  have hpos : 0 < z := by linarith only [hz]
  obtain ⟨δ,hδ,hfinal⟩ := normalize hpos hx ht (Ideal.minus d z) hε
  obtain ⟨e,he,hmain⟩ := PS.lower_closed hpos hz' hd hd' hδ
  obtain ⟨η,hη,hη',hseed⟩ := exists_seed_pair he
  have hηz := hη'.trans_le hz
  have hc := lt_min hηz hη'
  filter_upwards [hfinal, hmain e he le_rfl η hη hc, hseed, level_ready hpos hd,
    hdist (ε/2) (half_pos hε) η hη hc, shift_cut k]
    with N hf hm hs hdistr hd' hshift hsp
  have hN := special_one hk hsp
  obtain ⟨aL,aU,hpair⟩ := hs
  have hp := (PS.sandwich k hshift hN hn hx hηz hpair hdistr.1 (hdistr.2 η)).1
  refine (neg_le_neg ((hd' hsp aL aU hpair.lower hpair.upper).trans hp)).trans ?_
  rw [leafLower_mass hN hn hx hηz hpair,
    show ∀ A B : ℝ, -(A-B) = -A+B from fun A B => by ring, ← mul_neg, ← mul_neg]
  have hu := hm aL aU hpair _ le_rfl
  rw [show -Ideal.minus d z - δ = -(Ideal.minus d z + δ) by ring, neg_mul, neg_div] at hu
  have hu' := neg_le_neg hu
  rw [neg_neg] at hu'
  exact hf _ hu'

end PS
end

end PsLeafScope
