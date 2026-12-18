import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold
/- Adapted from tazocin and Goldbach-Proofs contributors, WeakChenUnrestrictedComplementMass, Apache-2.0. -/
noncomputable section
namespace ChenMass
open Finset Filter WangSieve Dyadic2k.RI
open scoped Topology
open MathlibNt.SieveTheory
def raisedLevel (k : ℕ) := ⌊((2^k:ℕ):ℝ) ^ (58/100:ℝ)⌋₊
structure wideCell (z x y d t : ℝ) : Prop where
  pos : 89/1000 ≤ z
  cap : z ≤ 1/10
  low : z < x
  order : x ≤ y
  high : y ≤ 1/3
  mode : y ≤ 3328/10000 ∨ y+d ≤ 4989/10000
  cost : y + d ≤ 57995/100000
  min_s : 3/2 ≤ t
  max_s : t ≤ 5
  gap : z * t < d
  room : z ≤ 9/100 ∨ (y + 2*z ≤ 4345/10000 ∧ d ≤ 4499/10000)

namespace Ordinary

variable {N k q : ℕ} {z x y d η : ℝ} {seed : ArithmeticFunction ℝ}

theorem wideupper_budget (hu : N ≤ 2^k) (hy : 0 ≤ y) (hz : 0 ≤ d)
    (h : y+d ≤ 57995/100000) :
    ⌊(N:ℝ)^y⌋₊ * (smallLevel N * ⌊(N:ℝ)^d⌋₊) ≤ ChenMass.raisedLevel k := by
  have h1 := dyadic_one k
  have h0 := zero_lt_one.trans_le h1
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  have hg (r : ℝ) (hr : 0 ≤ r) : (⌊(N:ℝ)^r⌋₊ : ℝ) ≤ ((2^k:ℕ):ℝ)^r :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn hr)
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_mul]
  refine le_trans (mul_le_mul (hg _ hy)
    (mul_le_mul (hg _ (by norm_num : (0:ℝ) ≤ 1/100000)) (hg _ hz)
      (by positivity) (by positivity)) (by positivity) (by positivity)) ?_
  rw [← Real.rpow_add h0, ← Real.rpow_add h0]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith only [h])

theorem wideupper_support (hs : Seed η N seed) (hu : N ≤ 2^k) (hy : 0 ≤ y) (hz : 0 ≤ d)
    (h : y+d ≤ 57995/100000) :
    Supported (ChenMass.raisedLevel k) (upperWeight η z x y d N seed) :=
  oddSupport_convolution (wideupper_budget hu hy hz h) mark_support (tail_support (z := z) hs d)

theorem widemass_identity (hs : Seed η N seed) (hη : η ≤ z) (hN : 1 < N)
    (hu : N ≤ 2^k) (hx : z < x) (hy : 0 ≤ y) (hz : 0 ≤ d)
    (h : y+d ≤ 57995/100000) :
    oddTotientMass (ChenMass.raisedLevel k) (upperWeight η z x y d N seed) =
      (∑ q ∈ marks N x y, phiWeight q) *
        (oddTotientMass (smallLevel N) seed *
          oddTotientMass ⌊(N:ℝ)^d⌋₊ (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true)) := by
  rw [upperWeight, oddTotientMass_convolution (wideupper_budget hu hy hz h)
    mark_support (tail_support (z := z) hs d)
    (fun _ _ hq hr => mark_prime_coprime hN hx (markWeight_mem hq)
      (upper_inner_prime hs hη hN.le _) hr),
    mark_mass, oddTotientMass_convolution (g := rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true)
      le_rfl hs.support
      (rosser_support (fun _ h => band_info h) le_rfl)
      (fun _ _ => coprime_of_disjoint_prime_support (band_disjoint η z N)
        hs.prime (rosser_large_prime η z N _))]

variable {z x y d t η e : ℝ} {N k : ℕ} {aL aU : ArithmeticFunction ℝ}

theorem widerosser_estimate (h : wideCell z x y d t) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ,
      oddTotientMass ⌊(N:ℝ)^d⌋₊ (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true) ≤
        rosserDensityProduct (band η z N) * (suzukiContinuousUpperFactor t+e) := by
  have ht : 0 < t := by linarith only [h.min_s]
  have hz : 0 < z := by linarith only [h.pos]
  have hd : 0 < d := (mul_pos hz ht).trans h.gap
  filter_upwards [band_cut hz.le ht h.gap,
    (floor_power_tendsto hd).eventually (rosser_upper_density7 h.min_s h.max_s he)]
      with N hc hr η
  exact hr _ (fun _ hp => band_gt hp) (hc η)

theorem widerate_estimate (h : wideCell z x y d t) (he : 0 < e) (hη : η < 1/100000)
    (hN : 1 < N) (hu : N ≤ 2^k) (hs : SeedPair η e N aL aU)
    (hm : (∑ q ∈ marks N x y, phiWeight q) ≤ Real.log (y/x)+e)
    (hr : oddTotientMass ⌊(N:ℝ)^d⌋₊ (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true) ≤
      rosserDensityProduct (band η z N) * (suzukiContinuousUpperFactor t+e))
    (hd : densityRatio z N ≤ densityLimit z + e) :
    (N:ℝ) * oddTotientMass (ChenMass.raisedLevel k) (upperWeight η z x y d N aU) ≤
      rate z x y t e * base N := by
  have ht : 1 < t := by linarith only [h.min_s]
  have hz : 0 < z := by linarith only [h.pos]
  have hy : 0 ≤ y := ((hz.trans h.low).trans_le h.order).le
  have hd' : 0 ≤ d := ((mul_pos hz (zero_lt_one.trans ht)).trans h.gap).le
  have hη' : η ≤ z := by linarith only [hη,h.pos]
  have hm' := mark_sum_nonneg N x y
  have hU := (density_nonneg η N).trans hs.massV
  have hQ := density_band_nonneg η z N
  have ht' := (add_pos (factor_pos ht) he).le
  have h₁ := (mul_le_mul_of_nonneg_left hr hU).trans
    (mul_le_mul_of_nonneg_right hs.massU (mul_nonneg hQ ht'))
  have h₂ := (mul_le_mul_of_nonneg_left h₁ hm').trans
    (mul_le_mul_of_nonneg_right hm (mul_nonneg (hU.trans hs.massU) (mul_nonneg hQ ht')))
  have hmass : oddTotientMass (ChenMass.raisedLevel k) (upperWeight η z x y d N aU) ≤
      rosserDensityProduct (primeSet z N) *
        ((Real.log (y/x)+e) * (Real.exp e * (suzukiContinuousUpperFactor t+e))) := by
    rw [widemass_identity hs.upper hη' hN hu h.low hy hd' h.cost, ← density_split hN.le hη']
    exact h₂.trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg N)).trans ?_
  rw [← mul_assoc (N:ℝ), ← densityRatio_eq hN, mul_right_comm (densityRatio _ _),rate]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
    (mul_nonneg (hm'.trans hm) (mul_nonneg (Real.exp_pos e).le ht')))
    (base_pos universal_half hN).le

theorem wideeventually_controlled (h : wideCell z x y d t) (he : 0 < e) (hη : η < 1/100000) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, N ≤ 2^k → ∀ aL aU, SeedPair η e N aL aU →
      (N:ℝ) * oddTotientMass (ChenMass.raisedLevel k) (upperWeight η z x y d N aU) ≤
        rate z x y t e * base N := by
  have hz : 0 < z := by linarith only [h.pos]
  filter_upwards [mark_mass_le (hz.trans h.low) h.order he, widerosser_estimate h he,
    densityRatio_bounds hz (by linarith only [h.cap]) he, eventually_gt_atTop 1]
      with N hm hr hd hN k hu aL aU hs
  exact widerate_estimate h he hη hN hu hs hm (hr η) hd.2

end Ordinary

theorem wideordinary_bound {z x y d t ε : ℝ} (h : wideCell z x y d t) (hε : 0 < ε) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ η : ℝ, 0 < η → η < 1/100000 →
      ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, N ≤ 2^k → ∀ aL aU, SeedPair η e N aL aU →
        (N:ℝ) * oddTotientMass (ChenMass.raisedLevel k) (upperWeight η z x y d N aU) ≤
          (rate0 z x y t + ε) * base N := by
  have h0 : rate z x y t 0 < rate0 z x y t + ε := by
    rw [rate_zero]
    exact lt_add_of_pos_right _ hε
  have hm : ∀ᶠ e : ℝ in 𝓝 (0:ℝ), rate z x y t e < rate0 z x y t + ε :=
    (rate_continuous z x y t).continuousAt.eventually (gt_mem_nhds h0)
  obtain ⟨r,hr,hc⟩ := Metric.eventually_nhds_iff.mp hm
  refine ⟨r/2,half_pos hr,?_⟩
  intro e he he' η _ hη
  have hdist : dist e 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_pos he]
    linarith only [hr,he']
  filter_upwards [Ordinary.wideeventually_controlled h he hη, eventually_gt_atTop 1]
      with N hrate hN k hu aL aU hp
  exact (hrate k hu aL aU hp).trans
    (mul_le_mul_of_nonneg_right (hc hdist).le (base_pos universal_half hN).le)

variable {z x y d t : ℝ}

theorem widecell_levels (h : wideCell z x y d t) : 0 < z ∧ 0 < y ∧ z < d := by
  have hz : 0 < z := lt_of_lt_of_le (by norm_num) h.pos
  have h1 : 1 < t := lt_of_lt_of_le (by norm_num) h.min_s
  exact ⟨hz, (hz.trans h.low).trans_le h.order, (lt_mul_of_one_lt_right hz h1).trans h.gap⟩

theorem widecell_seed (h : wideCell z x y d t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ z ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, N ≤ 2^k →
      ∃ w : ArithmeticFunction ℝ, Seed η N w ∧
        targetSum N z x y ≤ FIGold.upperSum N (upperWeight η z x y d N w) ∧
        (N:ℝ) * oddTotientMass (ChenMass.raisedLevel k) (upperWeight η z x y d N w) ≤
          (rate0 z x y t + δ) * base N := by
  obtain ⟨e,he,ht⟩ := wideordinary_bound h hδ
  obtain ⟨η,hη,hη',hseed⟩ := exists_seed_pair he
  have hη'' : η ≤ z := by linarith only [hη',h.pos]
  refine ⟨η,hη,hη'',?_⟩
  have hmain := ht e he le_rfl η hη hη'
  obtain ⟨hz,_,hzd⟩ := widecell_levels h
  filter_upwards [hseed, hmain, Point.level_ready hz.le hzd, eventually_gt_atTop 1]
    with N hseed' hmass hr hN k hu
  obtain ⟨aL,aU,hpair⟩ := hseed'
  obtain ⟨h2,hcut⟩ := hr η d le_rfl
  exact ⟨aU,hpair.upper,Point.ordinary hN hη'' hpair h.low h2 hcut,hmass k hu aL aU hpair⟩

end ChenMass
end
