import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenMark
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenMarkCompare
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenRateDefs
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MainTerm
import Conjectures.Goldbach.PortWangSieveS7ThirdBandSingleMarkUpper.Density

/- Adapted from Goldbach-Proofs, Apache-2.0,
PortWangSieveS7ThirdBandSingleMarkUpper/Rate.lean, in turn based on
WangS4.Mass and WangS4.Ordinary.
The density parameter, sieve level and lower and upper endpoints now
vary in one cell. Continuity at zero removes the fixed numerical slack. -/
noncomputable section
namespace ChenMass
open Finset Filter WangSieve Dyadic2k.RI
open scoped Topology
open MathlibNt.SieveTheory

private theorem mark_ratio {X Y : ℕ} {a b δ t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) (hx : 0 < Real.log X) (hy : 0 < Real.log Y)
    (hl : a*t ≤ Real.log X + Real.log 2) (hu : Real.log Y ≤ b*t)
    (he : Real.log 2 * (1+δ) ≤ δ * (a*t)) :
    Real.log (Real.log Y / Real.log X) ≤ Real.log (b/a) + δ := by
  have hb := ha.trans_le hab
  have hx' : a*t ≤ (1+δ)*Real.log X := by
    linarith only [he, mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1+δ)]
  have hratio : Real.log Y / Real.log X ≤ b / a * (1+δ) := by
    rw [div_le_iff₀ hx, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left hx' hb.le, mul_le_mul_of_nonneg_right hu ha.le]
  have h := Real.log_le_log (div_pos hy hx) hratio
  rw [Real.log_mul (by positivity) (by positivity)] at h
  linarith only [h, Real.log_le_sub_one_of_pos (show 0 < 1+δ by positivity)]

theorem mark_mass_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, (∑ q ∈ marks N a b, phiWeight q) ≤ Real.log (b/a) + e := by
  let δ := e/3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hM,hgap⟩ := phiWeight_gap hδ
  have hlim := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlim.eventually_gt_atTop (M:ℝ),
    hlog.eventually_ge_atTop (Real.log 2 * (1+δ) / (δ * a)), eventually_gt_atTop 1]
      with N hM' hbig hN
  change (M:ℝ) < (N:ℝ)^a at hM'
  change Real.log 2 * (1+δ) / (δ*a) ≤ Real.log N at hbig
  have h0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let Q := marks N a b
  change (∑ q ∈ Q, phiWeight q) ≤ _
  have hlo (q : ℕ) (hq : q ∈ Q) : M < q := by
    exact_mod_cast hM'.trans_le (mem_marks.mp hq).2.2.2.2.1
  rcases Q.eq_empty_or_nonempty with h | h
  · rw [h,sum_empty]
    exact add_nonneg (Real.log_nonneg ((one_le_div ha).mpr hab)) he.le
  let p := Q.min' h
  let X := p-1
  let Y := Q.max' h
  have hp : p ∈ Q := Q.min'_mem h
  have hy : Y ∈ Q := Q.max'_mem h
  have hMX : M ≤ X := by unfold X; have := hlo _ hp; omega
  have hXY : X ≤ Y := (Nat.sub_le _ _).trans (Q.le_max' p hp)
  have hx0 : 0 < Real.log X := Real.log_pos
    (by exact_mod_cast (show 1 < X by omega))
  have hy0 : 0 < Real.log Y := Real.log_pos
    (by exact_mod_cast (show 1 < Y by omega))
  have hl : a * Real.log N ≤ Real.log X + Real.log 2 := by
    rw [← Real.log_rpow h0, ← Real.log_mul (by exact_mod_cast (show X ≠ 0 by omega)) (by norm_num)]
    exact Real.log_le_log (by positivity) ((mem_marks.mp hp).2.2.2.2.1.trans
      (by exact_mod_cast (show p ≤ X*2 by unfold X at *; omega)))
  have hu : Real.log Y ≤ b * Real.log N := by
    rw [← Real.log_rpow h0]
    exact Real.log_le_log (by exact_mod_cast (show 0 < Y by omega))
      (mem_marks.mp hy).2.2.2.2.2.le
  have ht : Real.log 2 * (1+δ) ≤ δ*(a * Real.log N) := by
    rw [← mul_assoc, mul_comm (δ * a)]
    exact (div_le_iff₀ (by positivity : 0 < δ*a)).mp hbig
  have hr := mark_ratio ha hab hδ hx0 hy0 hl hu ht
  have hsum := hgap X Y hMX hXY Q
    (fun q hq => ⟨(mem_marks.mp hq).2.1,hM.trans_lt (hlo q hq)⟩)
    (fun q hq => lt_of_lt_of_le (Nat.sub_lt (by have := hlo p hp; omega : 0 < p)
      (by decide : 0 < 1)) (Q.min'_le q hq))
    (fun q hq => Q.le_max' q hq)
  unfold δ at *
  linarith only [hr,hsum]


def rate (z x y t e : ℝ) : ℝ :=
  (densityLimit z + e) * ((Real.log (y/x)+e) *
    (Real.exp e * (suzukiContinuousUpperFactor t+e)))

theorem rate_continuous (z x y t : ℝ) : Continuous (rate z x y t) := by
  unfold rate
  fun_prop

theorem factor_pos {t : ℝ} (ht : 1 < t) : 0 < suzukiContinuousUpperFactor t := by
  unfold suzukiContinuousUpperFactor
  linarith only [suzuki_delay.plus_nonneg t ht]

theorem rate_zero (z x y t : ℝ) : rate z x y t 0 = rate0 z x y t := by
  simp only [rate,rate0,add_zero,Real.exp_zero,one_mul]
  ring

namespace Ordinary

variable {z x y d t η e : ℝ} {N k : ℕ} {aL aU : ArithmeticFunction ℝ}

theorem rosser_estimate (h : Cell z x y d t) (he : 0 < e) :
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

theorem rate_estimate (h : Cell z x y d t) (he : 0 < e) (hη : η < 1/100000)
    (hN : 1 < N) (hu : N ≤ 2^k) (hs : SeedPair η e N aL aU)
    (hm : (∑ q ∈ marks N x y, phiWeight q) ≤ Real.log (y/x)+e)
    (hr : oddTotientMass ⌊(N:ℝ)^d⌋₊ (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true) ≤
      rosserDensityProduct (band η z N) * (suzukiContinuousUpperFactor t+e))
    (hd : densityRatio z N ≤ densityLimit z + e) :
    (N:ℝ) * oddTotientMass (ChenMass.totalLevel k) (upperWeight η z x y d N aU) ≤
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
  have hmass : oddTotientMass (ChenMass.totalLevel k) (upperWeight η z x y d N aU) ≤
      rosserDensityProduct (primeSet z N) *
        ((Real.log (y/x)+e) * (Real.exp e * (suzukiContinuousUpperFactor t+e))) := by
    rw [mass_identity hs.upper hη' hN hu h.low hy hd' h.cost, ← density_split hN.le hη']
    exact h₂.trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg N)).trans ?_
  rw [← mul_assoc (N:ℝ), ← densityRatio_eq hN, mul_right_comm (densityRatio _ _),rate]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
    (mul_nonneg (hm'.trans hm) (mul_nonneg (Real.exp_pos e).le ht')))
    (base_pos universal_half hN).le

theorem eventually_controlled (h : Cell z x y d t) (he : 0 < e) (hη : η < 1/100000) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, N ≤ 2^k → ∀ aL aU, SeedPair η e N aL aU →
      (N:ℝ) * oddTotientMass (ChenMass.totalLevel k) (upperWeight η z x y d N aU) ≤
        rate z x y t e * base N := by
  have hz : 0 < z := by linarith only [h.pos]
  filter_upwards [mark_mass_le (hz.trans h.low) h.order he, rosser_estimate h he,
    densityRatio_bounds hz (by linarith only [h.cap]) he, eventually_gt_atTop 1]
      with N hm hr hd hN k hu aL aU hs
  exact rate_estimate h he hη hN hu hs hm (hr η) hd.2

end Ordinary

theorem ordinary_bound {z x y d t ε : ℝ} (h : Cell z x y d t) (hε : 0 < ε) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ η : ℝ, 0 < η → η < 1/100000 →
      ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, N ≤ 2^k → ∀ aL aU, SeedPair η e N aL aU →
        (N:ℝ) * oddTotientMass (ChenMass.totalLevel k) (upperWeight η z x y d N aU) ≤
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
  filter_upwards [Ordinary.eventually_controlled h he hη, eventually_gt_atTop 1]
      with N hrate hN k hu aL aU hp
  exact (hrate k hu aL aU hp).trans
    (mul_le_mul_of_nonneg_right (hc hdist).le (base_pos universal_half hN).le)

end ChenMass
end
