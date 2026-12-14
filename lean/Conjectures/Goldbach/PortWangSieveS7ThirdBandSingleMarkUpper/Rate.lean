import Conjectures.Goldbach.PortWangSieveS7ThirdBandSingleMarkUpper.Mark
import Conjectures.Goldbach.PortWangSieveS7ThirdBandSingleMarkUpper.Density

/- Harmonic and upper mass comparison adapted from WangS4.Mass and
WangS4.Ordinary (Goldbach-Proofs, Apache-2.0), at the S7 endpoints. -/
section

/-! Harmonic measure of the possible marks in a fixed exponent cell. -/
noncomputable section
namespace WangS7
open Finset Filter WangSieve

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

end WangS7

end
end
section

/-!
The first two intervals of the Suzuki upper sieve. The integral formula
is from RoughFifthMass (subfish-zhou/goldbach-lean, revision
9d4c3a4010d42aedd9e7231bf94386019cfffccc, Apache-2.0).
-/
noncomputable section
namespace WangS7
open Finset Filter WangSieve
open Dyadic2k.RI (rosserSieveAmplitude_eq)
open scoped Topology
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

def rate (x y t e : ℝ) : ℝ :=
  (densityLimit (9/100)+e) * ((Real.log (y/x)+e) *
    (Real.exp e * (suzukiContinuousUpperFactor t+e)))

theorem rate_continuous (x y t : ℝ) : Continuous (rate x y t) := by
  unfold rate
  fun_prop

theorem factor_pos {t : ℝ} (ht : 1 < t) : 0 < suzukiContinuousUpperFactor t :=
  by exact add_pos_of_pos_of_nonneg zero_lt_one (suzuki_delay.plus_nonneg t ht)

theorem rate_zero (x y t : ℝ) :
    rate x y t 0 = densityLimit (9/100) * suzukiContinuousUpperFactor t * Real.log (y/x) := by
  simp only [rate,add_zero,Real.exp_zero,one_mul]
  ring

theorem first_rate {x y t : ℝ} (hx : 0 < x) (hy : x ≤ y) (hl : 1 < t) (hu : t ≤ 3) :
    rate x y t 0 ≤ 4/((9/100)*t) * logPrice x y := by
  have ht : 0 < t := by linarith
  have he := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub
    jr1965Section13HatSourceContract hl hu
  have hf : suzukiContinuousUpperFactor t = 2 * Real.exp Real.eulerMascheroniConstant / t := by
    rw [suzukiContinuousUpperFactor,eq_div_iff ht.ne']
    rw [rosserSieveAmplitude_eq] at he
    linarith only [he]
  have h : densityLimit (9/100) * suzukiContinuousUpperFactor t = 4/((9/100)*t) := by
    rw [hf,densityLimit,Real.exp_neg]
    field_simp
    <;> ring
  rw [rate_zero,h]
  exact mul_le_mul_of_nonneg_left (log_ratio_upper hx hy) (by positivity)

theorem second_rate {j : ℕ} (hj : j < 125) :
    rate (a j) (b j) (s j) 0 ≤ price j := by
  obtain ⟨hl,hu⟩ := s_bounds hj
  obtain ⟨ha,hb,_⟩ := interval_bounds hj
  have hs : 1 < s j := by linarith
  have hs' : 0 < s j := by linarith
  have hx : 0 < a j := by linarith
  have he := suzukiContinuousUpperFactor_eq_second_source_formula
    jr1965Section13HatSourceContract hl (by linarith only [hu])
  have hp : 0 < densityLimit (9/100) := by unfold densityLimit; positivity
  have h : densityLimit (9/100) * suzukiContinuousUpperFactor (s j) ≤
      4/((9/100)*s j) * (1+poly ((s j-3)/(s j-1))) := by
    rw [he,rosserSieveAmplitude_eq,← mul_assoc]
    have hc : densityLimit (9/100) * (2 * Real.exp Real.eulerMascheroniConstant / s j) =
        4 / ((9/100)*s j) := by
      rw [densityLimit,Real.exp_neg]
      field_simp
      <;> ring
    rw [hc]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (integral_upper hl hu)) (by positivity)
  rw [rate_zero,price]
  exact mul_le_mul h (log_ratio_upper hx hb.le) (Real.log_nonneg ((one_le_div hx).mpr hb.le))
    ((mul_pos hp (factor_pos hs)).le.trans h)

def seventhRate (e : ℝ) := ∑ j ∈ range 125, rate (a j) (b j) (s j) e
set_option maxRecDepth 4096 in
theorem seventh_zero : seventhRate 0 < 22073/10000 := by
  unfold seventhRate
  refine lt_of_le_of_lt ?_ (prices_total.trans_lt (by norm_num : (22071:ℝ)/10000 < 22073/10000))
  exact sum_le_sum fun j hj => second_rate (mem_range.mp hj)


set_option maxRecDepth 4096 in
theorem eventually_rate_bounds :
    ∀ᶠ e : ℝ in 𝓝 (0:ℝ), seventhRate e ≤ 22073/10000 := by
  have hc : Continuous seventhRate := by
    unfold seventhRate
    exact continuous_finsetSum (range 125) (fun j _ => rate_continuous (a j) (b j) (s j))
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds seventh_zero)] with e h
  exact h.le
end WangS7

end
end

section

/-! A uniform upper density estimate for one interval of marked primes. -/
noncomputable section
namespace WangS7
open Finset Filter WangSieve Dyadic2k.RI
open MathlibNt.SieveTheory

structure Cell (x y z t : ℝ) : Prop where
  low : 9/100 < x
  order : x ≤ y
  cost : y + z ≤ 56495/100000
  min_s : 3/2 ≤ t
  max_s : t ≤ 411/100
  gap : 9/100 * t < z

namespace Ordinary

variable {x y z t η e : ℝ} {N k : ℕ} {aL aU : ArithmeticFunction ℝ}

theorem rosser_estimate (h : Cell x y z t) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ,
      oddTotientMass ⌊(N:ℝ)^z⌋₊ (rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^z⌋₊ true) ≤
        rosserDensityProduct (largeQ η N) * (suzukiContinuousUpperFactor t+e) := by
  have ht : 0 < t := by linarith [h.min_s]
  have hz : 0 < z := by linarith [h.gap]
  filter_upwards [band_cut (by norm_num : (0:ℝ) ≤ 9/100) ht h.gap,
    (floor_power_tendsto hz).eventually (rosser_upper_density7 h.min_s (by linarith [h.max_s]) he)]
      with N hc hr η
  exact hr _ (fun _ hp => band_gt hp) (hc η)

theorem rate_estimate (h : Cell x y z t) (he : 0 < e) (hη : η < 1/100000)
    (hN : 1 < N) (hu : N ≤ 2^k) (hs : SeedPair η e N aL aU)
    (hm : (∑ q ∈ marks N x y, phiWeight q) ≤ Real.log (y/x)+e)
    (hr : oddTotientMass ⌊(N:ℝ)^z⌋₊ (rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^z⌋₊ true) ≤
      rosserDensityProduct (largeQ η N) * (suzukiContinuousUpperFactor t+e))
    (hd : densityRatio (9/100) N ≤ densityLimit (9/100) + e) :
    (N:ℝ) * oddTotientMass (WangS7.totalLevel k) (upperWeight η x y z N aU) ≤
      rate x y t e * base N := by
  have ht : 1 < t := by linarith [h.min_s]
  have hy : 0 ≤ y := by linarith [h.low,h.order]
  have hz : 0 ≤ z := by linarith [h.gap]
  have hη' : η ≤ 9/100 := by linarith
  have hm' := mark_sum_nonneg N x y
  have hU := (density_nonneg η N).trans hs.massV
  have hQ := density_band_nonneg η (9/100) N
  have ht' := (add_pos (factor_pos ht) he).le
  have h₁ := (mul_le_mul_of_nonneg_left hr hU).trans
    (mul_le_mul_of_nonneg_right hs.massU (mul_nonneg hQ ht'))
  have h₂ := (mul_le_mul_of_nonneg_left h₁ hm').trans
    (mul_le_mul_of_nonneg_right hm (mul_nonneg (hU.trans hs.massU) (mul_nonneg hQ ht')))
  have hmass : oddTotientMass (WangS7.totalLevel k) (upperWeight η x y z N aU) ≤
      rosserDensityProduct (primeSet (9/100) N) *
        ((Real.log (y/x)+e) * (Real.exp e * (suzukiContinuousUpperFactor t+e))) := by
    rw [mass_identity hs.upper hη' hN hu h.low hy hz h.cost, ← density_split hN.le hη']
    exact h₂.trans_eq (by unfold largeQ; ring)
  refine (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg N)).trans ?_
  rw [← mul_assoc (N:ℝ), ← densityRatio_eq hN, mul_right_comm (densityRatio _ _),rate]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
    (mul_nonneg (hm'.trans hm) (mul_nonneg (Real.exp_pos e).le ht')))
    (base_pos universal_half hN).le

def Controlled (η e x y z t : ℝ) (N : ℕ) : Prop :=
  ∀ k : ℕ, N ≤ 2^k → ∀ aL aU, SeedPair η e N aL aU →
    (N:ℝ) * oddTotientMass (WangS7.totalLevel k) (upperWeight η x y z N aU) ≤
      rate x y t e * base N

theorem eventually_controlled (h : Cell x y z t) (he : 0 < e) (hη : η < 1/100000) :
    ∀ᶠ N : ℕ in atTop, Controlled η e x y z t N := by
  have hx : 0 < x := by linarith [h.low]
  filter_upwards [mark_mass_le hx h.order he,rosser_estimate h he,
    densityRatio_bounds (by norm_num : (0:ℝ) < 9/100) (by norm_num) he,
    eventually_gt_atTop 1] with N hm hr hd hN
  unfold Controlled
  intro k hu aL aU hs
  exact rate_estimate h he hη hN hu hs hm (hr η) hd.2

end Ordinary
end WangS7

end
end

section

/-! Simultaneous bounds for the three ordinary single-mark main terms. -/
noncomputable section
namespace WangS7
open Finset Filter WangSieve Dyadic2k.RI

theorem seventh_cell {j : ℕ} (hj : j < 125) : Cell (a j) (b j) (d j) (s j) := by
  obtain ⟨ha,hb,_⟩ := interval_bounds hj
  obtain ⟨hl,hu⟩ := s_bounds hj
  exact ⟨by linarith only [ha],hb.le,(bd j).le,by linarith only [hl],hu,s_gap j⟩
structure OrdinaryBound (η : ℝ) (N k : ℕ) (aU : ArithmeticFunction ℝ) : Prop where
  seventh :
    (∑ j ∈ range 125, (N:ℝ) * oddTotientMass (WangS7.totalLevel k)
      (upperWeight η (a j) (b j) (d j) N aU)) ≤ 22073/10000 * base N

set_option maxRecDepth 4096 in
theorem ordinary_bound :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ η : ℝ, 0 < η → η < 1/100000 →
      ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, N ≤ 2^k → ∀ aL aU, SeedPair η e N aL aU →
        OrdinaryBound η N k aU := by
  obtain ⟨r,hr,hc⟩ := Metric.eventually_nhds_iff.mp eventually_rate_bounds
  refine ⟨r/2,half_pos hr,?_⟩
  intro e he he' η _ hη
  have hdist : dist e 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_pos he]
    linarith only [hr,he']
  have h₄ := hc hdist

  have hs : ∀ᶠ N : ℕ in atTop, ∀ j ∈ range 125,
      Ordinary.Controlled η e (a j) (b j) (d j) (s j) N := by
    exact (eventually_all_finset _).mpr (fun j hj =>
      Ordinary.eventually_controlled (seventh_cell (mem_range.mp hj)) he hη)
  filter_upwards [hs, eventually_gt_atTop 1] with N hs hN k hu aL aU hp
  refine ⟨?_⟩
  have hB := (base_pos universal_half hN).le
  have h := mul_le_mul_of_nonneg_right h₄ hB
  rw [seventhRate,sum_mul] at h
  exact (sum_le_sum (fun j hj => hs j hj k hu aL aU hp)).trans h

end WangS7

end
end
