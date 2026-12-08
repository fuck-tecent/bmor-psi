import Mathlib
import Conjectures.Erdos.P731.Part19
import Conjectures.Erdos.P731.Part31
import Conjectures.Erdos.P731.Part34
import Conjectures.Erdos.P731.Part39

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripConcreteBudget ===
section
/-!
# The truncation budget: `|P| · δ = o(√M)`

The per-coordinate order-`50` Fourier truncation error `δ` decays like
`K^{-50}` with `K = ⌊P₊^{1/10}⌋`, so `δ = O(poly(d) · P₊^{-5})`.  The strip has
`|P| ≤ P₊` primes, and `P₊ = exp(L/(d+¼))` grows faster than any power of
`d ≈ √L`.  Hence `|P| · δ → 0`, which (against the positive mass lower bound)
gives the truncation budget consumed by the master reduction.
-/

namespace Erdos731


open Filter Topology
open scoped BigOperators Real

set_option maxRecDepth 100000 in
/-- Per-coordinate order-`50` truncation error of the lower strip. -/
noncomputable def lowerStripDelta (X z : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (lowerStripD X z), edelta (1 / 100) 50 (lowerStripK X z) j) *
    Real.exp (∑ j ∈ Finset.range (lowerStripD X z), edelta (1 / 100) 50 (lowerStripK X z) j)

set_option maxRecDepth 100000 in
/-- Per-coordinate order-`50` truncation error of the upper strip. -/
noncomputable def upperStripDelta (X z : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (upperStripD X z), edelta (1 / 100) 50 (upperStripK X z) j) *
    Real.exp (∑ j ∈ Finset.range (upperStripD X z), edelta (1 / 100) 50 (upperStripK X z) j)

set_option maxRecDepth 100000 in
lemma lowerStripDelta_nonneg (X z : ℝ) : 0 ≤ lowerStripDelta X z := by
  unfold lowerStripDelta
  have : 0 ≤ ∑ j ∈ Finset.range (lowerStripD X z), edelta (1 / 100) 50 (lowerStripK X z) j :=
    Finset.sum_nonneg fun j _ => edelta_nonneg _ (by norm_num) _ _ _
  positivity

set_option maxRecDepth 100000 in
lemma upperStripDelta_nonneg (X z : ℝ) : 0 ≤ upperStripDelta X z := by
  unfold upperStripDelta
  have : 0 ≤ ∑ j ∈ Finset.range (upperStripD X z), edelta (1 / 100) 50 (upperStripK X z) j :=
    Finset.sum_nonneg fun j _ => edelta_nonneg _ (by norm_num) _ _ _
  positivity

set_option maxRecDepth 100000 in
/-- Polynomial over `exp(√·)` tends to zero. -/
theorem poly_over_exp_sqrt (a : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    Tendsto (fun L : ℝ => L ^ a / Real.exp (κ * Real.sqrt L)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => s ^ (2 * a) / Real.exp (κ * s)) atTop (𝓝 0) := by
    have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * a)
    have hcomp := (hbase.comp (Filter.tendsto_id.const_mul_atTop hκ)).const_mul ((κ ^ (2 * a))⁻¹)
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    simp only [Function.comp_apply, id]
    rw [mul_pow, Real.exp_neg]; field_simp
  refine (h1.comp Real.tendsto_sqrt_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  simp only [Function.comp_apply]
  rw [pow_mul, Real.sq_sqrt hL]

set_option maxRecDepth 100000 in
/-- The order-`50` per-coordinate error constant. -/
noncomputable def budgetC1 : ℝ := 10000 ^ 52 * StripMinorant.bump0DerivSup 51 / (2 * Real.pi) ^ 51

set_option maxRecDepth 100000 in
theorem budgetC1_nonneg : 0 ≤ budgetC1 := by
  unfold budgetC1
  have := StripMinorant.bump0DerivSup_nonneg 51
  positivity

set_option maxRecDepth 100000 in
/-- Closed form of the per-coordinate error at `η = 1/100`, order `50`. -/
theorem edelta_eq (K j : ℕ) :
    edelta (1 / 100) 50 K j = budgetC1 * ((j : ℝ) + 2) ^ 104 / (K : ℝ) ^ 50 := by
  unfold edelta budgetC1 StripMinorant.epsj
  push_cast
  rw [show ((j : ℝ) + 1 + 1) = (j : ℝ) + 2 by ring]
  rw [show ((1 : ℝ) / 100 / (100 * ((j : ℝ) + 2) ^ 2))⁻¹ = 10000 * ((j : ℝ) + 2) ^ 2 by
        rw [one_div, inv_div, div_inv_eq_mul]; ring]
  rw [mul_pow, show (((j : ℝ) + 2) ^ 2) ^ 52 = ((j : ℝ) + 2) ^ 104 by rw [← pow_mul]]
  ring

set_option maxRecDepth 100000 in
/-- The digit-sum tail bound behind the truncation error. -/
theorem sum_edelta_le (d K : ℕ) :
    (∑ j ∈ Finset.range d, edelta (1 / 100) 50 K j)
      ≤ budgetC1 * ((d : ℝ) + 1) ^ 105 / (K : ℝ) ^ 50 := by
  have hfac : (0 : ℝ) ≤ budgetC1 / (K : ℝ) ^ 50 := div_nonneg budgetC1_nonneg (by positivity)
  have hsum : ∑ j ∈ Finset.range d, ((j : ℝ) + 2) ^ 104 ≤ ((d : ℝ) + 1) ^ 105 := by
    calc ∑ j ∈ Finset.range d, ((j : ℝ) + 2) ^ 104
        ≤ ∑ _j ∈ Finset.range d, ((d : ℝ) + 1) ^ 104 := by
          apply Finset.sum_le_sum; intro j hj
          have hjd : (j : ℝ) + 1 ≤ (d : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
          have hle : (j : ℝ) + 2 ≤ (d : ℝ) + 1 := by linarith
          exact pow_le_pow_left₀ (by positivity) hle 104
      _ = (d : ℝ) * ((d : ℝ) + 1) ^ 104 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ 104 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((d : ℝ) + 1) ^ 105 := by ring
  calc ∑ j ∈ Finset.range d, edelta (1 / 100) 50 K j
      = (budgetC1 / (K : ℝ) ^ 50) * ∑ j ∈ Finset.range d, ((j : ℝ) + 2) ^ 104 := by
        simp_rw [edelta_eq]; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ (budgetC1 / (K : ℝ) ^ 50) * ((d : ℝ) + 1) ^ 105 := mul_le_mul_of_nonneg_left hsum hfac
    _ = budgetC1 * ((d : ℝ) + 1) ^ 105 / (K : ℝ) ^ 50 := by ring

set_option maxRecDepth 100000 in
/-- Lower bound on the log-endpoint: `log P₊ ≥ c'·√L`. -/
theorem lowerStrip_logPp_lb (z : ℝ) :
    ∀ᶠ X : ℕ in atTop,
      Real.sqrt (Real.log 2 / 2) / 2 * Real.sqrt (Ldef X) ≤ Real.log (lowerStripPp X z) := by
  have hL2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLtend : Tendsto (fun X : ℕ => Ldef X) atTop atTop := by
    unfold Ldef
    exact Real.tendsto_log_atTop.comp
      (by simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  filter_upwards [(lowerStrip_L_div_d_sq_tendsto z).eventually_const_le
      (show Real.log 2 / 2 < Real.log 2 by linarith),
    hLtend.eventually_ge_atTop 0] with X hd2 hLX0
  set d : ℝ := (lowerStripD X z : ℝ) with hd
  have hdpos : (1 : ℝ) ≤ d := by
    rw [hd]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by unfold lowerStripD; omega)
  set s : ℝ := Real.sqrt (Ldef X) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = Ldef X := Real.mul_self_sqrt hLX0
  set c' : ℝ := Real.sqrt (Real.log 2 / 2) / 2 with hc'def
  have hc'0 : 0 ≤ c' := by rw [hc'def]; positivity
  have hd2' : d ^ 2 ≤ (2 / Real.log 2) * Ldef X := by
    have h := hd2
    rw [le_div_iff₀ (by nlinarith [hdpos] : (0 : ℝ) < d ^ 2)] at h
    rw [show (2 : ℝ) / Real.log 2 * Ldef X = 2 * Ldef X / Real.log 2 by ring, le_div_iff₀ hL2]
    nlinarith [h]
  have hd_le : d ≤ Real.sqrt (2 / Real.log 2) * s := by
    rw [hs, ← Real.sqrt_mul (by positivity)]
    calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt ((2 / Real.log 2) * Ldef X) := Real.sqrt_le_sqrt hd2'
  have hconst : 2 * c' * Real.sqrt (2 / Real.log 2) = 1 := by
    rw [hc'def, show 2 * (Real.sqrt (Real.log 2 / 2) / 2) = Real.sqrt (Real.log 2 / 2) by ring,
      ← Real.sqrt_mul (by positivity), show (Real.log 2 / 2) * (2 / Real.log 2) = 1 by field_simp]
    exact Real.sqrt_one
  have hfin : (2 * c' * Real.sqrt (2 / Real.log 2)) * (s * s) = Ldef X := by
    rw [hconst, one_mul, hss]
  have hdq : d + 1 / 4 ≤ 2 * d := by linarith
  have t1 : c' * s * (d + 1 / 4) ≤ c' * s * (2 * d) := mul_le_mul_of_nonneg_left hdq (by positivity)
  have t2 : (2 * c' * s) * d ≤ (2 * c' * s) * (Real.sqrt (2 / Real.log 2) * s) :=
    mul_le_mul_of_nonneg_left hd_le (by positivity)
  have hprod : c' * s * (d + 1 / 4) ≤ Ldef X := by nlinarith [t1, t2, hfin]
  have hlogeq : Real.log (lowerStripPp X z) = Ldef X / (d + 1 / 4) := by
    rw [lowerStripPp, Real.log_exp]
  rw [hlogeq, le_div_iff₀ (by linarith)]
  exact hprod

set_option maxRecDepth 100000 in
/-- `|P| · δ → 0` for the lower strip. -/
theorem lowerStrip_cardDelta_tendsto (z : ℝ) :
    Tendsto (fun X : ℕ => ((lowerStripPrimes X z).card : ℝ) * lowerStripDelta X z)
      atTop (𝓝 0) := by
  have hL2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c' : ℝ := Real.sqrt (Real.log 2 / 2) / 2 with hc'def
  have hc'pos : 0 < c' := by
    rw [hc'def]
    have := Real.sqrt_pos.mpr (show (0 : ℝ) < Real.log 2 / 2 by linarith); linarith
  have hLtend : Tendsto (fun X : ℕ => Ldef X) atTop atTop := by
    unfold Ldef
    exact Real.tendsto_log_atTop.comp
      (by simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  -- Two `→ 0` upper bounds.
  have hUtend : Tendsto
      (fun X : ℕ => 2 ^ 51 * budgetC1 * (2 * Ldef X) ^ 105 / Real.exp (4 * c' * Real.sqrt (Ldef X)))
      atTop (𝓝 0) := by
    have h := ((poly_over_exp_sqrt 105 (4 * c') (by linarith)).comp hLtend).const_mul
      (2 ^ 51 * budgetC1 * 2 ^ 105)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards with X; simp only [Function.comp_apply]; rw [mul_pow]; ring
  have hStend : Tendsto
      (fun X : ℕ => 2 ^ 50 * budgetC1 * (2 * Ldef X) ^ 105 / Real.exp (5 * c' * Real.sqrt (Ldef X)))
      atTop (𝓝 0) := by
    have h := ((poly_over_exp_sqrt 105 (5 * c') (by linarith)).comp hLtend).const_mul
      (2 ^ 50 * budgetC1 * 2 ^ 105)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards with X; simp only [Function.comp_apply]; rw [mul_pow]; ring
  -- `u = lowerStripU → ∞`.
  have hu0 : Tendsto (fun X : ℕ => u0 X) atTop atTop := by
    have h_tendsto : Tendsto (fun s : ℝ => s + (1 / 2) * Real.log (2 * s)) atTop atTop := by
      refine Filter.Tendsto.atTop_add_atTop tendsto_id ?_
      exact Filter.Tendsto.const_mul_atTop (by norm_num)
        (Real.tendsto_log_atTop.comp (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id))
    exact h_tendsto.comp sval_tendsto_atTop
  have huinf : Tendsto (fun X : ℕ => lowerStripU X z) atTop atTop := by
    simp only [lowerStripU, sub_eq_add_neg]
    exact Filter.tendsto_atTop_add_const_right _ (-z) hu0
  -- Per-`X` structural facts.
  have hfacts : ∀ᶠ X : ℕ in atTop,
      (c' * Real.sqrt (Ldef X) ≤ Real.log (lowerStripPp X z)) ∧
      (0 ≤ Ldef X) ∧ (0 < lowerStripPp X z) ∧
      ((lowerStripPrimes X z).card : ℝ) ≤ lowerStripPp X z ∧
      ((1 : ℝ) / 2) * (lowerStripPp X z) ^ ((1 : ℝ) / 10) ≤ (lowerStripK X z : ℝ) ∧
      ((lowerStripD X z : ℝ) + 1) ≤ 2 * Ldef X := by
    filter_upwards [lowerStrip_logPp_lb z,
      hLtend.eventually_ge_atTop 0,
      ((lowerStrip_endpoints_tendsto z).1).eventually_gt_atTop 0,
      ((lowerStrip_endpoints_tendsto z).1).eventually_ge_atTop ((2 : ℝ) ^ 10),
      huinf.eventually_ge_atTop 1,
      hLtend.eventually_ge_atTop 2] with X hlog hL0 hPp0 hPp10 hu1 hL2ge
    refine ⟨hlog, hL0, hPp0, ?_, ?_, ?_⟩
    · have h1 : (lowerStripPrimes X z).card ≤ ⌊lowerStripPp X z⌋₊ := by
        unfold lowerStripPrimes primesIoc
        exact le_trans (Finset.card_filter_le _ _) (by rw [Nat.card_Ioc]; omega)
      calc ((lowerStripPrimes X z).card : ℝ) ≤ (⌊lowerStripPp X z⌋₊ : ℝ) := by exact_mod_cast h1
        _ ≤ lowerStripPp X z := Nat.floor_le hPp0.le
    · have hx2 : (2 : ℝ) ≤ (lowerStripPp X z) ^ ((1 : ℝ) / 10) := by
        rw [show (2 : ℝ) = ((2 : ℝ) ^ 10) ^ ((1 : ℝ) / 10) by
              rw [← Real.rpow_natCast 2 10, ← Real.rpow_mul (by norm_num)]; norm_num]
        exact Real.rpow_le_rpow (by positivity) hPp10 (by norm_num)
      have hlt : (lowerStripPp X z) ^ ((1 : ℝ) / 10) - 1 < (lowerStripK X z : ℝ) := by
        unfold lowerStripK
        have := Nat.lt_floor_add_one ((lowerStripPp X z) ^ ((1 : ℝ) / 10))
        linarith
      linarith
    · -- d + 1 ≤ 2 L
      unfold lowerStripD
      push_cast
      have hfl : (⌊Ldef X / lowerStripU X z⌋₊ : ℝ) ≤ Ldef X / lowerStripU X z :=
        Nat.floor_le (by positivity)
      have hLu : Ldef X / lowerStripU X z ≤ Ldef X := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [hL0, hu1]
      linarith
  refine squeeze_zero' ?_ ?_ hUtend
  · filter_upwards with X
    exact mul_nonneg (by positivity) (lowerStripDelta_nonneg _ _)
  · filter_upwards [hfacts, hStend.eventually_le_const (show (0 : ℝ) < Real.log 2 by exact hL2)]
      with X hf hSb
    obtain ⟨hlog, hL0, hPp0, hcard, hK, hdL⟩ := hf
    set L : ℝ := Ldef X with hLset
    set Pp : ℝ := lowerStripPp X z with hPpset
    set d : ℝ := (lowerStripD X z : ℝ) with hdset
    set Kr : ℝ := (lowerStripK X z : ℝ) with hKset
    set S : ℝ := ∑ j ∈ Finset.range (lowerStripD X z), edelta (1 / 100) 50 (lowerStripK X z) j
      with hSdef
    have hSnn : 0 ≤ S := Finset.sum_nonneg fun j _ => edelta_nonneg _ (by norm_num) _ _ _
    have hbC1 : 0 ≤ budgetC1 := budgetC1_nonneg
    have hPp10pos : 0 < Pp ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hPp0 _
    have hK0 : 0 < Kr := by nlinarith [hK, hPp10pos]
    have hd1nn : 0 ≤ d + 1 := by positivity
    have h2Lnn : 0 ≤ 2 * L := by linarith
    -- `S ≤ budgetC1 (d+1)^105 / Kr^50`
    have hSraw : S ≤ budgetC1 * (d + 1) ^ 105 / Kr ^ 50 := sum_edelta_le _ _
    have hdL105 : (d + 1) ^ 105 ≤ (2 * L) ^ 105 := by gcongr
    -- `Kr^50 ≥ Pp^5 / 2^50`
    have hpow : (Pp ^ ((1 : ℝ) / 10)) ^ (50 : ℕ) = Pp ^ 5 := by
      rw [← Real.rpow_natCast (Pp ^ ((1 : ℝ) / 10)) 50, ← Real.rpow_mul hPp0.le,
        show ((1 : ℝ) / 10) * ((50 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hK50 : Pp ^ 5 / 2 ^ 50 ≤ Kr ^ 50 := by
      have h1 : ((1 : ℝ) / 2 * Pp ^ ((1 : ℝ) / 10)) ^ (50 : ℕ) ≤ Kr ^ 50 :=
        pow_le_pow_left₀ (by positivity) hK 50
      rw [mul_pow, hpow] at h1
      rw [div_le_iff₀ (by norm_num)]; nlinarith [h1]
    -- `Pp ≥ exp(c'√L)`, hence `Pp^4, Pp^5 ≥ exp(·)`.
    have hPpexp : Real.exp (c' * Real.sqrt L) ≤ Pp := by
      calc Real.exp (c' * Real.sqrt L) ≤ Real.exp (Real.log Pp) := Real.exp_le_exp.mpr hlog
        _ = Pp := Real.exp_log hPp0
    have hPp4 : Real.exp (4 * c' * Real.sqrt L) ≤ Pp ^ 4 := by
      rw [show (4 : ℝ) * c' * Real.sqrt L = ((4 : ℕ) : ℝ) * (c' * Real.sqrt L) by push_cast; ring,
        Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) hPpexp 4
    have hPp5 : Real.exp (5 * c' * Real.sqrt L) ≤ Pp ^ 5 := by
      rw [show (5 : ℝ) * c' * Real.sqrt L = ((5 : ℕ) : ℝ) * (c' * Real.sqrt L) by push_cast; ring,
        Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) hPpexp 5
    have hexp4pos : 0 < Real.exp (4 * c' * Real.sqrt L) := Real.exp_pos _
    have hexp5pos : 0 < Real.exp (5 * c' * Real.sqrt L) := Real.exp_pos _
    have hKr50 : (0 : ℝ) < Kr ^ 50 := pow_pos hK0 50
    have hPp5pos : (0 : ℝ) < Pp ^ 5 := pow_pos hPp0 5
    -- `S * Kr^50 ≤ budgetC1 (d+1)^105` and `Pp^5 ≤ 2^50 Kr^50`.
    have hraw' : S * Kr ^ 50 ≤ budgetC1 * (d + 1) ^ 105 := by
      rw [← le_div_iff₀ hKr50]; exact hSraw
    have hPK : Pp ^ 5 ≤ 2 ^ 50 * Kr ^ 50 := by
      rw [div_le_iff₀ (by norm_num)] at hK50; linarith [hK50]
    have hbnum : budgetC1 * (d + 1) ^ 105 ≤ budgetC1 * (2 * L) ^ 105 :=
      mul_le_mul_of_nonneg_left hdL105 hbC1
    -- `S * Pp^5 ≤ 2^50 budgetC1 (2L)^105`.
    have hSPp5 : S * Pp ^ 5 ≤ 2 ^ 50 * budgetC1 * (2 * L) ^ 105 := by
      calc S * Pp ^ 5 ≤ S * (2 ^ 50 * Kr ^ 50) := mul_le_mul_of_nonneg_left hPK hSnn
        _ = 2 ^ 50 * (S * Kr ^ 50) := by ring
        _ ≤ 2 ^ 50 * (budgetC1 * (d + 1) ^ 105) := mul_le_mul_of_nonneg_left hraw' (by norm_num)
        _ ≤ 2 ^ 50 * (budgetC1 * (2 * L) ^ 105) := mul_le_mul_of_nonneg_left hbnum (by norm_num)
        _ = 2 ^ 50 * budgetC1 * (2 * L) ^ 105 := by ring
    -- `exp S ≤ 2`.
    have hSle : S ≤ 2 ^ 50 * budgetC1 * (2 * L) ^ 105 / Real.exp (5 * c' * Real.sqrt L) := by
      rw [le_div_iff₀ hexp5pos]
      calc S * Real.exp (5 * c' * Real.sqrt L) ≤ S * Pp ^ 5 :=
            mul_le_mul_of_nonneg_left hPp5 hSnn
        _ ≤ 2 ^ 50 * budgetC1 * (2 * L) ^ 105 := hSPp5
    have hexpS : Real.exp S ≤ 2 := by
      calc Real.exp S ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (le_trans hSle hSb)
        _ = 2 := Real.exp_log (by norm_num)
    -- Final bound.
    have hcardnn : (0 : ℝ) ≤ ((lowerStripPrimes X z).card : ℝ) := by positivity
    have hδ : lowerStripDelta X z = S * Real.exp S := rfl
    have hcardδnn : (0 : ℝ) ≤ ((lowerStripPrimes X z).card : ℝ) * lowerStripDelta X z :=
      mul_nonneg hcardnn (lowerStripDelta_nonneg _ _)
    have hcardδ_le : ((lowerStripPrimes X z).card : ℝ) * lowerStripDelta X z ≤ 2 * (Pp * S) := by
      have h1 : S * Real.exp S ≤ S * 2 := mul_le_mul_of_nonneg_left hexpS hSnn
      calc ((lowerStripPrimes X z).card : ℝ) * lowerStripDelta X z
          = ((lowerStripPrimes X z).card : ℝ) * (S * Real.exp S) := by rw [hδ]
        _ ≤ Pp * (S * 2) := mul_le_mul hcard h1 (mul_nonneg hSnn (Real.exp_nonneg _)) hPp0.le
        _ = 2 * (Pp * S) := by ring
    have hmain : ((lowerStripPrimes X z).card : ℝ) * lowerStripDelta X z * Pp ^ 4
        ≤ 2 ^ 51 * budgetC1 * (2 * L) ^ 105 := by
      calc ((lowerStripPrimes X z).card : ℝ) * lowerStripDelta X z * Pp ^ 4
          ≤ (2 * (Pp * S)) * Pp ^ 4 := mul_le_mul_of_nonneg_right hcardδ_le (pow_nonneg hPp0.le 4)
        _ = 2 * (S * Pp ^ 5) := by ring
        _ ≤ 2 * (2 ^ 50 * budgetC1 * (2 * L) ^ 105) := mul_le_mul_of_nonneg_left hSPp5 (by norm_num)
        _ = 2 ^ 51 * budgetC1 * (2 * L) ^ 105 := by ring
    rw [le_div_iff₀ hexp4pos]
    calc ((lowerStripPrimes X z).card : ℝ) * lowerStripDelta X z * Real.exp (4 * c' * Real.sqrt L)
        ≤ ((lowerStripPrimes X z).card : ℝ) * lowerStripDelta X z * Pp ^ 4 :=
          mul_le_mul_of_nonneg_left hPp4 hcardδnn
      _ ≤ 2 ^ 51 * budgetC1 * (2 * L) ^ 105 := hmain

set_option maxRecDepth 100000 in
/-- `|P| · δ → 0` for the upper strip (by the `z ↦ -z` symmetry with the lower strip). -/
theorem upperStrip_cardDelta_tendsto (z : ℝ) :
    Tendsto (fun X : ℕ => ((upperStripPrimes X z).card : ℝ) * upperStripDelta X z)
      atTop (𝓝 0) := by
  have key : ∀ X : ℕ, ((upperStripPrimes X z).card : ℝ) * upperStripDelta X z
      = ((lowerStripPrimes X (-z)).card : ℝ) * lowerStripDelta X (-z) := by
    intro X
    have hU : upperStripU X z = lowerStripU X (-z) := by unfold upperStripU lowerStripU; ring
    have hD : upperStripD X z = lowerStripD X (-z) := by unfold upperStripD lowerStripD; rw [hU]
    have hPm : upperStripPm X z = lowerStripPm X (-z) := by
      unfold upperStripPm lowerStripPm; rw [hD]
    have hPp : upperStripPp X z = lowerStripPp X (-z) := by
      unfold upperStripPp lowerStripPp; rw [hD]
    have hK : upperStripK X z = lowerStripK X (-z) := by unfold upperStripK lowerStripK; rw [hPp]
    have hP : upperStripPrimes X z = lowerStripPrimes X (-z) := by
      unfold upperStripPrimes lowerStripPrimes; rw [hPm, hPp]
    have hDelta : upperStripDelta X z = lowerStripDelta X (-z) := by
      unfold upperStripDelta lowerStripDelta; rw [hD, hK]
    rw [hP, hDelta]
  exact (lowerStrip_cardDelta_tendsto (-z)).congr'
    (Filter.Eventually.of_forall (fun X => (key X).symm))

end Erdos731
end
