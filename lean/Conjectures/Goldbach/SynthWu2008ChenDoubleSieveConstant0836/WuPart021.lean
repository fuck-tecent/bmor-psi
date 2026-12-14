import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart012
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart016
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart017
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart020

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKCleanSmooth

noncomputable section

open Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem kClean_smooth_error_scale_product_le {x M T L : ℝ}
    (hx : 0 < x) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hMT : M * T ≤ x) (hTx : T ≤ 2 * x ^ (1 / 9 : ℝ))
    (hLx : L ≤ x ^ (5 / 9 : ℝ)) :
    M * T ^ 2 * L ≤ 2 * x ^ (5 / 3 : ℝ) := by
  calc
    _ = (M * T) * T * L := by ring
    _ ≤ x * (2 * x ^ (1 / 9 : ℝ)) * x ^ (5 / 9 : ℝ) := by gcongr
    _ = 2 * (x ^ (1 : ℝ) * x ^ (1 / 9 : ℝ) * x ^ (5 / 9 : ℝ)) := by
      rw [Real.rpow_one]
      ring
    _ = 2 * x ^ (5 / 3 : ℝ) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      norm_num

theorem kClean_alpha_sq_mul_smooth_envelopes_le_c2
    {i k j : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) (hj : 1 ≤ j)
    {x M T L : ℝ} (hx : 1 ≤ x) (hM : 1 ≤ M) (hT : 1 ≤ T) (hL : 1 ≤ L)
    (hMT : M * T ≤ x) (hTx : T ≤ 2 * x ^ (1 / 9 : ℝ))
    (hLx : L ≤ x ^ (5 / 9 : ℝ))
    (S N Q : Finset ℕ) (hS : ∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hN : N ⊆ Ioc 0 ⌊T⌋₊) (hQ : Q ⊆ Ioc 0 ⌊L⌋₊)
    (α β c : ℕ → ℝ)
    (hα : ∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ))
    (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) (a : ℤ) :
    (∑ m ∈ S, α m ^ 2) *
        (smoothUErrorEnvelope N Q β c a + smoothVErrorEnvelope N Q β c a) ≤
      8 * x ^ (5 / 3 : ℝ) *
        (1 + Real.log (2 * x)) ^ (i ^ 2 - 1 + 2 * (k - 1) + 8 * j) := by
  let H := 1 + Real.log (2 * x)
  have hH : 1 ≤ H := by
    have := Real.log_nonneg (show 1 ≤ 2 * x by linarith)
    dsimp [H]
    linarith
  have hMx : M ≤ x := (le_mul_of_one_le_right (by linarith : 0 ≤ M) hT).trans hMT
  have hT' : T ≤ 2 * x := hTx.trans (by
    gcongr
    simpa using Real.rpow_le_rpow_of_exponent_le hx (show (1 / 9 : ℝ) ≤ 1 by norm_num))
  have hL' : L ≤ x := hLx.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (show (5 / 9 : ℝ) ≤ 1 by norm_num))
  have log_mono : ∀ y : ℝ, 1 ≤ y → y ≤ 2 * x → 1 + Real.log y ≤ H := by
    intro y hy hyx
    dsimp [H]
    gcongr
  have hlogT := Real.log_nonneg hT
  have hlogL := Real.log_nonneg hL
  have hpowT : (1 + Real.log T) ^ (k - 1) ≤ H ^ (k - 1) :=
    pow_le_pow_left₀ (by positivity) (log_mono T hT (by linarith)) _
  have hpowL : (1 + Real.log L) ^ (8 * j) ≤ H ^ (8 * j) :=
    pow_le_pow_left₀ (by positivity) (log_mono L hL (by linarith)) _
  have hpowL' : (1 + Real.log L) ^ (5 * j - 1) ≤ H ^ (8 * j) :=
    (pow_le_pow_left₀ (by positivity) (log_mono L hL (by linarith)) _).trans
      (pow_le_pow_right₀ hH (by omega))
  have hU : smoothUErrorEnvelope N Q β c a ≤
      T ^ 2 * L * H ^ (2 * (k - 1) + 8 * j) := by
    calc
      _ ≤ (T * (1 + Real.log T) ^ (k - 1)) ^ 2 * (1 + Real.log L) ^ (8 * j) :=
        smoothUErrorEnvelope_le_fouvryTau hk j hT hL N Q hN hQ β c hβ hc a
      _ ≤ (T * H ^ (k - 1)) ^ 2 * H ^ (8 * j) := by gcongr
      _ ≤ (T * H ^ (k - 1)) ^ 2 * H ^ (8 * j) * L :=
        le_mul_of_one_le_right (by positivity) hL
      _ = _ := by rw [pow_add, mul_pow, ← pow_mul]; ring
  have hV : smoothVErrorEnvelope N Q β c a ≤
      T ^ 2 * L * H ^ (2 * (k - 1) + 8 * j) := by
    calc
      _ ≤ (T * (1 + Real.log T) ^ (k - 1)) ^ 2 * L *
          (1 + Real.log L) ^ (5 * j - 1) :=
        smoothVErrorEnvelope_le_fouvryTau hk hj hT hL N Q hN hQ β c hβ hc a
      _ ≤ (T * H ^ (k - 1)) ^ 2 * L * H ^ (8 * j) := by gcongr
      _ = _ := by rw [pow_add, mul_pow, ← pow_mul]; ring
  have hA : (∑ m ∈ S, α m ^ 2) ≤ 2 * M * H ^ (i ^ 2 - 1) := by
    refine (sum_alpha_sq_dyadic_le hi hM S hS α hα).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀
      (by have := Real.log_nonneg (show 1 ≤ 2 * M by linarith); positivity)
      (log_mono (2 * M) (by linarith) (by linarith)) _
  calc
    _ ≤ (2 * M * H ^ (i ^ 2 - 1)) *
        (2 * (T ^ 2 * L * H ^ (2 * (k - 1) + 8 * j))) :=
      mul_le_mul hA (by linarith)
        (add_nonneg (smoothUErrorEnvelope_nonneg ..) (smoothVErrorEnvelope_nonneg ..))
        (by positivity)
    _ = 4 * (M * T ^ 2 * L) * H ^ (i ^ 2 - 1 + 2 * (k - 1) + 8 * j) := by
      simp only [pow_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      convert mul_le_mul_of_nonneg_left
        (kClean_smooth_error_scale_product_le (by linarith)
          (by linarith) (by linarith) hMT hTx hLx) (by norm_num : (0 : ℝ) ≤ 4) using 1
      ring

theorem kClean_eventually_smooth_error_log_payment (K A : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop,
      C * x ^ (5 / 3 : ℝ) * (1 + Real.log (2 * x)) ^ K ≤
        x ^ 2 / Real.log x ^ A := by
  have hsmall : (fun x : ℝ => Real.log x ^ (K + A)) =o[atTop]
      (fun x => x ^ (1 / 3 : ℝ)) := by
    simpa only [Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop (K + A : ℕ) (by norm_num : (0 : ℝ) < 1 / 3)
  have hbound := (hsmall.const_mul_left (C * 3 ^ K)).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hbound, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hb hx hlog
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := by linarith
  have hH0 : 0 ≤ 1 + Real.log (2 * x) := by
    have := Real.log_nonneg (show 1 ≤ 2 * x by linarith)
    linarith
  have hH : 1 + Real.log (2 * x) ≤ 3 * Real.log x := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne']
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    linarith
  have hb' : C * 3 ^ K * Real.log x ^ (K + A) ≤ x ^ (1 / 3 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ C * 3 ^ K *
      Real.log x ^ (K + A)), abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using hb
  apply (le_div_iff₀ (pow_pos hlog0 A)).mpr
  calc
    _ ≤ C * x ^ (5 / 3 : ℝ) * (3 * Real.log x) ^ K * Real.log x ^ A := by
      gcongr
    _ = x ^ (5 / 3 : ℝ) * (C * 3 ^ K * Real.log x ^ (K + A)) := by
      rw [pow_add, mul_pow]
      ring
    _ ≤ x ^ (5 / 3 : ℝ) * x ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hb' (Real.rpow_nonneg hx0.le _)
    _ = x ^ 2 := by
      rw [← Real.rpow_add hx0]
      norm_num

theorem kClean_alpha_sq_mul_smooth_envelopes_c2_log_payment
    {i k j : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) (hj : 1 ≤ j)
    (A : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ M T L : ℝ,
      1 ≤ M → 1 ≤ T → 1 ≤ L → M * T ≤ x →
      T ≤ 2 * x ^ (1 / 9 : ℝ) → L ≤ x ^ (5 / 9 : ℝ) →
      ∀ S N Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      N ⊆ Ioc 0 ⌊T⌋₊ → Q ⊆ Ioc 0 ⌊L⌋₊ →
      ∀ α β c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) → ∀ a : ℤ,
      C * ((∑ m ∈ S, α m ^ 2) *
        (smoothUErrorEnvelope N Q β c a + smoothVErrorEnvelope N Q β c a)) ≤
          x ^ 2 / Real.log x ^ A := by
  filter_upwards [kClean_eventually_smooth_error_log_payment
    (i ^ 2 - 1 + 2 * (k - 1) + 8 * j) A (mul_nonneg hC (by norm_num : (0 : ℝ) ≤ 8)),
    eventually_ge_atTop (1 : ℝ)] with x hp hx
  intro M T L hM hT hL hMT hTx hLx S N Q hS hN hQ α β c hα hβ hc a
  have h := mul_le_mul_of_nonneg_left
    (kClean_alpha_sq_mul_smooth_envelopes_le_c2 hi hk hj hx hM hT hL hMT hTx hLx
      S N Q hS hN hQ α β c hα hβ hc a) hC
  exact h.trans (by simpa only [mul_assoc] using hp)

theorem kClean_dispersionUV_smooth_c2_log_payment
    {i k j : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) (hj : 1 ≤ j) (A : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ M T L : ℝ,
      1 ≤ M → 1 ≤ T → 1 ≤ L → M * T ≤ x →
      T ≤ 2 * x ^ (1 / 9 : ℝ) → L ≤ x ^ (5 / 9 : ℝ) →
      ∀ S P N Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ P) →
      N ⊆ Ioc 0 ⌊T⌋₊ → Q ⊆ Ioc 0 ⌊L⌋₊ →
      ∀ α β c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) → ∀ a : ℤ,
      (∑ m ∈ S, α m ^ 2) *
        (|dispersionU P N Q (fun m => scaledDyadicCutoff M m) β c a -
            smoothUMain M N Q β c a| +
          2 * |dispersionV P N Q (fun m => scaledDyadicCutoff M m) β c a -
            smoothUMain M N Q β c a|) ≤ x ^ 2 / Real.log x ^ A := by
  obtain ⟨CU, hCU, hU⟩ := dispersionU_smooth_uniform_error
  obtain ⟨CV, hCV, hV⟩ := dispersionV_smooth_uniform_error
  have hC : 0 ≤ CU + 2 * CV := by positivity
  filter_upwards [kClean_alpha_sq_mul_smooth_envelopes_c2_log_payment hi hk hj A hC] with x hx
  intro M T L hM hT hL hMT hTx hLx S P N Q hS hP hN hQ α β c hα hβ hc a
  have hQ0 : ∀ q ∈ Q, q ≠ 0 := fun q hq => (mem_Ioc.mp (hQ hq)).1.ne'
  have hu := hU M (by linarith) P hP N Q β c a hQ0
  have hv := hV M (by linarith) P hP N Q β c a hQ0
  have heu := smoothUErrorEnvelope_nonneg N Q β c a
  have hev := smoothVErrorEnvelope_nonneg N Q β c a
  calc
    _ ≤ (∑ m ∈ S, α m ^ 2) *
        ((CU + 2 * CV) * (smoothUErrorEnvelope N Q β c a + smoothVErrorEnvelope N Q β c a)) := by
      apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun _ _ => sq_nonneg _))
      nlinarith [mul_nonneg hCU.le hev, mul_nonneg hCV.le heu]
    _ = (CU + 2 * CV) * ((∑ m ∈ S, α m ^ 2) *
        (smoothUErrorEnvelope N Q β c a + smoothVErrorEnvelope N Q β c a)) := by ring
    _ ≤ _ := hx M T L hM hT hL hMT hTx hLx S N Q hS hN hQ α β c hα hβ hc a

theorem kClean_dispersionUV_smooth_c2_dyadic_log_payment
    {i k j : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) (hj : 1 ≤ j) (A : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ M T L : ℝ,
      1 ≤ M → 1 ≤ T → 1 ≤ L → 4 * M * T = x →
      T ≤ x ^ (1 / 9 : ℝ) → L ≤ x ^ (5 / 9 : ℝ) →
      ∀ S P N Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ P) →
      (∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T) →
      Q ⊆ Ioc 0 ⌊L⌋₊ → ∀ α β c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) → ∀ a : ℤ,
      (∑ m ∈ S, α m ^ 2) *
        (|dispersionU P N Q (fun m => scaledDyadicCutoff M m) β c a -
            smoothUMain M N Q β c a| +
          2 * |dispersionV P N Q (fun m => scaledDyadicCutoff M m) β c a -
            smoothUMain M N Q β c a|) ≤ x ^ 2 / Real.log x ^ A := by
  filter_upwards [kClean_dispersionUV_smooth_c2_log_payment hi hk hj A] with x hx
  intro M T L hM hT hL hxMT hTx hLx S P N Q hS hP hN hQ α β c hα hβ hc a
  have hN' : N ⊆ Ioc 0 ⌊2 * T⌋₊ := by
    intro n hn
    have hn' := hN n hn
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor hn'.2⟩
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  exact hx M (2 * T) L hM (by linarith) hL
    (by nlinarith [mul_nonneg (by linarith : 0 ≤ M) (by linarith : 0 ≤ T)])
    (by linarith) hLx S P N Q hS hP hN' hQ α β c hα hβ hc a

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryExtendedParameters

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem c2_extended_parameter_caps {ν ε : ℝ}
    (hεν : ε ≤ ν) (hν : ν ≤ 1 / 10 + ε / 10) :
    ε ≤ 1 / 9 ∧ ν ≤ 1 / 9 := by
  constructor <;> linarith

theorem c2_extended_S_eq_zero {ν ε : ℝ}
    (hε : 0 < ε) (hν : 1 / 10 < ν) : c2SExponent ν ε = 0 := by
  apply c2SExponent_eq_zero_near_endpoint
  linarith

theorem c2_extended_exponent_bounds {ν ε : ℝ} (hε : 0 < ε)
    (hεν : ε ≤ ν) (hν : ν ≤ 1 / 10 + ε / 10) :
    0 ≤ c2RExponent ν ε ∧ 0 ≤ c2SExponent ν ε ∧
      c2RExponent ν ε + c2SExponent ν ε = (5 - 5 * ν) / 9 - ε ∧
      2 * c2RExponent ν ε + c2SExponent ν ε ≤ 1 - 3 * ε / 2 ∧
      5 * ν / 4 + 7 * c2RExponent ν ε / 4 + 2 * c2SExponent ν ε ≤
        1 - 3 * ε / 2 := by
  by_cases hold : ν ≤ 1 / 10
  · exact c2_exponent_bounds hε.le hεν hold
  · have hs := c2_extended_S_eq_zero hε (lt_of_not_ge hold)
    obtain ⟨hεcap, hνcap⟩ := c2_extended_parameter_caps hεν hν
    unfold c2RExponent
    rw [hs]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem c2_extended_secondary_exponent_margin {ν ε : ℝ}
    (hε : 0 < ε) (hεν : ε ≤ ν) (hν : ν ≤ 1 / 10 + ε / 10) :
    ν + 3 * c2RExponent ν ε / 4 + 3 * c2SExponent ν ε / 2 - 1 / 2 ≤
      -(3 * ε / 4) := by
  by_cases hold : ν ≤ 1 / 10
  · exact c2_direct_secondary_exponent_margin hε.le hεν hold
  · have hs := c2_extended_S_eq_zero hε (lt_of_not_ge hold)
    obtain ⟨hεcap, hνcap⟩ := c2_extended_parameter_caps hεν hν
    unfold c2RExponent
    rw [hs]
    linarith

theorem c2_extended_normalized_margins {ν ε L : ℝ}
    (hε : 0 < ε) (hεν : ε ≤ ν) (hν : ν ≤ 1 / 10 + ε / 10)
    (hL : L ≤ ε / 4) :
    c2RExponent ν ε + c2SExponent ν ε / 2 - 1 / 2 + L ≤ -(ε / 2) ∧
    5 * ν / 4 + 7 * c2RExponent ν ε / 4 + 2 * c2SExponent ν ε - 1 + L ≤
      -(ε / 2) ∧
    ν + 3 * c2RExponent ν ε / 4 + 3 * c2SExponent ν ε / 2 - 1 / 2 + L ≤
      -(ε / 2) := by
  by_cases hold : ν ≤ 1 / 10
  · exact c2_direct_normalized_margins hε.le hεν hold hL
  · obtain ⟨_, _, _, hfirst, hsecond⟩ := c2_extended_exponent_bounds hε hεν hν
    have hthird := c2_extended_secondary_exponent_margin hε hεν hν
    refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem c2_extended_short_add_S_le_half {ν ε : ℝ}
    (hε : 0 < ε) (hεν : ε ≤ ν) (hν : ν ≤ 1 / 10 + ε / 10) :
    ν + c2SExponent ν ε ≤ 1 / 2 := by
  obtain ⟨hεcap, hνcap⟩ := c2_extended_parameter_caps hεν hν
  unfold c2SExponent
  have hmax : max 0 ((1 - 10 * ν) / 9 - ε / 2) ≤ 1 / 2 - ν :=
    max_le (by linarith) (by linarith)
  linarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryExtendedPayment

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem c2_extended_zero_monomial {x ν ε L : ℝ}
    (hx : 1 ≤ x) (hε : 0 < ε) (hεν : ε ≤ ν) (hν : ν ≤ 1 / 10 + ε / 10)
    (hL : L ≤ ε / 4) :
    x ^ L * (x ^ c2RExponent ν ε * Real.sqrt (x ^ c2SExponent ν ε) /
      Real.sqrt x) ≤ x ^ (-(ε / 2)) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le,
    ← Real.rpow_add hx0, ← Real.rpow_sub hx0, ← Real.rpow_add hx0]
  apply Real.rpow_le_rpow_of_exponent_le hx
  have h := (c2_extended_normalized_margins hε hεν hν hL).1
  linarith

theorem c2_extended_main_monomial {x ν ε L : ℝ}
    (hx : 1 ≤ x) (hε : 0 < ε) (hεν : ε ≤ ν) (hν : ν ≤ 1 / 10 + ε / 10)
    (hL : L ≤ ε / 4) :
    x ^ L * ((x ^ ν) ^ (5 / 4 : ℝ) *
      (x ^ c2RExponent ν ε) ^ (7 / 4 : ℝ) *
      (x ^ c2SExponent ν ε) ^ 2 / x) ≤ x ^ (-(ε / 2)) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le,
    ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
  conv_lhs => arg 2; arg 2; rw [← Real.rpow_one x]
  rw [← Real.rpow_sub hx0, ← Real.rpow_add hx0]
  apply Real.rpow_le_rpow_of_exponent_le hx
  have h := (c2_extended_normalized_margins hε hεν hν hL).2.1
  norm_num
  linarith

theorem c2_extended_secondary_monomial {x ν ε L : ℝ}
    (hx : 1 ≤ x) (hε : 0 < ε) (hεν : ε ≤ ν) (hν : ν ≤ 1 / 10 + ε / 10)
    (hL : L ≤ ε / 4) :
    x ^ L * (x ^ ν * (x ^ c2RExponent ν ε) ^ (3 / 4 : ℝ) *
      (x ^ c2SExponent ν ε) ^ (3 / 2 : ℝ) / Real.sqrt x) ≤
        x ^ (-(ε / 2)) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le,
    ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_sub hx0,
    ← Real.rpow_add hx0]
  apply Real.rpow_le_rpow_of_exponent_le hx
  have h := (c2_extended_normalized_margins hε hεν hν hL).2.2
  linarith

theorem c2_extended_factor_levels {x ν ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε)
    (hεν : ε ≤ ν) (hν : ν ≤ 1 / 10 + ε / 10) :
    let R := x ^ c2RExponent ν ε
    let S := x ^ c2SExponent ν ε
    1 ≤ R ∧ 1 ≤ S ∧ R * S = x ^ ((5 - 5 * ν) / 9 - ε) ∧
      max (R ^ 2 * S) ((x ^ ν) ^ (5 / 4 : ℝ) * R ^ (7 / 4 : ℝ) * S ^ 2) ≤
        x ^ (1 - 3 * ε / 2) := by
  dsimp only
  obtain ⟨hr, hs, hsum, hfirst, hsecond⟩ := c2_extended_exponent_bounds hε hεν hν
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  refine ⟨Real.one_le_rpow hx hr, Real.one_le_rpow hx hs, ?_, max_le ?_ ?_⟩
  · rw [← Real.rpow_add hxpos, hsum]
  · rw [← Real.rpow_mul_natCast hxpos.le, ← Real.rpow_add hxpos]
    apply Real.rpow_le_rpow_of_exponent_le hx
    nlinarith
  · rw [← Real.rpow_mul hxpos.le, ← Real.rpow_mul hxpos.le,
      ← Real.rpow_mul_natCast hxpos.le, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    apply Real.rpow_le_rpow_of_exponent_le hx
    nlinarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.SieveTheory.Selberg.Liu.LiuSelbergDenominatorHarmonic

private theorem wu112_wuSubtypeSumLiuSelbergDenominatorHarmonic {A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    (s : Set ℕ) (f : ℕ → A) : (∑' n : s, f n) = ∑' n : ℕ, s.indicator f n :=
  tsum_subtype s f


open scoped BigOperators

namespace MathlibNt.SieveTheory.LiuWeight

open Finset

open MathlibNt.SieveTheory.SingularSeries

theorem liuHarmonic_eq_harmonic (m : ℕ) :
    liuHarmonic m = (harmonic m : ℝ) := by
  rw [liuHarmonic, harmonic_eq_sum_Icc, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Rat.cast_inv, Rat.cast_natCast]

theorem log_add_one_le_liuHarmonic (m : ℕ) :
    Real.log (m + 1) ≤ liuHarmonic m := by
  rw [liuHarmonic_eq_harmonic]
  simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic m

theorem liuHarmonic_le_one_add_log (m : ℕ) :
    liuHarmonic m ≤ 1 + Real.log m := by
  rw [liuHarmonic_eq_harmonic]
  exact harmonic_le_one_add_log m

noncomputable def liuHarmonicResidual (x d : ℕ) : ℝ :=
  liuHarmonic (x / d) - (Real.log x - Real.log d)

theorem liuHarmonicResidual_nonneg_le_one
    {x d : ℕ} (hd : d ∈ Finset.Icc 1 x) :
    0 ≤ liuHarmonicResidual x d ∧ liuHarmonicResidual x d ≤ 1 := by
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hdx : d ≤ x := (Finset.mem_Icc.mp hd).2
  have hxpos : 0 < x := lt_of_lt_of_le hdpos hdx
  have hqpos : 0 < x / d := Nat.div_pos hdx hdpos
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hxpos
  have hqR : (0 : ℝ) < ((x / d : ℕ) : ℝ) := by exact_mod_cast hqpos
  have hyR : (0 : ℝ) < (x : ℝ) / (d : ℝ) := div_pos hxR hdR
  have hfloor_lt :
      (x : ℝ) / (d : ℝ) < ((x / d + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hdR]
    exact_mod_cast (by
      simpa [mul_comm] using Nat.lt_mul_div_succ x hdpos)
  have hfloor_le :
      ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hdR]
    exact_mod_cast Nat.div_mul_le_self x d
  have hlog_div :
      Real.log ((x : ℝ) / (d : ℝ)) = Real.log x - Real.log d :=
    Real.log_div (ne_of_gt hxR) (ne_of_gt hdR)
  have hlower :
      Real.log x - Real.log d ≤ liuHarmonic (x / d) := by
    rw [← hlog_div]
    refine le_trans
      (Real.strictMonoOn_log.monotoneOn hyR ?_ (le_of_lt hfloor_lt)) ?_
    · change (0 : ℝ) < ((x / d + 1 : ℕ) : ℝ)
      positivity
    · simpa only [Nat.cast_add, Nat.cast_one] using
        log_add_one_le_liuHarmonic (x / d)
  have hupper :
      liuHarmonic (x / d) ≤ 1 + (Real.log x - Real.log d) := by
    rw [← hlog_div]
    refine le_trans (liuHarmonic_le_one_add_log (x / d)) ?_
    simpa only [add_comm] using add_le_add_left
      (Real.strictMonoOn_log.monotoneOn hqR hyR hfloor_le) 1
  constructor <;> dsimp [liuHarmonicResidual] <;> linarith

noncomputable def liuSelbergCorrectionTail (N x : ℕ) : ℕ → ℝ :=
  {d : ℕ | x < d}.indicator (fun d => liuSelbergCorrection N d)

noncomputable def liuSelbergCorrectionAbsTail (N x : ℕ) : ℕ → ℝ :=
  {d : ℕ | x < d}.indicator (fun d => |liuSelbergCorrection N d|)

theorem summable_abs_liuSelbergCorrection_mul_log_nat
    {N : ℕ} (hNeven : Even N) (hN : 0 < N) :
    Summable (fun d : ℕ => |liuSelbergCorrection N d| * Real.log d) := by
  have hs := (summable_abs_liuSelbergCorrection_mul_log hNeven hN).sub
    ((summable_abs_liuSelbergCorrection hNeven hN).mul_left (Real.log 2))
  apply hs.congr
  intro d
  by_cases hd : d = 0
  · subst d
    simp
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by exact_mod_cast hd)]
  ring

theorem summable_liuSelbergCorrectionAbsTail
    {N x : ℕ} (hNeven : Even N) (hN : 0 < N) :
    Summable (liuSelbergCorrectionAbsTail N x) := by
  exact (summable_abs_liuSelbergCorrection hNeven hN).indicator _

theorem liuSelbergCorrection_sum_Icc_add_tail
    {N x : ℕ} (hNeven : Even N) (hN : 0 < N) :
    (∑ d ∈ Finset.Icc 1 x, liuSelbergCorrection N d) +
        ∑' d : ℕ, liuSelbergCorrectionTail N x d =
      ∑' d : ℕ, liuSelbergCorrection N d := by
  have hs : Summable (liuSelbergCorrection N) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using
      summable_abs_liuSelbergCorrection hNeven hN
  rw [← hs.sum_add_tsum_subtype_compl (Finset.Icc 1 x)]
  congr 1
  refine Eq.trans ?_
    (wu112_wuSubtypeSumLiuSelbergDenominatorHarmonic {d : ℕ | d ∉ Finset.Icc 1 x} (liuSelbergCorrection N)).symm
  apply tsum_congr
  intro d
  by_cases hd0 : d = 0
  · subst d
    simp [liuSelbergCorrectionTail, Set.indicator]
  have hdpos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  simp [liuSelbergCorrectionTail, Set.indicator, Finset.mem_Icc, hdpos, not_le]

theorem liuSelbergArithmetic_sum_Icc_eq_log_main_add_remainders
    {N x : ℕ} (hNeven : Even N) (hN : 0 < N) :
    (∑ n ∈ Finset.Icc 1 x, liuSelbergArithmetic N n) =
      Real.log x * (∑' d : ℕ, liuSelbergCorrection N d) -
        Real.log x * (∑' d : ℕ, liuSelbergCorrectionTail N x d) -
        (∑ d ∈ Finset.Icc 1 x,
          liuSelbergCorrection N d * Real.log d) +
        ∑ d ∈ Finset.Icc 1 x,
          liuSelbergCorrection N d * liuHarmonicResidual x d := by
  rw [liuSelbergArithmetic_sum_Icc]
  have hsplit := liuSelbergCorrection_sum_Icc_add_tail
    (x := x) hNeven hN
  calc
    (∑ d ∈ Finset.Icc 1 x,
        liuSelbergCorrection N d * liuHarmonic (x / d)) =
        ∑ d ∈ Finset.Icc 1 x,
          (liuSelbergCorrection N d * (Real.log x - Real.log d) +
            liuSelbergCorrection N d * liuHarmonicResidual x d) := by
              apply Finset.sum_congr rfl
              intro d hd
              simp only [liuHarmonicResidual]
              ring
    _ = Real.log x *
          (∑ d ∈ Finset.Icc 1 x, liuSelbergCorrection N d) -
        (∑ d ∈ Finset.Icc 1 x,
          liuSelbergCorrection N d * Real.log d) +
        ∑ d ∈ Finset.Icc 1 x,
          liuSelbergCorrection N d * liuHarmonicResidual x d := by
            simp_rw [mul_sub]
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.sum_mul]
            ring
    _ = Real.log x * (∑' d : ℕ, liuSelbergCorrection N d) -
        Real.log x * (∑' d : ℕ, liuSelbergCorrectionTail N x d) -
        (∑ d ∈ Finset.Icc 1 x,
          liuSelbergCorrection N d * Real.log d) +
        ∑ d ∈ Finset.Icc 1 x,
          liuSelbergCorrection N d * liuHarmonicResidual x d := by
            rw [← hsplit]
            ring

theorem abs_liuSelbergArithmetic_sum_Icc_sub_log_main_le
    {N x : ℕ} (hNeven : Even N) (hN : 0 < N) (_hx : 1 ≤ x) :
    |(∑ n ∈ Finset.Icc 1 x, liuSelbergArithmetic N n) -
        Real.log x / (2 * liuSingularSeries N)| ≤
      Real.log x * (∑' d : ℕ, liuSelbergCorrectionAbsTail N x d) +
        (∑' d : ℕ, |liuSelbergCorrection N d| * Real.log d) +
        ∑' d : ℕ, |liuSelbergCorrection N d| := by
  have hxlog : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have habstail := summable_liuSelbergCorrectionAbsTail
    (x := x) hNeven hN
  have habs := summable_abs_liuSelbergCorrection hNeven hN
  have hlog := summable_abs_liuSelbergCorrection_mul_log_nat hNeven hN
  have htail_norm :
      |∑' d : ℕ, liuSelbergCorrectionTail N x d| ≤
        ∑' d : ℕ, liuSelbergCorrectionAbsTail N x d := by
    have hnorm (d : ℕ) :
        ‖liuSelbergCorrectionTail N x d‖ = liuSelbergCorrectionAbsTail N x d := by
      by_cases hd : x < d <;>
        simp [liuSelbergCorrectionTail, liuSelbergCorrectionAbsTail,
          Set.indicator, hd, Real.norm_eq_abs]
    simpa only [hnorm, Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (habstail.congr fun d => (hnorm d).symm)
  have hmoment :
      |∑ d ∈ Finset.Icc 1 x,
          liuSelbergCorrection N d * Real.log d| ≤
        ∑' d : ℕ, |liuSelbergCorrection N d| * Real.log d := by
    calc
      |∑ d ∈ Finset.Icc 1 x,
          liuSelbergCorrection N d * Real.log d| ≤
          ∑ d ∈ Finset.Icc 1 x,
            |liuSelbergCorrection N d * Real.log d| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ d ∈ Finset.Icc 1 x,
          |liuSelbergCorrection N d| * Real.log d := by
            apply Finset.sum_congr rfl
            intro d hd
            rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg d)]
      _ ≤ ∑' d : ℕ, |liuSelbergCorrection N d| * Real.log d :=
        hlog.sum_le_tsum _ (fun d _ =>
          mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg d))
  have hresidual :
      |∑ d ∈ Finset.Icc 1 x,
          liuSelbergCorrection N d * liuHarmonicResidual x d| ≤
        ∑' d : ℕ, |liuSelbergCorrection N d| := by
    calc
      |∑ d ∈ Finset.Icc 1 x,
          liuSelbergCorrection N d * liuHarmonicResidual x d| ≤
          ∑ d ∈ Finset.Icc 1 x,
            |liuSelbergCorrection N d * liuHarmonicResidual x d| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 x, |liuSelbergCorrection N d| := by
        apply Finset.sum_le_sum
        intro d hd
        rw [abs_mul, abs_of_nonneg
          (liuHarmonicResidual_nonneg_le_one hd).1]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (liuHarmonicResidual_nonneg_le_one hd).2
      _ ≤ ∑' d : ℕ, |liuSelbergCorrection N d| :=
        habs.sum_le_tsum _ (fun d _ => abs_nonneg _)
  rw [liuSelbergArithmetic_sum_Icc_eq_log_main_add_remainders hNeven hN,
    tsum_liuSelbergCorrection hNeven hN]
  let A := -Real.log x * (∑' d : ℕ, liuSelbergCorrectionTail N x d)
  let B := -(∑ d ∈ Finset.Icc 1 x,
    liuSelbergCorrection N d * Real.log d)
  let C := ∑ d ∈ Finset.Icc 1 x,
    liuSelbergCorrection N d * liuHarmonicResidual x d
  have heq :
      Real.log x * (1 / (2 * liuSingularSeries N)) -
          Real.log x * (∑' d : ℕ, liuSelbergCorrectionTail N x d) -
          (∑ d ∈ Finset.Icc 1 x,
            liuSelbergCorrection N d * Real.log d) +
          (∑ d ∈ Finset.Icc 1 x,
            liuSelbergCorrection N d * liuHarmonicResidual x d) -
          Real.log x / (2 * liuSingularSeries N) =
        A + B + C := by
    dsimp [A, B, C]
    ring
  rw [heq]
  calc
    |A + B + C| ≤ |A| + |B| + |C| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le A B) le_rfl)
    _ ≤ Real.log x * (∑' d : ℕ, liuSelbergCorrectionAbsTail N x d) +
          (∑' d : ℕ, |liuSelbergCorrection N d| * Real.log d) +
          ∑' d : ℕ, |liuSelbergCorrection N d| := by
      dsimp [A, B, C]
      rw [abs_mul, abs_neg, abs_of_nonneg hxlog, abs_neg]
      gcongr

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: MathlibNt.SieveTheory.Selberg.Liu.LiuSelbergUniformEuler

private theorem wu152_wuSubtypeSumLiuSelbergUniformEuler {A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    (s : Set ℕ) (f : ℕ → A) : (∑' n : s, f n) = ∑' n : ℕ, s.indicator f n :=
  tsum_subtype s f


open scoped BigOperators

namespace MathlibNt.SieveTheory.LiuWeight

open Finset Filter

open MathlibNt.SieveTheory.SingularSeries

noncomputable def liuPrimeDivisorProduct (N : ℕ) : ℝ :=
  N.primeFactors.prod (fun p => 1 + ((p : ℝ)⁻¹))

noncomputable def liuUniversalAbsEulerFactor (p : Nat.Primes) : ℝ :=
  1 + liuSelbergAbsPrimeDeviation 2 p

noncomputable def liuUniversalAbsEuler : ℝ :=
  ∏' p : Nat.Primes, liuUniversalAbsEulerFactor p

noncomputable def liuUniversalAbsLogMoment : ℝ :=
  ∑' d : ℕ, |liuSelbergCorrection 2 d| * Real.log d

theorem summable_liuUniversalAbsEulerDeviation :
    Summable (liuSelbergAbsPrimeDeviation 2) :=
  summable_liuSelbergAbsPrimeDeviation (by norm_num) (by norm_num)

theorem liuSelbergAbsPrimeDeviation_two_nonneg (p : Nat.Primes) :
    0 ≤ liuSelbergAbsPrimeDeviation 2 p := by
  exact liuSelbergAbsPrimeDeviation_nonneg_core (by norm_num) p

theorem liuUniversalAbsEulerFactor_nonneg (p : Nat.Primes) :
    0 ≤ liuUniversalAbsEulerFactor p := by
  unfold liuUniversalAbsEulerFactor
  linarith [liuSelbergAbsPrimeDeviation_two_nonneg p]

theorem liuUniversalAbsEulerFactor_pos (p : Nat.Primes) :
    0 < liuUniversalAbsEulerFactor p := by
  unfold liuUniversalAbsEulerFactor
  linarith [liuSelbergAbsPrimeDeviation_two_nonneg p]

theorem multipliable_liuUniversalAbsEulerFactor :
    Multipliable liuUniversalAbsEulerFactor := by
  change Multipliable (fun p : Nat.Primes =>
    1 + liuSelbergAbsPrimeDeviation 2 p)
  exact Real.multipliable_one_add_of_summable
    summable_liuUniversalAbsEulerDeviation

theorem liuUniversalAbsEuler_nonneg : 0 ≤ liuUniversalAbsEuler := by
  unfold liuUniversalAbsEuler
  apply ge_of_tendsto multipliable_liuUniversalAbsEulerFactor.hasProd
  filter_upwards [] with s
  exact Finset.prod_nonneg fun p _ => liuUniversalAbsEulerFactor_nonneg p

theorem liuUniversalAbsEuler_ne_zero : liuUniversalAbsEuler ≠ 0 := by
  unfold liuUniversalAbsEuler liuUniversalAbsEulerFactor
  apply tprod_one_add_ne_zero_of_summable
  · intro p
    exact ne_of_gt (liuUniversalAbsEulerFactor_pos p)
  · apply summable_liuUniversalAbsEulerDeviation.congr
    intro p
    rw [Real.norm_eq_abs,
      abs_of_nonneg (liuSelbergAbsPrimeDeviation_two_nonneg p)]

theorem liuUniversalAbsEuler_pos : 0 < liuUniversalAbsEuler :=
  lt_of_le_of_ne liuUniversalAbsEuler_nonneg liuUniversalAbsEuler_ne_zero.symm

noncomputable def liuAbsoluteEulerFactor (N : ℕ) (p : Nat.Primes) : ℝ :=
  1 + liuSelbergAbsPrimeDeviation N p

noncomputable def liuPrimeDivisorKernel (N : ℕ) (p : Nat.Primes) : ℝ :=
  if (p : ℕ) ∣ N then 1 + ((p : ℝ)⁻¹) else 1

theorem liuSelbergAbsPrimeDeviation_nonneg
    {N : ℕ} (_hNeven : Even N) (p : Nat.Primes) :
    0 ≤ liuSelbergAbsPrimeDeviation N p := by
  exact liuSelbergAbsPrimeDeviation_nonneg_core _hNeven p

theorem liuAbsoluteEulerFactor_one_le
    {N : ℕ} (hNeven : Even N) (p : Nat.Primes) :
    1 ≤ liuAbsoluteEulerFactor N p := by
  unfold liuAbsoluteEulerFactor
  linarith [liuSelbergAbsPrimeDeviation_nonneg hNeven p]

theorem multipliable_liuAbsoluteEulerFactor
    {N : ℕ} (hNeven : Even N) (hN : 0 < N) :
    Multipliable (liuAbsoluteEulerFactor N) := by
  change Multipliable (fun p : Nat.Primes =>
    1 + liuSelbergAbsPrimeDeviation N p)
  exact Real.multipliable_one_add_of_summable
    (summable_liuSelbergAbsPrimeDeviation hNeven hN)

theorem liuAbsoluteEulerFactor_le_universal_mul_kernel
    {N : ℕ} (hNeven : Even N) (p : Nat.Primes) :
    liuAbsoluteEulerFactor N p ≤
      liuUniversalAbsEulerFactor p * liuPrimeDivisorKernel N p := by
  by_cases hpd : (p : ℕ) ∣ N
  · have hlocal : liuAbsoluteEulerFactor N p = 1 + ((p : ℝ)⁻¹) := by
      unfold liuAbsoluteEulerFactor liuSelbergAbsPrimeDeviation
      rw [tsum_abs_liuSelbergCorrection_prime_pow hNeven p.2, ite_eq_left hpd]
      ring
    rw [hlocal, liuPrimeDivisorKernel, ite_eq_left hpd]
    calc
      1 + ((p : ℝ)⁻¹) = 1 * (1 + ((p : ℝ)⁻¹)) := by ring
      _ ≤ liuUniversalAbsEulerFactor p * (1 + ((p : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_right
          (liuAbsoluteEulerFactor_one_le (N := 2) (by norm_num) p)
          (by positivity)
  · have hp2 : ¬(p : ℕ) ∣ 2 := by
      intro hp2
      rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with hpone | hptwo
      · exact p.2.ne_one hpone
      · apply hpd
        rw [hptwo]
        exact hNeven.two_dvd
    have hlocal : liuAbsoluteEulerFactor N p = liuUniversalAbsEulerFactor p := by
      unfold liuAbsoluteEulerFactor liuUniversalAbsEulerFactor
        liuSelbergAbsPrimeDeviation
      rw [tsum_abs_liuSelbergCorrection_prime_pow hNeven p.2, ite_eq_right hpd,
        tsum_abs_liuSelbergCorrection_prime_pow (N := 2) (by norm_num) p.2,
        ite_eq_right hp2]
    rw [hlocal, liuPrimeDivisorKernel, ite_eq_right hpd, mul_one]

theorem hasProd_liuPrimeDivisorKernel
    {N : ℕ} (hN : 0 < N) :
    HasProd (liuPrimeDivisorKernel N) (liuPrimeDivisorProduct N) := by
  classical
  let e : N.primeFactors ↪ Nat.Primes :=
    ⟨fun p => ⟨p, (Nat.mem_primeFactors.mp p.2).1⟩, by
      intro a b hab
      apply Subtype.ext
      exact congrArg (fun q : Nat.Primes => (q : ℕ)) hab⟩
  let S : Finset Nat.Primes := N.primeFactors.attach.map e
  have houtside (p : Nat.Primes) (hp : p ∉ S) :
      liuPrimeDivisorKernel N p = 1 := by
    rw [liuPrimeDivisorKernel]
    apply ite_eq_right
    intro hpd
    have hpF : (p : ℕ) ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨p.2, hpd, hN.ne'⟩
    apply hp
    dsimp only [S]
    apply Finset.mem_map.mpr
    refine ⟨⟨(p : ℕ), hpF⟩, by simp, ?_⟩
    apply Subtype.ext
    rfl
  have hprod : (∏ p ∈ S, liuPrimeDivisorKernel N p) =
      liuPrimeDivisorProduct N := by
    unfold liuPrimeDivisorProduct
    dsimp only [S]
    rw [Finset.prod_map]
    refine Finset.prod_bij (fun p _ => (p : ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      exact p.2
    · intro a ha b hb hab
      exact Subtype.ext hab
    · intro p hp
      exact ⟨⟨p, hp⟩, by simp, rfl⟩
    · intro p hp
      have hpd : ((e p : Nat.Primes) : ℕ) ∣ N := by
        change (p : ℕ) ∣ N
        exact (Nat.mem_primeFactors.mp p.2).2.1
      rw [liuPrimeDivisorKernel, ite_eq_left hpd]
      rfl
  rw [← hprod]
  exact hasProd_prod_of_ne_finset_one houtside

theorem tprod_universal_mul_liuPrimeDivisorKernel
    {N : ℕ} (hN : 0 < N) :
    (∏' p : Nat.Primes,
      liuUniversalAbsEulerFactor p * liuPrimeDivisorKernel N p) =
      liuUniversalAbsEuler * liuPrimeDivisorProduct N := by
  have h := multipliable_liuUniversalAbsEulerFactor.hasProd.mul
    (hasProd_liuPrimeDivisorKernel hN)
  simpa only [liuUniversalAbsEuler] using h.tprod_eq

theorem tprod_liuAbsoluteEulerFactor_le_uniform
    {N : ℕ} (hNeven : Even N) (hN : 0 < N) :
    (∏' p : Nat.Primes, liuAbsoluteEulerFactor N p) ≤
      liuUniversalAbsEuler * liuPrimeDivisorProduct N := by
  let h : Nat.Primes → ℝ :=
    fun p => liuUniversalAbsEulerFactor p * liuPrimeDivisorKernel N p
  have hmult : Multipliable h := by
    simpa only [h] using multipliable_liuUniversalAbsEulerFactor.mul
      (hasProd_liuPrimeDivisorKernel hN).multipliable
  have hone (p : Nat.Primes) : 1 ≤ h p := by
    dsimp only [h]
    rw [liuPrimeDivisorKernel]
    have ha : 1 ≤ liuUniversalAbsEulerFactor p :=
      liuAbsoluteEulerFactor_one_le (N := 2) (by norm_num) p
    split_ifs with hp
    · have hb : 1 ≤ 1 + ((p : ℝ)⁻¹) := by
        have hpR : 0 ≤ (p : ℝ) := by positivity
        exact le_add_of_nonneg_right (inv_nonneg.mpr hpR)
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    · nlinarith
  apply (multipliable_liuAbsoluteEulerFactor hNeven hN).tprod_le_of_prod_le
  intro s
  calc
    ∏ p ∈ s, liuAbsoluteEulerFactor N p ≤ ∏ p ∈ s, h p :=
      Finset.prod_le_prod₀
        (fun p _ => by linarith [liuAbsoluteEulerFactor_one_le hNeven p])
        (fun p _ => liuAbsoluteEulerFactor_le_universal_mul_kernel hNeven p)
    _ ≤ ∏' p : Nat.Primes, h p :=
      ge_of_tendsto hmult.hasProd (Filter.eventually_atTop.mpr
        ⟨s, fun t hst =>
          Finset.prod_le_prod_of_subset_of_one_le₀ hst
            (fun p _ => by linarith [hone p])
            (fun p _ _ => hone p)⟩)
    _ = liuUniversalAbsEuler * liuPrimeDivisorProduct N := by
      exact tprod_universal_mul_liuPrimeDivisorKernel hN

theorem tsum_abs_liuSelbergCorrection_le_tprod_liuAbsoluteEulerFactor
    {N : ℕ} (hNeven : Even N) (hN : 0 < N) :
    (∑' d : ℕ, |liuSelbergCorrection N d|) ≤
      ∏' p : Nat.Primes, liuAbsoluteEulerFactor N p := by
  classical
  let f : ℕ → ℝ := fun d => |liuSelbergCorrection N d|
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := by simp [f, liuSelbergCorrection_one]
  have hfmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := by
    intro m n hmn
    simp only [f, (liuSelbergCorrection_isMultiplicative N).map_mul_of_coprime hmn,
      abs_mul]
  have hlocal : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => f (p ^ e)) := by
    intro p hp
    exact summable_abs_liuSelbergCorrection_prime_pow N hp
  have hmult := multipliable_liuAbsoluteEulerFactor hNeven hN
  have hrange (z : ℕ) :
      (∑ n ∈ Finset.range z, f n) ≤
        ∏' p : Nat.Primes, liuAbsoluteEulerFactor N p := by
    have hsmooth :=
      EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
        hf1 hfmul (by
          intro p hp
          apply (hlocal hp).congr
          intro e
          simp [f]) z
    have hsind : Summable (z.smoothNumbers.indicator f) :=
      summable_subtype_iff_indicator.mp (by
        change Summable (fun m : z.smoothNumbers => f m)
        simpa [f] using hsmooth.1)
    calc
      ∑ n ∈ Finset.range z, f n =
          ∑ n ∈ Finset.range z, z.smoothNumbers.indicator f n := by
            apply Finset.sum_congr rfl
            intro n hn
            by_cases hn0 : n = 0
            · subst n
              simp [f, Set.indicator]
            · rw [Set.indicator_of_mem
                (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hn0)
                  (Finset.mem_range.mp hn))]
      _ ≤ ∑' n : ℕ, z.smoothNumbers.indicator f n :=
        hsind.sum_le_tsum _ (fun n _ => by
          by_cases hn : n ∈ z.smoothNumbers <;> simp [Set.indicator, hn, f])
      _ = ∑' n : z.smoothNumbers, f n := (wu152_wuSubtypeSumLiuSelbergUniformEuler _ _).symm
      _ = ∏ p ∈ z.primesBelow, ∑' e : ℕ, f (p ^ e) := hsmooth.2.tsum_eq
      _ ≤ ∏' p : Nat.Primes, liuAbsoluteEulerFactor N p := by
        let e : z.primesBelow ↪ Nat.Primes :=
          ⟨fun p => ⟨p.1, Nat.prime_of_mem_primesBelow p.2⟩, by
            intro a b hab
            apply Subtype.ext
            exact congrArg (fun q : Nat.Primes => (q : ℕ)) hab⟩
        let S : Finset Nat.Primes := z.primesBelow.attach.map e
        have hprod :
            (∏ p ∈ z.primesBelow, ∑' k : ℕ, f (p ^ k)) =
              ∏ p ∈ S, liuAbsoluteEulerFactor N p := by
          refine Finset.prod_bij (fun p hp => e ⟨p, hp⟩) ?_ ?_ ?_ ?_
          · intro p hp
            simp [S]
          · intro a ha b hb hab
            exact congrArg (fun q : Nat.Primes => (q : ℕ)) hab
          · intro p hp
            dsimp only [S] at hp
            obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
            exact ⟨q.1, q.2, rfl⟩
          · intro p hp
            unfold liuAbsoluteEulerFactor liuSelbergAbsPrimeDeviation
            change (∑' k : ℕ, |liuSelbergCorrection N (p ^ k)|) =
              1 + ((∑' k : ℕ, |liuSelbergCorrection N (p ^ k)|) - 1)
            ring
        rw [hprod]
        exact ge_of_tendsto hmult.hasProd (Filter.eventually_atTop.mpr
          ⟨S, fun T hST =>
            Finset.prod_le_prod_of_subset_of_one_le₀ hST
              (fun p _ => by
                linarith [liuAbsoluteEulerFactor_one_le hNeven p])
              (fun p _ _ => liuAbsoluteEulerFactor_one_le hNeven p)⟩)
  apply le_of_tendsto
    (summable_abs_liuSelbergCorrection hNeven hN).tendsto_sum_tsum_nat
  filter_upwards [] with z
  exact hrange z

theorem tsum_abs_liuSelbergCorrection_le_uniform
    {N : ℕ} (hNeven : Even N) (hN : 0 < N) :
    (∑' d : ℕ, |liuSelbergCorrection N d|) ≤
      liuUniversalAbsEuler * liuPrimeDivisorProduct N :=
  le_trans
    (tsum_abs_liuSelbergCorrection_le_tprod_liuAbsoluteEulerFactor hNeven hN)
    (tprod_liuAbsoluteEulerFactor_le_uniform hNeven hN)

theorem summable_liuUniversalAbsLogMoment :
    Summable (fun d : ℕ => |liuSelbergCorrection 2 d| * Real.log d) :=
  summable_abs_liuSelbergCorrection_mul_log_nat (by norm_num) (by norm_num)

theorem liuUniversalAbsLogMoment_nonneg : 0 ≤ liuUniversalAbsLogMoment := by
  unfold liuUniversalAbsLogMoment
  apply tsum_nonneg
  intro d
  exact mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg d)

noncomputable def liuUniversalAbsLogRatio : ℝ :=
  liuUniversalAbsLogMoment / liuUniversalAbsEuler

theorem liuUniversalAbsLogRatio_nonneg : 0 ≤ liuUniversalAbsLogRatio :=
  div_nonneg liuUniversalAbsLogMoment_nonneg liuUniversalAbsEuler_nonneg

theorem liuPrimeDivisorProduct_pos (N : ℕ) :
    0 < liuPrimeDivisorProduct N := by
  unfold liuPrimeDivisorProduct
  apply Finset.prod_pos
  intro p hp
  have hpR : 0 ≤ (p : ℝ) := by positivity
  positivity

theorem one_add_liuBaseDeviation_le_one (p : ℕ) :
    1 + liuBaseDeviation p ≤ 1 := by
  exact MathlibNt.SieveTheory.SingularSeries.one_add_liuBaseDeviation_le_one p

theorem liuUniversalProduct_le_one : liuUniversalProduct ≤ 1 := by
  unfold liuUniversalProduct
  apply Multipliable.tprod_le_of_prod_le multipliable_one_add_liuBaseDeviation
  intro s
  calc
    ∏ p ∈ s, (1 + liuBaseDeviation p) ≤ ∏ _p ∈ s, (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun p _ => (one_add_liuBaseDeviation_pos p).le)
        (fun p _ => one_add_liuBaseDeviation_le_one p)
    _ = 1 := by simp

theorem liuCorrectionFactor_le_primeCube {p : ℕ} (hp : 2 < p) :
    liuCorrectionFactor p ≤ (1 + ((p : ℝ)⁻¹)) ^ 3 := by
  unfold liuCorrectionFactor
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Nat.zero_lt_of_lt hp)
  have hpR2 : (0 : ℝ) < (p : ℝ) - 2 := by
    exact sub_pos.mpr (by exact_mod_cast hp)
  have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR
  rw [show (1 + ((p : ℝ)⁻¹)) ^ 3 =
      ((p : ℝ) + 1) ^ 3 / (p : ℝ) ^ 3 by
        field_simp [hpne]]
  rw [div_le_div_iff₀ hpR2 (pow_pos hpR 3)]
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (Nat.succ_le_iff.mpr hp)
  have hpos : 0 ≤ ((p : ℝ) - 3) * (2 * (p : ℝ) ^ 2 + 3 * (p : ℝ) + 4) :=
    mul_nonneg (sub_nonneg.mpr hp3) (by nlinarith [sq_nonneg (p : ℝ)])
  nlinarith

theorem liuCorrection_le_liuPrimeDivisorProduct_cube (N : ℕ) :
    liuCorrection N ≤ (liuPrimeDivisorProduct N) ^ 3 := by
  classical
  unfold liuCorrection
  calc
    (N.primeFactors.filter fun p => 2 < p).prod liuCorrectionFactor ≤
        (N.primeFactors.filter fun p => 2 < p).prod
          (fun p => (1 + ((p : ℝ)⁻¹)) ^ 3) :=
      Finset.prod_le_prod₀
        (fun p hp => (liuCorrectionFactor_pos (Finset.mem_filter.mp hp).2).le)
        (fun p hp => liuCorrectionFactor_le_primeCube
          (Finset.mem_filter.mp hp).2)
    _ ≤ N.primeFactors.prod (fun p => (1 + ((p : ℝ)⁻¹)) ^ 3) :=
      Finset.prod_le_prod_of_subset_of_one_le₀
        (by intro p hp; exact (Finset.mem_filter.mp hp).1)
        (fun p hp => by
          have hpR : 0 ≤ (p : ℝ) := by positivity
          have hinv : 0 ≤ ((p : ℝ)⁻¹) := inv_nonneg.mpr hpR
          positivity)
        (fun p hp hpn => by
          have hpR : 0 ≤ (p : ℝ) := by positivity
          have hinv : 0 ≤ ((p : ℝ)⁻¹) := inv_nonneg.mpr hpR
          exact one_le_pow₀ (by linarith))
    _ = (liuPrimeDivisorProduct N) ^ 3 := by
      rw [Finset.prod_pow]
      rfl

theorem liuSingularSeries_le_liuPrimeDivisorProduct_cube (N : ℕ) :
    liuSingularSeries N ≤ (liuPrimeDivisorProduct N) ^ 3 := by
  rw [liuSingularSeries]
  calc
    liuCorrection N * liuUniversalProduct ≤ liuCorrection N * 1 :=
      mul_le_mul_of_nonneg_left liuUniversalProduct_le_one (liuCorrection_pos N).le
    _ = liuCorrection N := mul_one _
    _ ≤ (liuPrimeDivisorProduct N) ^ 3 :=
      liuCorrection_le_liuPrimeDivisorProduct_cube N

noncomputable def liuPrimeDivisorLogSum (N : ℕ) : ℝ :=
  ∑ p ∈ N.primeFactors, Real.log p / p

noncomputable def liuSquarefreeDivisorKernel (N d : ℕ) : ℝ :=
  if d ∈ N.divisors ∧ Squarefree d then (d : ℝ)⁻¹ else 0

private noncomputable def wu152_liuPrimeDivisorRadical (N : ℕ) : ℕ :=
  ∏ p ∈ N.primeFactors, p

private theorem wu152_liuPrimeDivisorRadical_ne_zero (N : ℕ) :
    wu152_liuPrimeDivisorRadical N ≠ 0 := by
  unfold wu152_liuPrimeDivisorRadical
  exact Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).ne_zero

private theorem wu152_liuPrimeDivisorRadical_squarefree (N : ℕ) :
    Squarefree (wu152_liuPrimeDivisorRadical N) := by
  unfold wu152_liuPrimeDivisorRadical
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).squarefree)
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hpq

private theorem wu152_liuSquarefreeDivisorKernel_support {N : ℕ} (hN : 0 < N) (d : ℕ) :
    (d ∈ N.divisors ∧ Squarefree d) ↔
      d ∈ (wu152_liuPrimeDivisorRadical N).divisors := by
  have hR0 := wu152_liuPrimeDivisorRadical_ne_zero N
  constructor
  · rintro ⟨hd, hdsq⟩
    rw [Nat.mem_divisors] at hd ⊢
    refine ⟨?_, hR0⟩
    rw [← Nat.prod_primeFactors_of_squarefree hdsq]
    apply (Nat.prod_primeFactors_dvd_iff hR0).mpr
    rw [show (wu152_liuPrimeDivisorRadical N).primeFactors = N.primeFactors by
      unfold wu152_liuPrimeDivisorRadical
      exact Nat.primeFactors_prod_primeFactors N]
    exact Nat.primeFactors_mono hd.1 hN.ne'
  · intro hd
    rw [Nat.mem_divisors] at hd
    refine
      ⟨Nat.mem_divisors.mpr
          ⟨hd.1.trans (Nat.prod_primeFactors_dvd N), hN.ne'⟩,
        (wu152_liuPrimeDivisorRadical_squarefree N).squarefree_of_dvd hd.1⟩

private theorem wu152_liuSquarefreeDivisorKernel_eq {N : ℕ} (hN : 0 < N) (d : ℕ) :
    liuSquarefreeDivisorKernel N d =
      if d ∈ (wu152_liuPrimeDivisorRadical N).divisors then (d : ℝ)⁻¹ else 0 := by
  unfold liuSquarefreeDivisorKernel
  by_cases hd : d ∈ (wu152_liuPrimeDivisorRadical N).divisors
  · rw [ite_eq_left hd, ite_eq_left ((wu152_liuSquarefreeDivisorKernel_support hN d).mpr hd)]
  · rw [ite_eq_right hd, ite_eq_right (mt (wu152_liuSquarefreeDivisorKernel_support hN d).mp hd)]

theorem summable_liuSquarefreeDivisorKernel {N : ℕ} (hN : 0 < N) :
    Summable (liuSquarefreeDivisorKernel N) := by
  apply summable_of_ne_finset_zero
    (s := (wu152_liuPrimeDivisorRadical N).divisors)
  intro d hd
  rw [wu152_liuSquarefreeDivisorKernel_eq hN, ite_eq_right hd]

theorem summable_liuSquarefreeDivisorKernel_mul_log {N : ℕ} (hN : 0 < N) :
    Summable (fun d : ℕ => liuSquarefreeDivisorKernel N d * Real.log d) := by
  apply summable_of_ne_finset_zero
    (s := (wu152_liuPrimeDivisorRadical N).divisors)
  intro d hd
  rw [wu152_liuSquarefreeDivisorKernel_eq hN, ite_eq_right hd, zero_mul]

theorem tsum_liuSquarefreeDivisorKernel {N : ℕ} (hN : 0 < N) :
    (∑' d : ℕ, liuSquarefreeDivisorKernel N d) =
      liuPrimeDivisorProduct N := by
  have hEuler :=
    liuReciprocal_isMultiplicative.prodPrimeFactors_one_add_of_squarefree
      (wu152_liuPrimeDivisorRadical_squarefree N)
  rw [tsum_eq_sum (s := (wu152_liuPrimeDivisorRadical N).divisors)]
  · calc
      ∑ d ∈ (wu152_liuPrimeDivisorRadical N).divisors,
          liuSquarefreeDivisorKernel N d =
          ∑ d ∈ (wu152_liuPrimeDivisorRadical N).divisors, liuReciprocal d := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [wu152_liuSquarefreeDivisorKernel_eq hN, ite_eq_left hd]
        simp [liuReciprocal, (Nat.pos_of_mem_divisors hd).ne']
      _ = ∏ p ∈ (wu152_liuPrimeDivisorRadical N).primeFactors,
          (1 + liuReciprocal p) := hEuler.symm
      _ = liuPrimeDivisorProduct N := by
        unfold liuPrimeDivisorProduct
        rw [show (wu152_liuPrimeDivisorRadical N).primeFactors = N.primeFactors by
          unfold wu152_liuPrimeDivisorRadical
          exact Nat.primeFactors_prod_primeFactors N]
        apply Finset.prod_congr rfl
        intro p hp
        simp [liuReciprocal, (Nat.prime_of_mem_primeFactors hp).ne_zero]
  · intro d hd
    rw [wu152_liuSquarefreeDivisorKernel_eq hN, ite_eq_right hd]

theorem liuSquarefreeDivisorKernel_nonneg (N d : ℕ) :
    0 ≤ liuSquarefreeDivisorKernel N d := by
  unfold liuSquarefreeDivisorKernel
  split_ifs
  · positivity
  · exact le_rfl

theorem tsum_liuSquarefreeDivisorKernel_mul_log_le
    {N : ℕ} (hN : 0 < N) :
    (∑' d : ℕ, liuSquarefreeDivisorKernel N d * Real.log d) ≤
      liuPrimeDivisorProduct N * liuPrimeDivisorLogSum N := by
  classical
  let R := wu152_liuPrimeDivisorRadical N
  have hR0 : R ≠ 0 := wu152_liuPrimeDivisorRadical_ne_zero N
  have hRsq : Squarefree R := wu152_liuPrimeDivisorRadical_squarefree N
  have hRpf : R.primeFactors = N.primeFactors := by
    dsimp only [R]
    unfold wu152_liuPrimeDivisorRadical
    exact Nat.primeFactors_prod_primeFactors N
  rw [tsum_eq_sum (s := R.divisors)]
  · calc
      ∑ d ∈ R.divisors, liuSquarefreeDivisorKernel N d * Real.log d =
          ∑ d ∈ R.divisors, ∑ p ∈ R.primeFactors,
            if p ∣ d then
              (Real.log p / p) * liuSquarefreeDivisorKernel N (d / p)
            else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
        have hdsq : Squarefree d := hRsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
        have hdR := Nat.dvd_of_mem_divisors hd
        have hpfsub : d.primeFactors ⊆ R.primeFactors :=
          Nat.primeFactors_mono hdR hR0
        rw [wu152_liuSquarefreeDivisorKernel_eq hN, ite_eq_left hd]
        rw [Real.log_nat_eq_sum_factorization]
        rw [Finsupp.sum, Nat.support_factorization, Finset.mul_sum]
        calc
          ∑ p ∈ d.primeFactors,
              (d : ℝ)⁻¹ * ((d.factorization p : ℝ) * Real.log p) =
              ∑ p ∈ d.primeFactors, (Real.log p / p) *
                liuSquarefreeDivisorKernel N (d / p) := by
            apply Finset.sum_congr rfl
            intro p hp
            have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
            have hpd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
            have hpdR : d / p ∣ R :=
              (Nat.div_dvd_of_dvd hpd).trans hdR
            have hdpmem : d / p ∈ R.divisors :=
              Nat.mem_divisors.mpr ⟨hpdR, hR0⟩
            rw [wu152_liuSquarefreeDivisorKernel_eq hN, ite_eq_left hdpmem]
            have hfac : d.factorization p = 1 :=
              Nat.factorization_eq_one_of_squarefree hdsq hpprime hpd
            rw [hfac, Nat.cast_one, one_mul]
            have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpprime.ne_zero
            have hdp0 : ((d / p : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.div_pos
                (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) hpd) hpprime.pos).ne'
            have hdpcast : (d : ℝ) = (p : ℝ) * (d / p : ℕ) := by
              exact_mod_cast (Nat.mul_div_cancel' hpd).symm
            rw [hdpcast]
            field_simp [hp0, hdp0]
          _ = ∑ p ∈ R.primeFactors,
              if p ∣ d then (Real.log p / p) *
                liuSquarefreeDivisorKernel N (d / p) else 0 := by
            calc
              ∑ p ∈ d.primeFactors, (Real.log p / p) *
                    liuSquarefreeDivisorKernel N (d / p) =
                  ∑ p ∈ d.primeFactors, if p ∣ d then (Real.log p / p) *
                    liuSquarefreeDivisorKernel N (d / p) else 0 := by
                apply Finset.sum_congr rfl
                intro p hp
                rw [ite_eq_left (Nat.dvd_of_mem_primeFactors hp)]
              _ = _ := Finset.sum_subset hpfsub (by
                intro p hpR hp
                rw [ite_eq_right]
                intro hpd
                exact hp (Nat.mem_primeFactors.mpr
                  ⟨Nat.prime_of_mem_primeFactors hpR, hpd, hd0⟩))
      _ ≤ ∑ p ∈ N.primeFactors, (Real.log p / p) *
          ∑' e : ℕ, liuSquarefreeDivisorKernel N e := by
        rw [Finset.sum_comm]
        rw [← hRpf]
        apply Finset.sum_le_sum
        intro p hp
        have hpprime := Nat.prime_of_mem_primeFactors hp
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left
        · let A := R.divisors.filter (fun d => p ∣ d)
          have hinj : Set.InjOn (fun d : ℕ => d / p) ↑A := by
            intro a ha b hb hab
            have hpa : p ∣ a := (Finset.mem_filter.mp ha).2
            have hpb : p ∣ b := (Finset.mem_filter.mp hb).2
            calc
              a = p * (a / p) := (Nat.mul_div_cancel' hpa).symm
              _ = p * (b / p) := congrArg (fun e => p * e) hab
              _ = b := Nat.mul_div_cancel' hpb
          rw [← Finset.sum_image hinj]
          exact (summable_liuSquarefreeDivisorKernel hN).sum_le_tsum _
            (fun e _ => liuSquarefreeDivisorKernel_nonneg N e)
        · exact div_nonneg (Real.log_natCast_nonneg p) (by positivity)
      _ = liuPrimeDivisorProduct N * liuPrimeDivisorLogSum N := by
        rw [tsum_liuSquarefreeDivisorKernel hN]
        unfold liuPrimeDivisorLogSum
        rw [← Finset.sum_mul]
        ring
  · intro d hd
    rw [wu152_liuSquarefreeDivisorKernel_eq hN, ite_eq_right hd, zero_mul]

noncomputable def liuSelbergCorrectionAbsFunction (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => |liuSelbergCorrection N n|, by simp⟩

@[simp]
theorem liuSelbergCorrectionAbsFunction_apply (N n : ℕ) :
    liuSelbergCorrectionAbsFunction N n = |liuSelbergCorrection N n| := rfl

theorem liuSelbergCorrectionAbsFunction_isMultiplicative (N : ℕ) :
    (liuSelbergCorrectionAbsFunction N).IsMultiplicative := by
  refine ⟨by simp [liuSelbergCorrectionAbsFunction, liuSelbergCorrection_one], ?_⟩
  intro m n hmn
  simp [liuSelbergCorrectionAbsFunction,
    (liuSelbergCorrection_isMultiplicative N).map_mul_of_coprime hmn, abs_mul]

theorem tsum_abs_liuSelbergCorrection_two_eq_liuUniversalAbsEuler :
    (∑' d : ℕ, |liuSelbergCorrection 2 d|) = liuUniversalAbsEuler := by
  have hsum : Summable (fun d : ℕ =>
      ‖liuSelbergCorrectionAbsFunction 2 d‖) := by
    simpa [liuSelbergCorrectionAbsFunction_apply] using
      (summable_abs_liuSelbergCorrection (N := 2) (by norm_num) (by norm_num)).norm
  have hEuler :=
    (liuSelbergCorrectionAbsFunction_isMultiplicative 2).eulerProduct_tprod hsum
  change (∑' d : ℕ, liuSelbergCorrectionAbsFunction 2 d) =
    liuUniversalAbsEuler
  rw [← hEuler]
  unfold liuUniversalAbsEuler liuUniversalAbsEulerFactor
    liuSelbergAbsPrimeDeviation
  apply tprod_congr
  intro p
  simp only [liuSelbergCorrectionAbsFunction_apply]
  ring

noncomputable def liuSquarefreeDivisorKernelFunction (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨liuSquarefreeDivisorKernel N, by simp [liuSquarefreeDivisorKernel]⟩

@[simp]
theorem liuSquarefreeDivisorKernelFunction_apply (N n : ℕ) :
    liuSquarefreeDivisorKernelFunction N n = liuSquarefreeDivisorKernel N n := rfl

theorem liuSquarefreeDivisorKernelFunction_isMultiplicative
    {N : ℕ} (hN : 0 < N) :
    (liuSquarefreeDivisorKernelFunction N).IsMultiplicative := by
  classical
  refine ⟨by simp [liuSquarefreeDivisorKernelFunction, liuSquarefreeDivisorKernel,
    Nat.one_mem_divisors.mpr hN.ne'], ?_⟩
  intro m n hmn
  simp only [liuSquarefreeDivisorKernelFunction_apply]
  unfold liuSquarefreeDivisorKernel
  have hdiv : m * n ∣ N ↔ m ∣ N ∧ n ∣ N := by
    constructor
    · intro h
      exact ⟨(dvd_mul_right m n).trans h, (dvd_mul_left n m).trans h⟩
    · rintro ⟨hm, hn⟩
      exact (Nat.coprime_iff_isRelPrime.mp hmn).mul_dvd hm hn
  have hmem : m * n ∈ N.divisors ↔ m ∈ N.divisors ∧ n ∈ N.divisors := by
    simp only [Nat.mem_divisors, hdiv]
    tauto
  have hsq := Nat.squarefree_mul hmn
  by_cases hm : m ∈ N.divisors ∧ Squarefree m <;>
    by_cases hn : n ∈ N.divisors ∧ Squarefree n
  · rw [ite_eq_left ⟨hmem.mpr ⟨hm.1, hn.1⟩, hsq.mpr ⟨hm.2, hn.2⟩⟩,
      ite_eq_left hm, ite_eq_left hn,
      Nat.cast_mul, mul_inv]
  · rw [ite_eq_right, ite_eq_left hm, ite_eq_right hn, mul_zero]
    intro h
    exact hn ⟨(hmem.mp h.1).2, (hsq.mp h.2).2⟩
  · rw [ite_eq_right, ite_eq_right hm, ite_eq_left hn, zero_mul]
    intro h
    exact hm ⟨(hmem.mp h.1).1, (hsq.mp h.2).1⟩
  · rw [ite_eq_right, ite_eq_right hm, ite_eq_right hn, zero_mul]
    intro h
    exact hm ⟨(hmem.mp h.1).1, (hsq.mp h.2).1⟩

noncomputable def liuSelbergAbsKernelConvolution (N : ℕ) : ArithmeticFunction ℝ :=
  liuSelbergCorrectionAbsFunction 2 * liuSquarefreeDivisorKernelFunction N

theorem liuSelbergAbsKernelConvolution_isMultiplicative
    {N : ℕ} (hN : 0 < N) :
    (liuSelbergAbsKernelConvolution N).IsMultiplicative :=
  (liuSelbergCorrectionAbsFunction_isMultiplicative 2).mul
    (liuSquarefreeDivisorKernelFunction_isMultiplicative hN)

theorem liuSelbergAbsKernelConvolution_nonneg (N n : ℕ) :
    0 ≤ liuSelbergAbsKernelConvolution N n := by
  rw [liuSelbergAbsKernelConvolution, ArithmeticFunction.mul_apply]
  apply Finset.sum_nonneg
  intro d hd
  exact mul_nonneg (abs_nonneg _)
    (liuSquarefreeDivisorKernel_nonneg N _)

theorem liuSelbergCorrectionAbsFunction_two_le_convolution
    {N n : ℕ} (hN : 0 < N) :
    liuSelbergCorrectionAbsFunction 2 n ≤ liuSelbergAbsKernelConvolution N n := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [liuSelbergAbsKernelConvolution, ArithmeticFunction.mul_apply]
  have hmem : (n, 1) ∈ n.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨by simp, hn⟩
  calc
    liuSelbergCorrectionAbsFunction 2 n =
        liuSelbergCorrectionAbsFunction 2 n *
          liuSquarefreeDivisorKernelFunction N 1 := by
      simp [liuSquarefreeDivisorKernel, Nat.one_mem_divisors.mpr hN.ne']
    _ ≤ ∑ d ∈ n.divisorsAntidiagonal,
          liuSelbergCorrectionAbsFunction 2 d.1 *
            liuSquarefreeDivisorKernelFunction N d.2 := by
      simp only [liuSelbergCorrectionAbsFunction_apply, liuSquarefreeDivisorKernelFunction_apply]
      exact Finset.single_le_sum
        (N := ℝ) (s := n.divisorsAntidiagonal) (a := (n, 1))
        (f := fun d : ℕ × ℕ => |liuSelbergCorrection 2 d.1| *
          liuSquarefreeDivisorKernel N d.2)
        (fun d _ => mul_nonneg (abs_nonneg (liuSelbergCorrection 2 d.1))
          (liuSquarefreeDivisorKernel_nonneg N d.2)) hmem

theorem liuSquarefreeDivisorKernelFunction_le_convolution
    {N n : ℕ} (_hN : 0 < N) :
    liuSquarefreeDivisorKernelFunction N n ≤ liuSelbergAbsKernelConvolution N n := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [liuSelbergAbsKernelConvolution, ArithmeticFunction.mul_apply]
  have hmem : (1, n) ∈ n.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨by simp, hn⟩
  calc
    liuSquarefreeDivisorKernelFunction N n =
        liuSelbergCorrectionAbsFunction 2 1 *
          liuSquarefreeDivisorKernelFunction N n := by
      simp [liuSelbergCorrection_one]
    _ ≤ ∑ d ∈ n.divisorsAntidiagonal,
          liuSelbergCorrectionAbsFunction 2 d.1 *
            liuSquarefreeDivisorKernelFunction N d.2 := by
      simp only [liuSelbergCorrectionAbsFunction_apply, liuSquarefreeDivisorKernelFunction_apply]
      exact Finset.single_le_sum
        (N := ℝ) (s := n.divisorsAntidiagonal) (a := (1, n))
        (f := fun d : ℕ × ℕ => |liuSelbergCorrection 2 d.1| *
          liuSquarefreeDivisorKernel N d.2)
        (fun d _ => mul_nonneg (abs_nonneg (liuSelbergCorrection 2 d.1))
          (liuSquarefreeDivisorKernel_nonneg N d.2)) hmem

theorem abs_liuSelbergCorrection_prime_pow_eq_two_of_not_dvd
    {N p e : ℕ} (hNeven : Even N) (hp : p.Prime) (hpn : ¬p ∣ N) :
    |liuSelbergCorrection N (p ^ e)| = |liuSelbergCorrection 2 (p ^ e)| := by
  have hp2 : ¬p ∣ 2 := by
    intro hpd
    rcases (Nat.dvd_prime Nat.prime_two).mp hpd with hpone | hptwo
    · exact hp.ne_one hpone
    · exact hpn (hptwo ▸ hNeven.two_dvd)
  cases e with
  | zero => simp [liuSelbergCorrection_one]
  | succ e =>
      cases e with
      | zero =>
          simp only [Nat.zero_add, pow_one]
          rw [liuSelbergCorrection_prime_of_not_dvd hNeven hp hpn,
            liuSelbergCorrection_prime_of_not_dvd (N := 2) (by norm_num) hp hp2]
      | succ e =>
          cases e with
          | zero =>
              change |liuSelbergCorrection N (p ^ 2)| =
                |liuSelbergCorrection 2 (p ^ 2)|
              rw [liuSelbergCorrection_prime_sq_of_not_dvd hp hpn,
                liuSelbergCorrection_prime_sq_of_not_dvd hp hp2]
          | succ e =>
              rw [liuSelbergCorrection_prime_pow_eq_zero_of_not_dvd hp hpn (by omega),
                liuSelbergCorrection_prime_pow_eq_zero_of_not_dvd hp hp2 (by omega)]

theorem liuSelbergCorrectionAbsFunction_prime_pow_le_convolution
    {N p e : ℕ} (hNeven : Even N) (hN : 0 < N) (hp : p.Prime) :
    liuSelbergCorrectionAbsFunction N (p ^ e) ≤
      liuSelbergAbsKernelConvolution N (p ^ e) := by
  by_cases hpn : p ∣ N
  · cases e with
    | zero =>
        simpa [liuSelbergCorrectionAbsFunction, liuSelbergCorrection_one] using
          (liuSelbergCorrectionAbsFunction_two_le_convolution
            (N := N) (n := 1) hN)
    | succ e =>
        cases e with
        | zero =>
            have hk := liuSquarefreeDivisorKernelFunction_le_convolution
              (N := N) (n := p) hN
            rw [liuSelbergCorrectionAbsFunction_apply, Nat.pow_one,
              liuSelbergCorrection_prime_of_dvd hp hpn]
            simpa [liuSquarefreeDivisorKernelFunction, liuSquarefreeDivisorKernel,
              Nat.mem_divisors.mpr ⟨hpn, hN.ne'⟩, hp.squarefree] using hk
        | succ e =>
            rw [liuSelbergCorrectionAbsFunction_apply,
              liuSelbergCorrection_prime_pow_eq_zero_of_dvd hp hpn (by omega),
              abs_zero]
            exact liuSelbergAbsKernelConvolution_nonneg N _
  · rw [liuSelbergCorrectionAbsFunction_apply,
      abs_liuSelbergCorrection_prime_pow_eq_two_of_not_dvd hNeven hp hpn,
      ← liuSelbergCorrectionAbsFunction_apply]
    exact liuSelbergCorrectionAbsFunction_two_le_convolution hN

theorem liuSelbergCorrectionAbsFunction_le_convolution
    {N : ℕ} (hNeven : Even N) (hN : 0 < N) (n : ℕ) :
    liuSelbergCorrectionAbsFunction N n ≤ liuSelbergAbsKernelConvolution N n := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      (liuSelbergCorrectionAbsFunction N)
      (liuSelbergCorrectionAbsFunction_isMultiplicative N) hn,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      (liuSelbergAbsKernelConvolution N)
      (liuSelbergAbsKernelConvolution_isMultiplicative hN) hn,
    Nat.prod_factorization_eq_prod_primeFactors,
    Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_le_prod₀
  · intro p hpN
    exact abs_nonneg _
  intro p hpN
  exact liuSelbergCorrectionAbsFunction_prime_pow_le_convolution hNeven hN
    (Nat.prime_of_mem_primeFactors hpN)

set_option maxHeartbeats 1800000 in

private theorem wu152_tsum_arithmeticFunction_convolution_mul_log
    (f g : ArithmeticFunction ℝ)
    (hf : Summable fun n : ℕ => ‖f n‖)
    (hfl : Summable fun n : ℕ => ‖f n * Real.log n‖)
    (hg : Summable fun n : ℕ => ‖g n‖)
    (hgl : Summable fun n : ℕ => ‖g n * Real.log n‖) :
    Summable (fun n : ℕ => (f * g) n * Real.log n) ∧
      (∑' n : ℕ, (f * g) n * Real.log n) =
        (∑' n : ℕ, f n * Real.log n) * (∑' n : ℕ, g n) +
          (∑' n : ℕ, f n) * (∑' n : ℕ, g n * Real.log n) := by
  let F : ℕ+ × ℕ+ → ℝ := fun z =>
    (f z.1 * Real.log z.1) * g z.2 + f z.1 * (g z.2 * Real.log z.2)
  have hfp : Summable fun n : ℕ+ => ‖f n‖ :=
    hf.comp_injective PNat.coe_injective
  have hflp : Summable fun n : ℕ+ => ‖f n * Real.log n‖ :=
    hfl.comp_injective PNat.coe_injective
  have hgp : Summable fun n : ℕ+ => ‖g n‖ :=
    hg.comp_injective PNat.coe_injective
  have hglp : Summable fun n : ℕ+ => ‖g n * Real.log n‖ :=
    hgl.comp_injective PNat.coe_injective
  have hF1 : Summable fun z : ℕ+ × ℕ+ =>
      (f z.1 * Real.log z.1) * g z.2 :=
    summable_mul_of_summable_norm hflp hgp
  have hF2 : Summable fun z : ℕ+ × ℕ+ =>
      f z.1 * (g z.2 * Real.log z.2) :=
    summable_mul_of_summable_norm hfp hglp
  have hF : Summable F := hF1.add hF2
  have hSigma : Summable (F ∘ sigmaAntidiagonalEquivProd) :=
    sigmaAntidiagonalEquivProd.summable_iff.mpr hF
  have hfiber (n : ℕ+) :
      (∑' c : (n : ℕ).divisorsAntidiagonal,
        (F ∘ sigmaAntidiagonalEquivProd) ⟨n, c⟩) =
        (f * g) n * Real.log n := by
    rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
    simp only [tsum_fintype, Finset.univ_eq_attach, F, Function.comp_apply,
      sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors, PNat.mk_coe,
      Equiv.coe_fn_mk]
    refine Finset.sum_bij (fun c _ => (c : ℕ × ℕ)) ?_ ?_ ?_ ?_
    · intro c hc
      exact c.2
    · intro a ha b hb hab
      exact Subtype.ext hab
    · intro b hb
      exact ⟨⟨b, hb⟩, by simp, rfl⟩
    · intro c hc
      have hc0 : (c.1.1 : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.pos_of_mem_divisors
          (Nat.fst_mem_divisors_of_mem_antidiagonal c.2)).ne'
      have hc1 : (c.1.2 : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.pos_of_mem_divisors
          (Nat.snd_mem_divisors_of_mem_antidiagonal c.2)).ne'
      have hmul : c.1.1 * c.1.2 = n :=
        (Nat.mem_divisorsAntidiagonal.mp c.2).1
      have hcast : (c.1.1 : ℝ) * c.1.2 = (n : ℝ) := by
        exact_mod_cast hmul
      have hlog : Real.log (n : ℝ) =
          Real.log c.1.1 + Real.log c.1.2 := by
        rw [← hcast, Real.log_mul hc0 hc1]
      rw [hlog]
      ring
  have hPnat : Summable (fun n : ℕ+ => (f * g) n * Real.log n) :=
    hSigma.sigma.congr hfiber
  have hNat : Summable (fun n : ℕ => (f * g) n * Real.log n) := by
    rw [← summable_nat_add_iff 1]
    exact (summable_pnat_iff_summable_succ
      (f := fun n : ℕ => (f * g) n * Real.log n)).mp hPnat
  refine ⟨hNat, ?_⟩
  have hf' := hf.of_norm
  have hfl' := hfl.of_norm
  have hg' := hg.of_norm
  have hgl' := hgl.of_norm
  have hfp_tsum : (∑' n : ℕ+, f n) = ∑' n : ℕ, f n := by
    simpa using tsum_zero_pnat_eq_tsum_nat hf'
  have hflp_tsum : (∑' n : ℕ+, f n * Real.log n) =
      ∑' n : ℕ, f n * Real.log n := by
    simpa using tsum_zero_pnat_eq_tsum_nat hfl'
  have hgp_tsum : (∑' n : ℕ+, g n) = ∑' n : ℕ, g n := by
    simpa using tsum_zero_pnat_eq_tsum_nat hg'
  have hglp_tsum : (∑' n : ℕ+, g n * Real.log n) =
      ∑' n : ℕ, g n * Real.log n := by
    simpa using tsum_zero_pnat_eq_tsum_nat hgl'
  calc
    (∑' n : ℕ, (f * g) n * Real.log n) =
        ∑' n : ℕ+, (f * g) n * Real.log n := by
      simpa using (tsum_zero_pnat_eq_tsum_nat hNat).symm
    _ = ∑' c : (n : ℕ+) × (n : ℕ).divisorsAntidiagonal,
          (F ∘ sigmaAntidiagonalEquivProd) c := by
      rw [hSigma.tsum_sigma]
      exact tsum_congr fun n => (hfiber n).symm
    _ = ∑' z : ℕ+ × ℕ+, F z := sigmaAntidiagonalEquivProd.tsum_eq F
    _ = (∑' z : ℕ+ × ℕ+, (f z.1 * Real.log z.1) * g z.2) +
          ∑' z : ℕ+ × ℕ+, f z.1 * (g z.2 * Real.log z.2) := by
      simpa [F] using hF1.tsum_add hF2
    _ = (∑' n : ℕ+, f n * Real.log n) * (∑' n : ℕ+, g n) +
          (∑' n : ℕ+, f n) * (∑' n : ℕ+, g n * Real.log n) := by
      rw [tsum_mul_tsum_of_summable_norm hflp hgp,
        tsum_mul_tsum_of_summable_norm hfp hglp]
    _ = _ := by rw [hflp_tsum, hgp_tsum, hfp_tsum, hglp_tsum]

noncomputable def liuSelbergAbsoluteLogMoment (N : ℕ) : ℝ :=
  ∑' d : ℕ, |liuSelbergCorrection N d| * Real.log d

noncomputable def liuSelbergAbsoluteMass (N : ℕ) : ℝ :=
  ∑' d : ℕ, |liuSelbergCorrection N d|

theorem tsum_liuSelbergAbsKernelConvolution_mul_log
    {N : ℕ} (hN : 0 < N) :
    (∑' n : ℕ, liuSelbergAbsKernelConvolution N n * Real.log n) =
      liuUniversalAbsLogMoment * liuPrimeDivisorProduct N +
        (∑' n : ℕ, |liuSelbergCorrection 2 n|) *
          (∑' n : ℕ, liuSquarefreeDivisorKernel N n * Real.log n) := by
  have hf : Summable fun n : ℕ =>
      ‖liuSelbergCorrectionAbsFunction 2 n‖ := by
    simpa [liuSelbergCorrectionAbsFunction_apply] using
      (summable_abs_liuSelbergCorrection (N := 2) (by norm_num) (by norm_num)).norm
  have hfl : Summable fun n : ℕ =>
      ‖liuSelbergCorrectionAbsFunction 2 n * Real.log n‖ := by
    simpa [liuSelbergCorrectionAbsFunction_apply] using
      summable_liuUniversalAbsLogMoment.norm
  have hg : Summable fun n : ℕ =>
      ‖liuSquarefreeDivisorKernelFunction N n‖ := by
    simpa [liuSquarefreeDivisorKernelFunction_apply] using
      (summable_liuSquarefreeDivisorKernel hN).norm
  have hgl : Summable fun n : ℕ =>
      ‖liuSquarefreeDivisorKernelFunction N n * Real.log n‖ := by
    simpa [liuSquarefreeDivisorKernelFunction_apply] using
      (summable_liuSquarefreeDivisorKernel_mul_log hN).norm
  simpa [liuSelbergAbsKernelConvolution, liuUniversalAbsLogMoment,
    liuSelbergCorrectionAbsFunction_apply, liuSquarefreeDivisorKernelFunction_apply,
    tsum_liuSquarefreeDivisorKernel hN] using
      (wu152_tsum_arithmeticFunction_convolution_mul_log
        (liuSelbergCorrectionAbsFunction 2)
        (liuSquarefreeDivisorKernelFunction N) hf hfl hg hgl).2

theorem liuSelbergAbsoluteLogMoment_le_uniform
    {N : ℕ} (hNeven : Even N) (hN : 0 < N) :
    liuSelbergAbsoluteLogMoment N ≤
      liuPrimeDivisorProduct N *
        (liuUniversalAbsLogMoment +
          liuUniversalAbsEuler * liuPrimeDivisorLogSum N) := by
  have hconvSummable : Summable (fun n : ℕ =>
      liuSelbergAbsKernelConvolution N n * Real.log n) := by
    have hf : Summable fun n : ℕ =>
        ‖liuSelbergCorrectionAbsFunction 2 n‖ := by
      simpa [liuSelbergCorrectionAbsFunction_apply] using
        (summable_abs_liuSelbergCorrection (N := 2) (by norm_num) (by norm_num)).norm
    have hfl : Summable fun n : ℕ =>
        ‖liuSelbergCorrectionAbsFunction 2 n * Real.log n‖ := by
      simpa [liuSelbergCorrectionAbsFunction_apply] using
        summable_liuUniversalAbsLogMoment.norm
    have hg : Summable fun n : ℕ =>
        ‖liuSquarefreeDivisorKernelFunction N n‖ := by
      simpa [liuSquarefreeDivisorKernelFunction_apply] using
        (summable_liuSquarefreeDivisorKernel hN).norm
    have hgl : Summable fun n : ℕ =>
        ‖liuSquarefreeDivisorKernelFunction N n * Real.log n‖ := by
      simpa [liuSquarefreeDivisorKernelFunction_apply] using
        (summable_liuSquarefreeDivisorKernel_mul_log hN).norm
    exact (wu152_tsum_arithmeticFunction_convolution_mul_log
      (liuSelbergCorrectionAbsFunction 2)
      (liuSquarefreeDivisorKernelFunction N) hf hfl hg hgl).1
  unfold liuSelbergAbsoluteLogMoment
  calc
    (∑' n : ℕ, |liuSelbergCorrection N n| * Real.log n) ≤
        ∑' n : ℕ, liuSelbergAbsKernelConvolution N n * Real.log n := by
      apply Summable.tsum_le_tsum
      · intro n
        exact mul_le_mul_of_nonneg_right
          (liuSelbergCorrectionAbsFunction_le_convolution hNeven hN n)
          (Real.log_natCast_nonneg n)
      · exact summable_abs_liuSelbergCorrection_mul_log_nat hNeven hN
      · exact hconvSummable
    _ = liuUniversalAbsLogMoment * liuPrimeDivisorProduct N +
          (∑' n : ℕ, |liuSelbergCorrection 2 n|) *
            (∑' n : ℕ, liuSquarefreeDivisorKernel N n * Real.log n) :=
      tsum_liuSelbergAbsKernelConvolution_mul_log hN
    _ ≤ liuUniversalAbsLogMoment * liuPrimeDivisorProduct N +
          liuUniversalAbsEuler *
            (liuPrimeDivisorProduct N * liuPrimeDivisorLogSum N) := by
      rw [tsum_abs_liuSelbergCorrection_two_eq_liuUniversalAbsEuler]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left
          (tsum_liuSquarefreeDivisorKernel_mul_log_le hN)
          liuUniversalAbsEuler_nonneg)
    _ = liuPrimeDivisorProduct N *
        (liuUniversalAbsLogMoment +
          liuUniversalAbsEuler * liuPrimeDivisorLogSum N) := by ring

theorem liuSelbergAbsoluteLogMoment_le_uniform_normalized
    {N : ℕ} (hNeven : Even N) (hN : 0 < N) :
    liuSelbergAbsoluteLogMoment N ≤
      liuUniversalAbsEuler * liuPrimeDivisorProduct N *
        (liuUniversalAbsLogRatio + liuPrimeDivisorLogSum N) := by
  rw [liuUniversalAbsLogRatio]
  field_simp [liuUniversalAbsEuler_ne_zero]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    liuSelbergAbsoluteLogMoment_le_uniform hNeven hN

theorem liuSelbergCorrectionAbsTail_markov
    {N x : ℕ} (hNeven : Even N) (hN : 0 < N) (hx : 2 ≤ x) :
    Real.log x * (∑' d : ℕ, liuSelbergCorrectionAbsTail N x d) ≤
      liuSelbergAbsoluteLogMoment N := by
  rw [← tsum_mul_left]
  unfold liuSelbergAbsoluteLogMoment
  apply Summable.tsum_le_tsum
  · intro d
    by_cases hxd : x < d
    · have hxR : (0 : ℝ) < x := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hx)
      have hdR : (0 : ℝ) < d := by
        exact_mod_cast (lt_trans (lt_of_lt_of_le (by norm_num) hx) hxd)
      have hlog : Real.log (x : ℝ) ≤ Real.log (d : ℝ) :=
        Real.strictMonoOn_log.monotoneOn hxR hdR (by exact_mod_cast hxd.le)
      have hm : d ∈ {d : ℕ | x < d} := hxd
      rw [liuSelbergCorrectionAbsTail, Set.indicator_of_mem hm]
      calc
        Real.log (x : ℝ) * |liuSelbergCorrection N d| =
            |liuSelbergCorrection N d| * Real.log (x : ℝ) := mul_comm _ _
        _ ≤ |liuSelbergCorrection N d| * Real.log (d : ℝ) :=
          mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
    · have hnot : d ∉ {d : ℕ | x < d} := by simpa using hxd
      rw [liuSelbergCorrectionAbsTail, Set.indicator_of_notMem hnot, mul_zero]
      exact mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg d)
  · exact (summable_liuSelbergCorrectionAbsTail hNeven hN).mul_left _
  · exact summable_abs_liuSelbergCorrection_mul_log_nat hNeven hN

theorem abs_liuSelbergArithmetic_sum_Icc_sub_log_main_le_uniform_reduction
    {N x : ℕ} (hNeven : Even N) (hN : 0 < N) (hx : 2 ≤ x) :
    |(∑ n ∈ Finset.Icc 1 x, liuSelbergArithmetic N n) -
        Real.log x / (2 * liuSingularSeries N)| ≤
      2 * liuSelbergAbsoluteLogMoment N + liuSelbergAbsoluteMass N := by
  rw [liuSelbergAbsoluteLogMoment, liuSelbergAbsoluteMass]
  have hfixed := abs_liuSelbergArithmetic_sum_Icc_sub_log_main_le
    (N := N) (x := x) hNeven hN (by omega)
  calc
    |(∑ n ∈ Finset.Icc 1 x, liuSelbergArithmetic N n) -
        Real.log x / (2 * liuSingularSeries N)| ≤
        Real.log x * (∑' d : ℕ, liuSelbergCorrectionAbsTail N x d) +
          (∑' d : ℕ, |liuSelbergCorrection N d| * Real.log d) +
          ∑' d : ℕ, |liuSelbergCorrection N d| := hfixed
    _ ≤ (∑' d : ℕ, |liuSelbergCorrection N d| * Real.log d) +
          (∑' d : ℕ, |liuSelbergCorrection N d| * Real.log d) +
          ∑' d : ℕ, |liuSelbergCorrection N d| := by
      gcongr
      exact liuSelbergCorrectionAbsTail_markov hNeven hN hx
    _ = 2 * (∑' d : ℕ, |liuSelbergCorrection N d| * Real.log d) +
          ∑' d : ℕ, |liuSelbergCorrection N d| := by ring

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: MathlibNt.SieveTheory.Selberg.Liu.LiuSelbergPrimeDivisorGrowth

open scoped BigOperators Topology

namespace MathlibNt.SieveTheory.LiuWeight

open Finset Filter

noncomputable def liuPrimeDivisorCutoff (N : ℕ) : ℕ :=
  ⌈Real.log (N : ℝ)⌉₊

private theorem wu153_log_liuPrimeDivisorCutoff_le {N : ℕ}
    (hlogN2 : 2 ≤ Real.log (N : ℝ)) :
    Real.log (liuPrimeDivisorCutoff N : ℝ) ≤ 1 + Real.log (Real.log N) := by
  let y := liuPrimeDivisorCutoff N
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := le_trans (by norm_num) hlogN2
  have hlogNpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by norm_num) hlogN2
  have hlogN_le_y : Real.log (N : ℝ) ≤ (y : ℝ) := Nat.le_ceil _
  have hyPos : (0 : ℝ) < y := hlogNpos.trans_le hlogN_le_y
  have hy_lt : (y : ℝ) < Real.log N + 1 := Nat.ceil_lt_add_one hlogN0
  have hy_le_two_log : (y : ℝ) ≤ 2 * Real.log N := by linarith
  calc
    Real.log (y : ℝ) ≤ Real.log (2 * Real.log N) :=
      Real.log_le_log hyPos hy_le_two_log
    _ = Real.log 2 + Real.log (Real.log N) := by
      rw [Real.log_mul (by norm_num) hlogNpos.ne']
    _ ≤ 1 + Real.log (Real.log N) := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

private theorem wu153_sum_log_primeFactors_le_log {N : ℕ} (hN : 0 < N) :
    ∑ p ∈ N.primeFactors, Real.log p ≤ Real.log N := by
  have hradPos : 0 < ∏ p ∈ N.primeFactors, p := by
    exact Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).pos
  have hradLe : ∏ p ∈ N.primeFactors, p ≤ N :=
    Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  calc
    ∑ p ∈ N.primeFactors, Real.log p =
        Real.log (∏ p ∈ N.primeFactors, (p : ℝ)) := by
          rw [Real.log_prod]
          intro p hp
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ = Real.log (↑(∏ p ∈ N.primeFactors, p) : ℝ) := by
          rw [Nat.cast_prod]
    _ ≤ Real.log (N : ℝ) := by
          apply Real.strictMonoOn_log.monotoneOn
          · show 0 < (↑(∏ p ∈ N.primeFactors, p) : ℝ)
            exact_mod_cast hradPos
          · show 0 < (N : ℝ)
            exact_mod_cast hN
          · exact_mod_cast hradLe

private theorem wu153_one_add_prime_inv_le_one_sub_prime_inv_inv
    {p : ℕ} (hp : p.Prime) :
    1 + ((p : ℝ)⁻¹) ≤ (1 - ((p : ℝ)⁻¹))⁻¹ := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hden : 0 < 1 - ((p : ℝ)⁻¹) := by
    have : (1 : ℝ) < p := lt_of_lt_of_le (by norm_num) hpR
    exact sub_pos.mpr ((inv_lt_one₀ (by positivity)).2 this)
  have hmul :
      (1 + ((p : ℝ)⁻¹)) * (1 - ((p : ℝ)⁻¹)) ≤ 1 := by
    have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num) hpR
    field_simp
    nlinarith
  simpa only [one_div] using (le_div_iff₀ hden).2 hmul

private theorem wu153_one_le_one_sub_prime_inv_inv {p : ℕ} (hp : p.Prime) :
    1 ≤ (1 - ((p : ℝ)⁻¹))⁻¹ := by
  calc
    1 ≤ 1 + ((p : ℝ)⁻¹) := le_add_of_nonneg_right (by positivity)
    _ ≤ (1 - ((p : ℝ)⁻¹))⁻¹ := wu153_one_add_prime_inv_le_one_sub_prime_inv_inv hp

private theorem wu153_small_prime_divisor_product_le
    {N y : ℕ} :
    (N.primeFactors.filter (· ≤ y)).prod (fun p => 1 + ((p : ℝ)⁻¹)) ≤
      (MertensTheorem.primeProduct y)⁻¹ := by
  let P := (range (y + 1)).filter Nat.Prime
  have hsub : N.primeFactors.filter (· ≤ y) ⊆ P := by
    intro p hp
    simp only [mem_filter, mem_range, P] at hp ⊢
    exact ⟨Nat.lt_succ_of_le hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
  calc
    (N.primeFactors.filter (· ≤ y)).prod (fun p => 1 + ((p : ℝ)⁻¹)) ≤
        (N.primeFactors.filter (· ≤ y)).prod
          (fun p => (1 - ((p : ℝ)⁻¹))⁻¹) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        positivity
      · intro p hp
        exact wu153_one_add_prime_inv_le_one_sub_prime_inv_inv
          (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
    _ ≤ P.prod (fun p => (1 - ((p : ℝ)⁻¹))⁻¹) := by
      apply Finset.prod_le_prod_of_subset_of_one_le₀ hsub
      · intro p hp
        exact (wu153_one_le_one_sub_prime_inv_inv
          (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).trans' zero_le_one
      · intro p hpP hp
        exact wu153_one_le_one_sub_prime_inv_inv (mem_filter.mp hpP).2
    _ = (MertensTheorem.primeProduct y)⁻¹ := by
      rw [Finset.prod_inv_distrib]
      simp [P, MertensTheorem.primeProduct]

private theorem wu153_large_prime_divisor_reciprocal_sum_le
    {N y : ℕ} (hN : 0 < N) (hy : 2 ≤ y)
    (hlogN : Real.log N ≤ y) :
    ∑ p ∈ N.primeFactors.filter (y < ·), ((p : ℝ)⁻¹) ≤
      (Real.log 2)⁻¹ := by
  have hyR : (0 : ℝ) < y := by positivity
  have hlogy : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hpoint : ∀ p ∈ N.primeFactors.filter (y < ·),
      ((p : ℝ)⁻¹) ≤ Real.log p / ((y : ℝ) * Real.log y) := by
    intro p hp
    have hyp : y < p := (mem_filter.mp hp).2
    have hpR : (y : ℝ) ≤ p := by exact_mod_cast hyp.le
    have hlogle : Real.log (y : ℝ) ≤ Real.log (p : ℝ) :=
      Real.strictMonoOn_log.monotoneOn hyR
        (lt_of_lt_of_le hyR hpR) hpR
    have hratio : (1 : ℝ) ≤ Real.log p / Real.log y :=
      (le_div_iff₀ hlogy).2 (by simpa using hlogle)
    calc
      ((p : ℝ)⁻¹) = 1 / (p : ℝ) := (one_div _).symm
      _ ≤ 1 / (y : ℝ) := one_div_le_one_div_of_le hyR hpR
      _ = (1 / (y : ℝ)) * 1 := by ring
      _ ≤ (1 / (y : ℝ)) * (Real.log p / Real.log y) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = Real.log p / ((y : ℝ) * Real.log y) := by field_simp
  calc
    ∑ p ∈ N.primeFactors.filter (y < ·), ((p : ℝ)⁻¹) ≤
        ∑ p ∈ N.primeFactors.filter (y < ·),
          Real.log p / ((y : ℝ) * Real.log y) :=
      Finset.sum_le_sum hpoint
    _ = (∑ p ∈ N.primeFactors.filter (y < ·), Real.log p) /
          ((y : ℝ) * Real.log y) := by rw [Finset.sum_div]
    _ ≤ Real.log N / ((y : ℝ) * Real.log y) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg hyR.le hlogy.le)
      exact le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun p hp₁ hp₂ => Real.log_natCast_nonneg p))
        (wu153_sum_log_primeFactors_le_log hN)
    _ ≤ (y : ℝ) / ((y : ℝ) * Real.log y) := by
      exact div_le_div_of_nonneg_right hlogN (mul_nonneg hyR.le hlogy.le)
    _ = (Real.log y)⁻¹ := by field_simp
    _ ≤ (Real.log 2)⁻¹ := by
      apply (inv_le_inv₀ hlogy (Real.log_pos (by norm_num))).2
      exact Real.strictMonoOn_log.monotoneOn (by norm_num) hyR
        (by exact_mod_cast hy)

private theorem wu153_large_prime_divisor_product_le
    {N y : ℕ} (hN : 0 < N) (hy : 2 ≤ y)
    (hlogN : Real.log N ≤ y) :
    (N.primeFactors.filter (y < ·)).prod
        (fun p => 1 + ((p : ℝ)⁻¹)) ≤
      Real.exp ((Real.log 2)⁻¹) := by
  calc
    (N.primeFactors.filter (y < ·)).prod
        (fun p => 1 + ((p : ℝ)⁻¹)) ≤
        (N.primeFactors.filter (y < ·)).prod
          (fun p => Real.exp ((p : ℝ)⁻¹)) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        positivity
      · intro p hp
        simpa only [add_comm] using Real.add_one_le_exp ((p : ℝ)⁻¹)
    _ = Real.exp (∑ p ∈ N.primeFactors.filter (y < ·), ((p : ℝ)⁻¹)) := by
      rw [Real.exp_sum]
    _ ≤ Real.exp ((Real.log 2)⁻¹) :=
      Real.exp_le_exp.mpr (wu153_large_prime_divisor_reciprocal_sum_le hN hy hlogN)

theorem exists_liuPrimeDivisorProduct_le_log_log :
    ∃ C_L : ℝ, 0 < C_L ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      liuPrimeDivisorProduct N ≤
        C_L * (1 + Real.log (Real.log N)) := by
  obtain ⟨c₁, c₂, hc₁, hMertens⟩ :=
    MertensTheorem.primeProduct_asymptotic_order
  let E := Real.exp ((Real.log 2)⁻¹)
  refine ⟨E / c₁, div_pos (Real.exp_pos _) hc₁, ?_⟩
  have hlog :
      Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ N : ℕ in atTop,
      liuPrimeDivisorProduct N ≤
        (E / c₁) * (1 + Real.log (Real.log N)) := by
    filter_upwards [hlog.eventually (eventually_ge_atTop (2 : ℝ))]
      with N hlogN2
    let y := liuPrimeDivisorCutoff N
    have hN : 0 < N := by
      by_contra h
      have : N = 0 := Nat.eq_zero_of_not_pos h
      subst N
      norm_num at hlogN2
    have hlogN_le_y : Real.log (N : ℝ) ≤ (y : ℝ) := by
      exact Nat.le_ceil _
    have hy : 2 ≤ y := by
      exact_mod_cast (hlogN2.trans hlogN_le_y)
    have hlogy_le : Real.log (y : ℝ) ≤ 1 + Real.log (Real.log N) :=
      wu153_log_liuPrimeDivisorCutoff_le hlogN2
    have hsmall :=
      wu153_small_prime_divisor_product_le (N := N) (y := y)
    have hPP := (hMertens y hy).1
    have hPPpos : 0 < MertensTheorem.primeProduct y :=
      lt_of_lt_of_le (div_pos hc₁ (Real.log_pos (by exact_mod_cast
        (show 1 < y by omega)))) hPP
    have hsmall' :
        (N.primeFactors.filter (· ≤ y)).prod
            (fun p => 1 + ((p : ℝ)⁻¹)) ≤ Real.log y / c₁ := by
      refine hsmall.trans ?_
      have hinv := (inv_le_inv₀ hPPpos
        (div_pos hc₁ (Real.log_pos (by exact_mod_cast
          (show 1 < y by omega))))).2 hPP
      calc
        (MertensTheorem.primeProduct y)⁻¹ ≤
            (c₁ / Real.log y)⁻¹ := hinv
        _ = Real.log y / c₁ := by field_simp
    have hlarge := wu153_large_prime_divisor_product_le hN hy hlogN_le_y
    have hsplit :
        liuPrimeDivisorProduct N =
          (N.primeFactors.filter (· ≤ y)).prod
              (fun p => 1 + ((p : ℝ)⁻¹)) *
            (N.primeFactors.filter (y < ·)).prod
              (fun p => 1 + ((p : ℝ)⁻¹)) := by
      rw [liuPrimeDivisorProduct,
        ← Finset.prod_filter_mul_prod_filter_not N.primeFactors
          (· ≤ y) (fun p => 1 + ((p : ℝ)⁻¹))]
      simp only [not_le]
    rw [hsplit]
    calc
      _ ≤ (Real.log y / c₁) * E :=
        mul_le_mul hsmall' hlarge (by positivity) (by positivity)
      _ ≤ (E / c₁) * (1 + Real.log (Real.log N)) := by
        dsimp [E]
        have hnonneg : 0 ≤ Real.log (y : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
        calc
          Real.log y / c₁ * Real.exp (Real.log 2)⁻¹ =
              (Real.exp (Real.log 2)⁻¹ / c₁) * Real.log y := by ring
          _ ≤ (Real.exp (Real.log 2)⁻¹ / c₁) *
              (1 + Real.log (Real.log N)) :=
            mul_le_mul_of_nonneg_left hlogy_le
              (div_nonneg (Real.exp_pos _).le hc₁.le)
  simpa only [eventually_atTop] using hevent

theorem exists_liuPrimeDivisorLogSum_le_log_log_sq :
    ∃ C_D : ℝ, 0 < C_D ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      liuPrimeDivisorLogSum N ≤
        C_D * (1 + (Real.log (Real.log N)) ^ 2) := by
  obtain ⟨B, C, hM⟩ := MertensTheorem.mertens_second_theorem
  have hC : 0 ≤ C := by
    have h := hM 2 (by norm_num)
    have hn : 0 ≤ C / Real.log 2 := le_trans (abs_nonneg _) h
    simpa using (le_div_iff₀ (Real.log_pos (by norm_num))).mp hn
  let K := |B| + C / Real.log 2
  have hK : 0 ≤ K := add_nonneg (abs_nonneg _)
    (div_nonneg hC (Real.log_pos (by norm_num)).le)
  refine ⟨8 * (1 + K), by positivity, ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hevent : ∀ᶠ N : ℕ in atTop, liuPrimeDivisorLogSum N ≤
      (8 * (1 + K)) * (1 + (Real.log (Real.log N)) ^ 2) := by
    filter_upwards [hlog.eventually (eventually_ge_atTop (2 : ℝ)),
      hll.eventually (eventually_ge_atTop (1 : ℝ))] with N hlogN2 ht
    let y := liuPrimeDivisorCutoff N
    have hN : 0 < N := by
      by_contra hn
      have : N = 0 := Nat.eq_zero_of_not_pos hn
      subst N
      norm_num at hlogN2
    have hlogN_le_y : Real.log (N : ℝ) ≤ (y : ℝ) := Nat.le_ceil _
    have hy : 2 ≤ y := by exact_mod_cast hlogN2.trans hlogN_le_y
    have hlogypos : 0 < Real.log (y : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < y by omega))
    have hlogy_le : Real.log (y : ℝ) ≤ 1 + Real.log (Real.log N) :=
      wu153_log_liuPrimeDivisorCutoff_le hlogN2
    have hrecip :
        MertensTheorem.primeReciprocalSum y ≤ Real.log (Real.log y) + K := by
      have hm := hM y hy
      have hu := (le_abs_self
        (MertensTheorem.primeReciprocalSum y -
          (Real.log (Real.log y) + B))).trans hm
      have hlog2le : Real.log 2 ≤ Real.log y :=
        Real.strictMonoOn_log.monotoneOn (by norm_num)
          (show (0 : ℝ) < y by positivity)
          (by exact_mod_cast hy)
      have hdiv : C / Real.log y ≤ C / Real.log 2 :=
        div_le_div_of_nonneg_left hC (Real.log_pos (by norm_num)) hlog2le
      dsimp [K]
      linarith [le_abs_self B]
    have hsmall :
        ∑ p ∈ N.primeFactors.filter (· ≤ y), Real.log p / p ≤
          Real.log y * MertensTheorem.primeReciprocalSum y := by
      calc
        _ ≤ ∑ p ∈ N.primeFactors.filter (· ≤ y),
            Real.log y * ((p : ℝ)⁻¹) := by
          apply Finset.sum_le_sum
          intro p hp
          have hpP := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpP.pos
          have hp_le : (p : ℝ) ≤ y := by exact_mod_cast (mem_filter.mp hp).2
          have hl : Real.log (p : ℝ) ≤ Real.log (y : ℝ) := Real.log_le_log hp_pos hp_le
          have hinv : 0 ≤ ((p : ℝ)⁻¹) := by positivity
          change Real.log p * (p : ℝ)⁻¹ ≤ Real.log y * (p : ℝ)⁻¹
          exact mul_le_mul_of_nonneg_right hl hinv
        _ ≤ Real.log y * MertensTheorem.primeReciprocalSum y := by
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ hlogypos.le
          unfold MertensTheorem.primeReciprocalSum
          have hs : N.primeFactors.filter (· ≤ y) ⊆
              (range (y + 1)).filter Nat.Prime := by
            intro p hp
            simp only [mem_filter, mem_range] at hp ⊢
            exact ⟨Nat.lt_succ_of_le hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
          simpa only [one_div] using
            (Finset.sum_le_sum_of_subset_of_nonneg hs
              (fun p hp₁ hp₂ => (inv_nonneg.mpr (by positivity) :
                0 ≤ ((p : ℝ)⁻¹))))
    have hlarge :
        ∑ p ∈ N.primeFactors.filter (y < ·), Real.log p / p ≤ 1 := by
      calc
        _ ≤ ∑ p ∈ N.primeFactors.filter (y < ·), Real.log p / y := by
          apply Finset.sum_le_sum
          intro p hp
          exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p)
            (by positivity) (by exact_mod_cast (mem_filter.mp hp).2.le)
        _ = (∑ p ∈ N.primeFactors.filter (y < ·), Real.log p) / y := by
          rw [Finset.sum_div]
        _ ≤ Real.log N / y := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun p hp₁ hp₂ => Real.log_natCast_nonneg p))
            (wu153_sum_log_primeFactors_le_log hN)
        _ ≤ 1 := (div_le_one (by positivity)).2 hlogN_le_y
    rw [liuPrimeDivisorLogSum,
      ← Finset.sum_filter_add_sum_filter_not N.primeFactors (· ≤ y)]
    simp only [not_le]
    have hloglogy : Real.log (Real.log y) ≤ Real.log y :=
      (Real.log_le_sub_one_of_pos hlogypos).trans (by linarith)
    calc
      _ ≤ Real.log y * MertensTheorem.primeReciprocalSum y + 1 := by
        exact add_le_add hsmall hlarge
      _ ≤ Real.log y * (Real.log y + K) + 1 := by
        gcongr
        have hh : Real.log (Real.log y) + K ≤ Real.log y + K := by
          linarith
        exact hrecip.trans hh
      _ ≤ (8 * (1 + K)) * (1 + (Real.log (Real.log N)) ^ 2) := by
        have ha : Real.log y ≤ 2 * Real.log (Real.log N) := by linarith
        have ht0 : 0 ≤ Real.log (Real.log N) := le_trans (by norm_num) ht
        nlinarith [sq_nonneg (Real.log (Real.log N) - 1),
          mul_nonneg hK ht0]
  simpa only [eventually_atTop] using hevent

theorem exists_liuSelbergEulerErrorNumerator_le_log_log_pow :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (2 * liuSelbergAbsoluteLogMoment N + liuSelbergAbsoluteMass N) *
          SingularSeries.liuSingularSeries N ≤
        C * (1 + Real.log (Real.log N)) ^ 6 := by
  obtain ⟨C_L, hC_L, N_L, hL⟩ :=
    exists_liuPrimeDivisorProduct_le_log_log
  obtain ⟨C_D, hC_D, N_D, hD⟩ :=
    exists_liuPrimeDivisorLogSum_le_log_log_sq
  let C := liuUniversalAbsEuler * C_L ^ 4 *
    (2 * (liuUniversalAbsLogRatio + C_D) + 1)
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    exact mul_pos
      (mul_pos liuUniversalAbsEuler_pos (pow_pos hC_L 4))
      (by nlinarith [liuUniversalAbsLogRatio_nonneg])
  have hlog :
      Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll :
      Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hevent : ∀ᶠ N : ℕ in atTop,
      Even N →
        (2 * liuSelbergAbsoluteLogMoment N + liuSelbergAbsoluteMass N) *
            SingularSeries.liuSingularSeries N ≤
          C * (1 + Real.log (Real.log N)) ^ 6 := by
    filter_upwards [eventually_ge_atTop N_L, eventually_ge_atTop N_D,
      hlog.eventually (eventually_ge_atTop (1 : ℝ)),
      hll.eventually (eventually_ge_atTop (1 : ℝ))]
      with N hNL hND hlogN hllN
    intro hNeven
    let t := Real.log (Real.log (N : ℝ))
    let u := 1 + t
    have ht : 1 ≤ t := hllN
    have hu : 1 ≤ u := by dsimp [u]; linarith
    have hu0 : 0 ≤ u := le_trans zero_le_one hu
    have hu2 : 1 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
    have hN : 0 < N := by
      by_contra hn
      have : N = 0 := Nat.eq_zero_of_not_pos hn
      subst N
      norm_num at hlogN
    have hL0 : 0 ≤ liuPrimeDivisorProduct N :=
      (liuPrimeDivisorProduct_pos N).le
    have hD0 : 0 ≤ liuPrimeDivisorLogSum N := by
      unfold liuPrimeDivisorLogSum
      apply Finset.sum_nonneg
      intro p hp
      exact div_nonneg (Real.log_natCast_nonneg p) (by positivity)
    have hA0 : 0 ≤ liuSelbergAbsoluteMass N := by
      unfold liuSelbergAbsoluteMass
      exact tsum_nonneg fun d => abs_nonneg _
    have hB0 : 0 ≤ liuSelbergAbsoluteLogMoment N := by
      unfold liuSelbergAbsoluteLogMoment
      exact tsum_nonneg fun d =>
        mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg d)
    have hS0 : 0 ≤ SingularSeries.liuSingularSeries N :=
      (SingularSeries.liuSingularSeries_pos N).le
    have hE0 : 0 ≤ liuUniversalAbsEuler :=
      liuUniversalAbsEuler_nonneg
    have hR0 : 0 ≤ liuUniversalAbsLogRatio :=
      liuUniversalAbsLogRatio_nonneg
    have hLu :
        liuPrimeDivisorProduct N ≤ C_L * u := by
      simpa [u, t] using hL N hNL
    have hDu :
        liuPrimeDivisorLogSum N ≤ C_D * u ^ 2 := by
      calc
        liuPrimeDivisorLogSum N ≤ C_D * (1 + t ^ 2) := by
          simpa [t] using hD N hND
        _ ≤ C_D * u ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hC_D.le
          dsimp [u]
          nlinarith
    have hRu :
        liuUniversalAbsLogRatio + liuPrimeDivisorLogSum N ≤
          (liuUniversalAbsLogRatio + C_D) * u ^ 2 := by
      calc
        liuUniversalAbsLogRatio + liuPrimeDivisorLogSum N ≤
            liuUniversalAbsLogRatio + C_D * u ^ 2 :=
          by linarith
        _ ≤ (liuUniversalAbsLogRatio + C_D) * u ^ 2 := by
          have h := mul_le_mul_of_nonneg_left hu2 hR0
          nlinarith
    have hA :
        liuSelbergAbsoluteMass N ≤
          liuUniversalAbsEuler * C_L * u := by
      calc
        liuSelbergAbsoluteMass N ≤
            liuUniversalAbsEuler * liuPrimeDivisorProduct N := by
          simpa [liuSelbergAbsoluteMass] using
            tsum_abs_liuSelbergCorrection_le_uniform hNeven hN
        _ ≤ liuUniversalAbsEuler * (C_L * u) :=
          mul_le_mul_of_nonneg_left hLu hE0
        _ = liuUniversalAbsEuler * C_L * u := by ring
    have hB :
        liuSelbergAbsoluteLogMoment N ≤
          liuUniversalAbsEuler * C_L *
            (liuUniversalAbsLogRatio + C_D) * u ^ 3 := by
      calc
        liuSelbergAbsoluteLogMoment N ≤
            liuUniversalAbsEuler * liuPrimeDivisorProduct N *
              (liuUniversalAbsLogRatio + liuPrimeDivisorLogSum N) :=
          liuSelbergAbsoluteLogMoment_le_uniform_normalized hNeven hN
        _ ≤ liuUniversalAbsEuler * (C_L * u) *
              (liuUniversalAbsLogRatio + liuPrimeDivisorLogSum N) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLu hE0)
            (add_nonneg hR0 hD0)
        _ ≤ liuUniversalAbsEuler * (C_L * u) *
              ((liuUniversalAbsLogRatio + C_D) * u ^ 2) := by
          exact mul_le_mul_of_nonneg_left hRu
            (mul_nonneg hE0 (mul_nonneg hC_L.le hu0))
        _ = liuUniversalAbsEuler * C_L *
              (liuUniversalAbsLogRatio + C_D) * u ^ 3 := by ring
    have hS :
        SingularSeries.liuSingularSeries N ≤ C_L ^ 3 * u ^ 3 := by
      calc
        SingularSeries.liuSingularSeries N ≤ liuPrimeDivisorProduct N ^ 3 :=
          liuSingularSeries_le_liuPrimeDivisorProduct_cube N
        _ ≤ (C_L * u) ^ 3 := pow_le_pow_left₀ hL0 hLu 3
        _ = C_L ^ 3 * u ^ 3 := by ring
    have hu_le_u3 : u ≤ u ^ 3 := by
      calc
        u = u * 1 := by ring
        _ ≤ u * u ^ 2 := mul_le_mul_of_nonneg_left hu2 hu0
        _ = u ^ 3 := by ring
    have hA3 :
        liuSelbergAbsoluteMass N ≤
          liuUniversalAbsEuler * C_L * u ^ 3 :=
      hA.trans (mul_le_mul_of_nonneg_left hu_le_u3
        (mul_nonneg hE0 hC_L.le))
    have hBA :
        2 * liuSelbergAbsoluteLogMoment N + liuSelbergAbsoluteMass N ≤
          liuUniversalAbsEuler * C_L *
            (2 * (liuUniversalAbsLogRatio + C_D) + 1) * u ^ 3 := by
      calc
        2 * liuSelbergAbsoluteLogMoment N + liuSelbergAbsoluteMass N ≤
            2 * (liuUniversalAbsEuler * C_L *
              (liuUniversalAbsLogRatio + C_D) * u ^ 3) +
              liuUniversalAbsEuler * C_L * u ^ 3 := by linarith
        _ = liuUniversalAbsEuler * C_L *
              (2 * (liuUniversalAbsLogRatio + C_D) + 1) * u ^ 3 := by ring
    calc
      (2 * liuSelbergAbsoluteLogMoment N + liuSelbergAbsoluteMass N) *
          SingularSeries.liuSingularSeries N ≤
        (liuUniversalAbsEuler * C_L *
            (2 * (liuUniversalAbsLogRatio + C_D) + 1) * u ^ 3) *
          (C_L ^ 3 * u ^ 3) := by
            exact mul_le_mul hBA hS hS0
              (by positivity)
      _ = C * (1 + Real.log (Real.log N)) ^ 6 := by
        dsimp [C, u, t]
        ring
  simpa only [eventually_atTop] using hevent

private theorem wu153_tendsto_one_add_log_log_pow_six_div_log :
    Tendsto
      (fun N : ℕ =>
        (1 + Real.log (Real.log (N : ℝ))) ^ 6 / Real.log (N : ℝ))
      atTop (𝓝 0) := by
  have hlog :
      Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll :
      Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hcore :
      Tendsto
        (fun N : ℕ =>
          Real.log (Real.log (N : ℝ)) ^ 6 / Real.log (N : ℝ))
        atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 6 one_ne_zero).comp hlog
  apply squeeze_zero'
  · filter_upwards [hlog.eventually (eventually_ge_atTop (1 : ℝ))] with N hN
    exact div_nonneg (by positivity) (le_trans zero_le_one hN)
  · filter_upwards [hlog.eventually (eventually_ge_atTop (1 : ℝ)),
      hll.eventually (eventually_ge_atTop (1 : ℝ))] with N hN ht
    have hp :
        (1 + Real.log (Real.log (N : ℝ))) ^ 6 ≤
          64 * Real.log (Real.log (N : ℝ)) ^ 6 := by
      calc
        (1 + Real.log (Real.log (N : ℝ))) ^ 6 ≤
            (2 * Real.log (Real.log (N : ℝ))) ^ 6 := by
          apply pow_le_pow_left₀
          · linarith
          · linarith
        _ = 64 * Real.log (Real.log (N : ℝ)) ^ 6 := by ring
    calc
      (1 + Real.log (Real.log (N : ℝ))) ^ 6 / Real.log (N : ℝ) ≤
          (64 * Real.log (Real.log (N : ℝ)) ^ 6) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right hp (le_trans zero_le_one hN)
      _ = 64 * (Real.log (Real.log (N : ℝ)) ^ 6 / Real.log (N : ℝ)) := by ring
  · simpa using hcore.const_mul (64 : ℝ)

theorem tendsto_liuSelbergEulerError_even :
    Tendsto
      (fun N : ℕ =>
        (2 * liuSelbergAbsoluteLogMoment N + liuSelbergAbsoluteMass N) *
          SingularSeries.liuSingularSeries N / Real.log (N : ℝ))
      (atTop ⊓ 𝓟 {N : ℕ | Even N}) (𝓝 0) := by
  obtain ⟨C, hC, N₀, hbound⟩ :=
    exists_liuSelbergEulerErrorNumerator_le_log_log_pow
  have hmajor :
      Tendsto
        (fun N : ℕ =>
          C * ((1 + Real.log (Real.log (N : ℝ))) ^ 6 /
            Real.log (N : ℝ)))
        atTop (𝓝 0) := by
    simpa using wu153_tendsto_one_add_log_log_pow_six_div_log.const_mul C
  have hlog :
      Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero'
  · rw [eventually_inf_principal]
    filter_upwards [hlog.eventually (eventually_ge_atTop (1 : ℝ))]
      with N hlogN
    intro hNeven
    have hA0 : 0 ≤ liuSelbergAbsoluteMass N := by
      unfold liuSelbergAbsoluteMass
      exact tsum_nonneg fun d => abs_nonneg _
    have hB0 : 0 ≤ liuSelbergAbsoluteLogMoment N := by
      unfold liuSelbergAbsoluteLogMoment
      exact tsum_nonneg fun d =>
        mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg d)
    exact div_nonneg
      (mul_nonneg (by positivity)
        (SingularSeries.liuSingularSeries_pos N).le)
      (le_trans zero_le_one hlogN)
  · rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop N₀,
      hlog.eventually (eventually_ge_atTop (1 : ℝ))]
      with N hN₀ hlogN
    intro hNeven
    calc
      (2 * liuSelbergAbsoluteLogMoment N + liuSelbergAbsoluteMass N) *
            SingularSeries.liuSingularSeries N / Real.log (N : ℝ) ≤
          (C * (1 + Real.log (Real.log N)) ^ 6) /
            Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right (hbound N hN₀ hNeven)
          (le_trans zero_le_one hlogN)
      _ = C * ((1 + Real.log (Real.log (N : ℝ))) ^ 6 /
            Real.log (N : ℝ)) := by ring
  · exact hmajor.mono_left inf_le_left

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: MathlibNt.SieveTheory.Selberg.Liu.LiuSelbergDenominatorAsymptotic

open scoped BigOperators Topology

namespace MathlibNt.SieveTheory.LiuWeight

open Filter Finset

theorem tendsto_log_floor_rpow_div_log (beta : ℝ) (hbeta : 0 < beta) :
    Tendsto (fun N : ℕ =>
      Real.log (Nat.floor ((N : ℝ) ^ beta)) / Real.log (N : ℝ))
      atTop (𝓝 beta) := by
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ beta) atTop atTop :=
    (tendsto_rpow_atTop hbeta).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlower :
      Tendsto (fun N : ℕ => beta - Real.log 2 / Real.log (N : ℝ))
        atTop (𝓝 beta) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog)

  have hbounds : ∀ᶠ N : ℕ in atTop,
      beta - Real.log 2 / Real.log (N : ℝ) ≤
          Real.log (Nat.floor ((N : ℝ) ^ beta)) / Real.log (N : ℝ) ∧
        Real.log (Nat.floor ((N : ℝ) ^ beta)) / Real.log (N : ℝ) ≤ beta := by
    filter_upwards [hpow.eventually (eventually_ge_atTop (2 : ℝ)),
      hlog.eventually (eventually_gt_atTop (0 : ℝ))] with N hNpow hlogN
    have hNne : N ≠ 0 := by
      intro h
      simp [h, Real.zero_rpow hbeta.ne'] at hNpow
      norm_num at hNpow
    have hNpos : (0 : ℝ) < N := by
      exact_mod_cast Nat.pos_of_ne_zero hNne
    have hfloor :
        (N : ℝ) ^ beta / 2 ≤ (Nat.floor ((N : ℝ) ^ beta) : ℝ) := by
      have hhalf : (N : ℝ) ^ beta / 2 ≤ (N : ℝ) ^ beta - 1 := by
        linarith
      exact hhalf.trans (Nat.sub_one_lt_floor ((N : ℝ) ^ beta)).le
    have hfloorpos : (0 : ℝ) < Nat.floor ((N : ℝ) ^ beta) :=
      lt_of_lt_of_le
        (div_pos (lt_of_lt_of_le (by norm_num) hNpow) (by norm_num)) hfloor
    constructor
    · have hpowpos : 0 < (N : ℝ) ^ beta := Real.rpow_pos_of_pos hNpos beta
      have hhalfpos : 0 < (N : ℝ) ^ beta / 2 := div_pos hpowpos (by norm_num)
      have hloglower := Real.log_le_log hhalfpos hfloor
      rw [Real.log_div hpowpos.ne' (by norm_num : (2 : ℝ) ≠ 0),
        Real.log_rpow hNpos] at hloglower
      apply (le_div_iff₀ hlogN).2
      calc
        (beta - Real.log 2 / Real.log (N : ℝ)) * Real.log (N : ℝ) =
            beta * Real.log (N : ℝ) - Real.log 2 := by
              field_simp [hlogN.ne']
        _ ≤ Real.log (Nat.floor ((N : ℝ) ^ beta)) := hloglower
    · have hfloorle :
          (Nat.floor ((N : ℝ) ^ beta) : ℝ) ≤ (N : ℝ) ^ beta :=
        Nat.floor_le (Real.rpow_nonneg hNpos.le beta)
      have hlogupper := Real.log_le_log hfloorpos hfloorle
      rw [Real.log_rpow hNpos] at hlogupper
      exact (div_le_iff₀ hlogN).2 hlogupper
  exact hlower.squeeze' tendsto_const_nhds
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

theorem tendsto_log_paperQSourceCutoff_div_log (epsilon : ℝ)
    (hbeta : 0 < 1 / 4 - epsilon / 2) :
    Tendsto (fun N : ℕ =>
      Real.log (paperQSourceCutoff N epsilon) / Real.log (N : ℝ))
      atTop (𝓝 (1 / 4 - epsilon / 2)) := by
  simpa [paperQSourceCutoff] using
    tendsto_log_floor_rpow_div_log (1 / 4 - epsilon / 2) hbeta

theorem tendsto_liuSelbergDenominator_normalized_even (epsilon : ℝ)
    (hbeta : 0 < 1 / 4 - epsilon / 2) :
    Tendsto (fun N : ℕ =>
      liuSelbergDenominator N epsilon *
          SingularSeries.liuSingularSeries N / Real.log (N : ℝ))
      (atTop ⊓ 𝓟 {N : ℕ | Even N}) (𝓝 ((1 / 4 - epsilon / 2) / 2)) := by
  have hcut := tendsto_log_paperQSourceCutoff_div_log epsilon hbeta
  have hmain :
      Tendsto (fun N : ℕ =>
        (Real.log (paperQSourceCutoff N epsilon) / Real.log (N : ℝ)) / 2)
        (atTop ⊓ 𝓟 {N : ℕ | Even N}) (𝓝 ((1 / 4 - epsilon / 2) / 2)) :=
    (hcut.div_const 2).mono_left inf_le_left
  have hpow :
      Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 - epsilon / 2)) atTop atTop :=
    (tendsto_rpow_atTop hbeta).comp tendsto_natCast_atTop_atTop
  have hdiff :
      Tendsto (fun N : ℕ =>
        (liuSelbergDenominator N epsilon -
            Real.log (paperQSourceCutoff N epsilon) /
              (2 * SingularSeries.liuSingularSeries N)) *
          SingularSeries.liuSingularSeries N / Real.log (N : ℝ))
        (atTop ⊓ 𝓟 {N : ℕ | Even N}) (𝓝 0) := by
    apply squeeze_zero_norm' _ tendsto_liuSelbergEulerError_even
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      hpow.eventually (eventually_ge_atTop (2 : ℝ))] with N hN hNpow
    intro hNeven
    have hR : 2 ≤ paperQSourceCutoff N epsilon := by
      unfold paperQSourceCutoff
      simpa using Nat.floor_mono hNpow
    have hseries : 0 < SingularSeries.liuSingularSeries N :=
      SingularSeries.liuSingularSeries_pos N
    have hlog : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast hN)
    have habs :
        |liuSelbergDenominator N epsilon -
            Real.log (paperQSourceCutoff N epsilon) /
              (2 * SingularSeries.liuSingularSeries N)| ≤
          2 * liuSelbergAbsoluteLogMoment N + liuSelbergAbsoluteMass N := by
      rw [liuSelbergDenominator_eq_sum_Icc hNeven (by omega)]
      exact
        abs_liuSelbergArithmetic_sum_Icc_sub_log_main_le_uniform_reduction
          hNeven (by omega) hR
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hseries,
      abs_of_pos hlog]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right habs hseries.le) hlog.le
  have hsum := hmain.add hdiff
  simpa only [add_zero] using hsum.congr' (by
    filter_upwards [(eventually_ge_atTop (2 : ℕ)).filter_mono inf_le_left]
      with N hN
    have hseries : SingularSeries.liuSingularSeries N ≠ 0 :=
      (SingularSeries.liuSingularSeries_pos N).ne'
    have hlog : Real.log (N : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hN)).ne'
    field_simp
    ring)

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Chen1973.Chen1973Lemma6M2Bound

noncomputable section

open Classical Complex Finset

open scoped BigOperators ArithmeticFunction

namespace AnalyticNumberTheory.LargeSieve

def chen1973Lemma6Eq19Cell (_x L B D level k : ℕ) : Prop :=
  1 ≤ level ∧
    (D < B * 2 ^ k ∨
      (B * 2 ^ k ≤ D ∧ L * 2 ^ level < B * 2 ^ k))

end AnalyticNumberTheory.LargeSieve

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Chen1973.Chen1973Lemma6Equation17ContourShift

noncomputable section

open Classical Complex Finset MeasureTheory Set Filter

open scoped BigOperators ArithmeticFunction Topology

namespace AnalyticNumberTheory.LargeSieve

def chen1973VerticalSection (f : ℂ → ℂ) (σ t : ℝ) : ℂ :=
  f (σ + t * I)

def chen1973HorizontalSection (f : ℂ → ℂ) (β α T : ℝ) : ℂ :=
  (∫ u in β..α, f (u + (-T) * I)) - ∫ u in β..α, f (u + T * I)

end AnalyticNumberTheory.LargeSieve

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFProducerBridgeSmall

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open ArithmeticFunction Finset

open scoped Classical

noncomputable def smallDensityBoundingSieve (P : Finset ℕ) (D ε : ℝ)
    (g : ArithmeticFunction ℝ) (hgm : g.IsMultiplicative)
    (hg : ∀ p ∈ geometricSmallPrimes P D ε, 0 ≤ g p ∧ g p < 1) : BoundingSieve :=
  densityBoundingSieve (geometricSmallPrimes P D ε) (smallPrimes_prime P D ε) g hgm hg

variable (P : Finset ℕ) (D ε : ℝ) (g : ArithmeticFunction ℝ)
  (hgm : g.IsMultiplicative)
  (hg : ∀ p ∈ geometricSmallPrimes P D ε, 0 ≤ g p ∧ g p < 1)

theorem smallDensityBoundingSieve_localProduct {K : ℝ} (hK : 0 ≤ K)
    (hdim : DimensionOneProductBound P g K) :
    let S := smallDensityBoundingSieve P D ε g hgm hg
    ∀ w z : ℝ, 2 ≤ w → w ≤ z →
      (∏ p ∈ S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - S.nu p)⁻¹) ≤
          Real.log z / Real.log w * (1 + K / Real.log w) := by
  exact densityBoundingSieve_localProduct (geometricSmallPrimes P D ε)
    (smallPrimes_prime P D ε) g hgm hg hK
    (dimensionOneProductBound_truncate hdim hK (D ^ (ε ^ 2)))

end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

end
