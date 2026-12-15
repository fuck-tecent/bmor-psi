import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiLayer1RoughCore
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiBoxAssembly
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispDelta2
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispMain
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispS3
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispS2
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1RoughDiag
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case1
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case2A
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case2B
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPart2Assembly

/-!
Path A (`BfiLayer1Rough`):
Complete unconditional Layer 1 reduction (`bfi_part1_of_rough_typeII_bound`), reducing
Part 1 of the frozen BFI 1986 well-factorable `4/7 - ε` theorem (UNCONDITIONAL, ZERO GRH,
arbitrary nonzero signed `a : ℤ`) to `RoughTypeIIBilBoundBfiAt a (min ε (1/100)) A B_L B_P`
where `β` is `P₀`-rough (`P₀ = ⌊(log X)^B_P⌋₊`)!
-/

namespace Bfi47

open Finset ArithmeticFunction Filter
open scoped BigOperators Classical

noncomputable section

private theorem eventually_log_rpow_le_rpow_r (c δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ c ≤ x ^ δ := by
  have ho := (isLittleO_log_rpow_rpow_atTop c hδ).bound zero_lt_one
  filter_upwards [ho, eventually_ge_atTop (Real.exp 2)] with x hx hxe
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)])
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog c),
    Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le δ), one_mul] at hx
  exact hx

private theorem nat_log_nonneg_l (k : ℕ) : 0 ≤ Real.log (k : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0)

private theorem nat_log_monotone_l : Monotone (fun k : ℕ => Real.log (k : ℝ)) := by
  intro k₁ k₂ hle
  rcases eq_or_ne k₁ 0 with rfl | hk₁
  · simpa using nat_log_nonneg_l k₂
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk₁) (by exact_mod_cast hle)

private theorem dirConv_const_mul_left_r (c : ℂ) (f g : ℕ → ℂ) (n : ℕ) :
    dirConv (fun k => c * f k) g n = c * dirConv f g n := by
  unfold dirConv; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private theorem dirConv_const_mul_right_r (c : ℂ) (f g : ℕ → ℂ) (n : ℕ) :
    dirConv f (fun k => c * g k) n = c * dirConv f g n := by
  rw [dirConv_comm, dirConv_const_mul_left_r, dirConv_comm]

set_option maxHeartbeats 800000 in
/-- Complete unconditional Layer 1 reduction for Path A: given `RoughTypeIIBilBoundBfiAt`
for some `B_L ≥ 1` and `B_P ≥ 1` (at `ε' = min ε (1/100)`), Part 1 of the frozen BFI 1986
well-factorable `4/7 - ε` theorem holds unconditionally! -/
theorem bfi_part1_of_rough_typeII_bound (a : ℤ) (ha : a ≠ 0) (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A)
    (hTypeII : ∃ B_L B_P : ℝ, 1 ≤ B_L ∧ 1 ≤ B_P ∧
      RoughTypeIIBilBoundBfiAt a (min ε (1 / 100)) A B_L B_P) :
    ∃ C_bfi : ℝ, 0 < C_bfi ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ),
        3 ≤ x → 1 ≤ Q → Q ≤ x ^ ((4 : ℝ) / 7 - ε) → IsWf Q w →
        |wfSum a x Q w| ≤ C_bfi * x / (Real.log x) ^ A := by
  let ε' : ℝ := min ε (1 / 100)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ 1 / 100 := min_le_right _ _
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  let ε₂ : ℝ := ε' / 2
  have hε₂ : 0 < ε₂ := by dsimp only [ε₂]; positivity
  have hε₂_le : ε₂ ≤ 1 / 100 := by dsimp only [ε₂]; linarith
  obtain ⟨B_L, B_P, hBL1, hBP1, hTII⟩ := hTypeII
  have hBL_pos : 0 < B_L := by linarith
  have hBP_pos : 0 < B_P := by linarith
  let B_L_in : ℝ := 4 * B_L + 4
  have hBLin_pos : 0 < B_L_in := by dsimp only [B_L_in]; positivity
  obtain ⟨C_sm, hCsm, hSmall⟩ := small_product_sum_bound a hε₂ hε₂_le
  obtain ⟨X_ti, hXti_ge, hTypeI⟩ := typeI_rough_sum_bound a (A_out := A + 16) (B_v := A + 6) (B_P := B_P)
    hε₂ hε₂_le (by linarith) (by positivity) hBP1
  obtain ⟨X_mo, hXmo_ge, hMoSW⟩ := hasLogSW_monotone_rough_single (A + 6) B_L_in B_P
    (by positivity) hBLin_pos hBP_pos
  obtain ⟨X_mu, hXmu_ge, hMuSW⟩ := exists_hasLogSW_moebius_rough_single (A + 6) B_L_in B_P
    (by positivity) hBLin_pos hBP_pos
  suffices hε'_res : ∃ C : ℝ, 0 < C ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ),
        3 ≤ x → 1 ≤ Q → Q ≤ x ^ ((4 : ℝ) / 7 - ε') → IsWf Q w →
        |wfSum a x Q w| ≤ C * x / (Real.log x) ^ A by
    obtain ⟨C, hC, hbound⟩ := hε'_res
    refine ⟨C, hC, fun x Q w hx3 hQ1 hQle hw => hbound x Q w hx3 hQ1 ?_ hw⟩
    exact hQle.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  refine wf_of_odd_slice_char_bound a ha ε' A hε' hA ?_
  intro b_bv hb_bv
  obtain ⟨X_tii, hXtii_ge, hTII_b⟩ := hTII b_bv hb_bv
  let X_base : ℝ := max X_tii (max (2 * X_ti) (max (2 * X_mo) (max (2 * X_mu) (Real.exp 20001))))
  have hev : ∀ᶠ x : ℝ in atTop,
      X_base ≤ x ∧
      (x / 2 : ℝ) ≤ (⌊x⌋₊ : ℝ) ∧
      (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2) / (Real.log x) ^ b_bv ∧
      x ^ ((4 : ℝ) / 7 - ε') ≤ (x / 2) ^ ((4 : ℝ) / 7 - ε₂) ∧
      96 * (Real.log x) ^ (A + 5) ≤ 96 * (Real.log (x / 2)) ^ (A + 6) ∧
      (2 : ℝ) ^ (A + 15) ≤ Real.log (x / 2) ∧
      (Nat.log 2 ⌊x⌋₊ + 1 : ℝ) ≤ 2 * Real.log x ∧
      3 * (2 * Real.log x) ^ 4 * ((1 + Real.log x) ^ 2 + 1) ≤ (1 / 2 : ℝ) * (Real.log x) ^ 10 ∧
      4 * (Real.log x) ^ (B_P + A + 7) ≤ (1 / 8 : ℝ) * x ^ ((3 : ℝ) / 7) ∧
      3 * (2 * Real.log x) ^ 4 * (C_sm * (1 + Real.log x) ^ 3) * (Real.log x) ^ (A + 5) ≤
        (1 / 4 : ℝ) * (x / 2) ^ (ε₂ / 50) := by
    have h0 : ∀ᶠ x : ℝ in atTop, X_base ≤ x := eventually_ge_atTop _
    have h1 : ∀ᶠ x : ℝ in atTop, (x / 2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have := Nat.lt_floor_add_one x; linarith
    have h1b : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2) / (Real.log x) ^ b_bv := by
      filter_upwards [eventually_ge_atTop (Real.exp 20),
        eventually_log_rpow_le_rpow_r b_bv ((1 : ℝ) / 2) (by norm_num)] with x hx hle
      have hlog : 0 < Real.log x := by
        have := Real.log_le_log (Real.exp_pos 20) hx; rw [Real.log_exp] at this; linarith
      exact (one_le_div (by positivity)).mpr hle
    have h1c : ∀ᶠ x : ℝ in atTop, x ^ ((4 : ℝ) / 7 - ε') ≤ (x / 2) ^ ((4 : ℝ) / 7 - ε₂) := by
      have ht : Tendsto (fun x : ℝ => x ^ ε₂) atTop atTop := tendsto_rpow_atTop hε₂
      filter_upwards [(tendsto_atTop.mp ht) 2, eventually_ge_atTop (4 : ℝ)] with x hx h4
      have hxpos : 0 < x := by linarith
      have h2pow : (2 : ℝ) ^ ((4 : ℝ) / 7 - ε₂) ≤ 2 := by
        have h1' : (2 : ℝ) ^ ((4 : ℝ) / 7 - ε₂) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        simpa using h1'
      rw [Real.div_rpow hxpos.le (by norm_num), le_div_iff₀ (by positivity)]
      calc x ^ ((4 : ℝ) / 7 - ε') * (2 : ℝ) ^ ((4 : ℝ) / 7 - ε₂)
          ≤ x ^ ((4 : ℝ) / 7 - ε') * x ^ ε₂ := mul_le_mul_of_nonneg_left (h2pow.trans hx) (by positivity)
        _ = x ^ ((4 : ℝ) / 7 - ε₂) := by rw [← Real.rpow_add hxpos]; congr 1; dsimp only [ε₂]; ring
    have h1d : ∀ᶠ x : ℝ in atTop, 96 * (Real.log x) ^ (A + 5) ≤ 96 * (Real.log (x / 2)) ^ (A + 6) := by
      let B0 : ℝ := max 20 ((2 : ℝ) ^ (⌈A + 6⌉₊ + 1))
      filter_upwards [eventually_ge_atTop (Real.exp B0)] with x hx
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos B0) hx
      have hlog : B0 ≤ Real.log x := by rw [← Real.log_exp B0]; exact Real.log_le_log (Real.exp_pos B0) hx
      have hlog20 : 20 ≤ Real.log x := (le_max_left _ _).trans hlog
      have hlog_half : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hxpos.ne' (by norm_num)
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hhalf_pos : 0 < Real.log (x / 2) := by linarith
      have h2pow_le : (2 : ℝ) ^ (A + 5) ≤ Real.log (x / 2) := by
        have h1' : (2 : ℝ) ^ (A + 5) ≤ (2 : ℝ) ^ ((⌈A + 6⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.le_ceil (A + 6)])
        have h2' : (2 : ℝ) ^ ((⌈A + 6⌉₊ : ℕ) : ℝ) = (2 : ℝ) ^ (⌈A + 6⌉₊) := Real.rpow_natCast 2 _
        have h3' : (2 : ℝ) ^ (⌈A + 6⌉₊ + 1) = 2 * (2 : ℝ) ^ (⌈A + 6⌉₊) := by rw [pow_succ']
        have h4' : (2 : ℝ) ^ (⌈A + 6⌉₊ + 1) ≤ Real.log x := (le_max_right _ _).trans hlog
        linarith
      have hstep : (Real.log x) ^ (A + 5) ≤ (Real.log (x / 2)) ^ (A + 6) := by
        calc (Real.log x) ^ (A + 5)
            ≤ (2 * Real.log (x / 2)) ^ (A + 5) := Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
          _ = (2 : ℝ) ^ (A + 5) * (Real.log (x / 2)) ^ (A + 5) := Real.mul_rpow (by norm_num) hhalf_pos.le
          _ ≤ Real.log (x / 2) * (Real.log (x / 2)) ^ (A + 5) := mul_le_mul_of_nonneg_right h2pow_le (by positivity)
          _ = (Real.log (x / 2)) ^ (A + 6) := by
              conv_lhs => lhs; rw [← Real.rpow_one (Real.log (x / 2))]
              rw [← Real.rpow_add hhalf_pos]; congr 1; ring
      exact mul_le_mul_of_nonneg_left hstep (by norm_num)
    have h1e : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ^ (A + 15) ≤ Real.log (x / 2) := by
      filter_upwards [eventually_ge_atTop (2 * Real.exp ((2 : ℝ) ^ (A + 15)))] with x hx
      have hhalf : Real.exp ((2 : ℝ) ^ (A + 15)) ≤ x / 2 := by linarith
      rw [← Real.log_exp ((2 : ℝ) ^ (A + 15))]
      exact Real.log_le_log (Real.exp_pos _) hhalf
    have h4 : ∀ᶠ x : ℝ in atTop, (Nat.log 2 ⌊x⌋₊ + 1 : ℝ) ≤ 2 * Real.log x := by
      filter_upwards [eventually_ge_atTop (Real.exp 20)] with x hx
      have hlog : 20 ≤ Real.log x := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hx
      have hx1 : (1 : ℝ) ≤ x := by linarith [Real.add_one_lt_exp (show (20 : ℝ) ≠ 0 by norm_num)]
      have hX1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hpow : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ x :=
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ (⌊x⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith))
      have hlog_le := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog_le
      have hlog2 : (6 / 10 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have h5 : ∀ᶠ x : ℝ in atTop,
        3 * (2 * Real.log x) ^ 4 * ((1 + Real.log x) ^ 2 + 1) ≤ (1 / 2 : ℝ) * (Real.log x) ^ 10 := by
      filter_upwards [eventually_ge_atTop (Real.exp 200)] with x hx
      have hlog : 200 ≤ Real.log x := by rw [← Real.log_exp 200]; exact Real.log_le_log (Real.exp_pos 200) hx
      have h1l : (1 + Real.log x) ^ 2 + 1 ≤ 5 * (Real.log x) ^ 2 := by nlinarith
      have h610 : 240 * (Real.log x) ^ 6 ≤ (1 / 2 : ℝ) * (Real.log x) ^ 10 := by
        have : (Real.log x) ^ 10 = (Real.log x) ^ 4 * (Real.log x) ^ 6 := by ring
        rw [this]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Real.log x) 6,
          show (480 : ℝ) ≤ (Real.log x) ^ 4 by nlinarith]
      calc 3 * (2 * Real.log x) ^ 4 * ((1 + Real.log x) ^ 2 + 1)
          ≤ 3 * (2 * Real.log x) ^ 4 * (5 * (Real.log x) ^ 2) := by gcongr
        _ = 240 * (Real.log x) ^ 6 := by ring
        _ ≤ (1 / 2 : ℝ) * (Real.log x) ^ 10 := h610
    have h6 : ∀ᶠ x : ℝ in atTop, 4 * (Real.log x) ^ (B_P + A + 7) ≤ (1 / 8 : ℝ) * x ^ ((3 : ℝ) / 7) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (B_P + A + 7) (show (0 : ℝ) < 3 / 7 by norm_num)).bound
        (show (0 : ℝ) < 1 / 32 by norm_num)
      filter_upwards [ho, eventually_ge_atTop (Real.exp 20)] with x hx hx20
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hx20
      have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith [Real.add_one_lt_exp (show (20 : ℝ) ≠ 0 by norm_num)])
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _), Real.norm_of_nonneg (by positivity)] at hx
      linarith only [hx]
    have h7 : ∀ᶠ x : ℝ in atTop,
        3 * (2 * Real.log x) ^ 4 * (C_sm * (1 + Real.log x) ^ 3) * (Real.log x) ^ (A + 5) ≤
          (1 / 4 : ℝ) * (x / 2) ^ (ε₂ / 50) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (A + 12) (show (0 : ℝ) < ε₂ / 50 by positivity)).bound
        (show 0 < (1 / 8 : ℝ) / (384 * C_sm + 1) by positivity)
      filter_upwards [ho, eventually_ge_atTop (Real.exp 20)] with x hx hx20
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hx20
      have hlog : 20 ≤ Real.log x := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hx20
      have hlog_pos : 0 < Real.log x := by linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _), Real.norm_of_nonneg (by positivity)] at hx
      have h2half : (1 / 2 : ℝ) * x ^ (ε₂ / 50) ≤ (x / 2) ^ (ε₂ / 50) := by
        have h1' : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (ε₂ / 50) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        rw [show x / 2 = (1 / 2 : ℝ) * x by ring, Real.mul_rpow (by norm_num) hxpos.le]
        exact mul_le_mul_of_nonneg_right (by simpa using h1') (by positivity)
      have hpow12 : (Real.log x) ^ 7 * (Real.log x) ^ (A + 5) = (Real.log x) ^ (A + 12) := by
        rw [← Real.rpow_natCast (Real.log x) 7, ← Real.rpow_add hlog_pos]; congr 1; push_cast; ring
      have h1l : (1 + Real.log x) ^ 3 ≤ (2 * Real.log x) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      calc 3 * (2 * Real.log x) ^ 4 * (C_sm * (1 + Real.log x) ^ 3) * (Real.log x) ^ (A + 5)
          ≤ 3 * (2 * Real.log x) ^ 4 * (C_sm * (2 * Real.log x) ^ 3) * (Real.log x) ^ (A + 5) := by gcongr
        _ = (384 * C_sm) * ((Real.log x) ^ 7 * (Real.log x) ^ (A + 5)) := by ring
        _ ≤ (384 * C_sm + 1) * (Real.log x) ^ (A + 12) := by rw [hpow12]; nlinarith [show 0 ≤ (Real.log x) ^ (A + 12) by positivity]
        _ ≤ (384 * C_sm + 1) * ((1 / 8 : ℝ) / (384 * C_sm + 1) * x ^ (ε₂ / 50)) :=
            mul_le_mul_of_nonneg_left hx (by positivity)
        _ = (1 / 4 : ℝ) * ((1 / 2 : ℝ) * x ^ (ε₂ / 50)) := by field_simp [show 384 * C_sm + 1 ≠ 0 by positivity]; ring
        _ ≤ (1 / 4 : ℝ) * (x / 2) ^ (ε₂ / 50) := mul_le_mul_of_nonneg_left h2half (by norm_num)
    filter_upwards [h0, h1, h1b, h1c, h1d, h1e, h4, h5, h6, h7]
      with x h0' h1' h1b' h1c' h1d' h1e' h4' h5' h6' h7' using
        ⟨h0', h1', h1b', h1c', h1d', h1e', h4', h5', h6', h7'⟩
  obtain ⟨X_ev, hXev⟩ := eventually_atTop.mp hev
  refine ⟨max X_ev (Real.exp 20001), (Real.exp_le_exp.mpr (by norm_num : (20 : ℝ) ≤ 20001)).trans (le_max_right _ _), ?_⟩
  intro x Q w hx D₀ hD₀Q hQle hw v hv_le χ
  let X : ℕ := ⌊x⌋₊
  obtain ⟨hx_base, hX_ge_half, hD₀_ge1, hQ_shift, hv_shift, h2A15_le, hlog2_le, hpoly_tii, hrough_dom, hpoly_sm⟩ :=
    hXev x ((le_max_left _ _).trans hx)
  have hx_tii : X_tii ≤ x := (le_max_left _ _).trans hx_base
  have hx_ti : 2 * X_ti ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx_base
  have hx_mo : 2 * X_mo ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx_base
  have hx_mu : 2 * X_mu ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hx_base
  have hx_e20001 : Real.exp 20001 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20001) hx_e20001
  have hX_le_x : (X : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (by linarith) hX_ge_half
  have hX_ti : X_ti ≤ (X : ℝ) := (by linarith : X_ti ≤ x / 2).trans hX_ge_half
  have hX_mo : X_mo ≤ (X : ℝ) := (by linarith : X_mo ≤ x / 2).trans hX_ge_half
  have hX_mu : X_mu ≤ (X : ℝ) := (by linarith : X_mu ≤ x / 2).trans hX_ge_half
  have hX_ge4 : 4 ≤ X := by
    have : (4 : ℝ) ≤ x / 2 := by linarith [Real.add_one_lt_exp (show (20001 : ℝ) ≠ 0 by norm_num)]
    exact_mod_cast (this.trans hX_ge_half)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogx_ge : 20001 ≤ Real.log x := by rw [← Real.log_exp 20001]; exact Real.log_le_log (Real.exp_pos 20001) hx_e20001
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlog_half_ge : 20000 ≤ Real.log (x / 2) := by
    rw [Real.log_div hx_pos.ne' (by norm_num)]; linarith [Real.log_two_lt_d9]
  have hlogX_ge20000 : 20000 ≤ Real.log (X : ℝ) := hlog_half_ge.trans (Real.log_le_log (by linarith) hX_ge_half)
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log x := Real.log_le_log hX_pos hX_le_x
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hQ1 : 1 ≤ Q := hD₀_ge1.trans hD₀Q.le
  let P₀ : ℕ := ⌊(Real.log (X : ℝ)) ^ B_P⌋₊
  have hP₀_le : (P₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ B_P := Nat.floor_le (by positivity)
  have hP₀_ge4 : 4 ≤ P₀ := by
    refine Nat.le_floor ?_
    have h1 : (4 : ℝ) ≤ Real.log (X : ℝ) := by linarith
    exact h1.trans (by
      conv_lhs => rw [← Real.rpow_one (Real.log (X : ℝ))]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hBP1)
  set Qv : ℕ := ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊
  have hQv_le_Xpow : (Qv : ℝ) ≤ (X : ℝ) ^ ((4 : ℝ) / 7 - ε₂) := by
    have h2v1 : (1 : ℝ) ≤ ((2 ^ v : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow v 2 (by decide)
    calc (Qv : ℝ) ≤ Q / ((2 ^ v : ℕ) : ℝ) := Nat.floor_le (by positivity)
      _ ≤ Q := div_le_self (by linarith) h2v1
      _ ≤ x ^ ((4 : ℝ) / 7 - ε') := hQle
      _ ≤ (x / 2) ^ ((4 : ℝ) / 7 - ε₂) := hQ_shift
      _ ≤ (X : ℝ) ^ ((4 : ℝ) / 7 - ε₂) := Real.rpow_le_rpow (by linarith) hX_ge_half (by dsimp only [ε₂]; linarith)
  have hQv_le_X : Qv ≤ X := by
    have h1' : (X : ℝ) ^ ((4 : ℝ) / 7 - ε₂) ≤ (X : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hX1 (show (4 : ℝ) / 7 - ε₂ ≤ 1 by dsimp only [ε₂]; linarith)
      rwa [Real.rpow_one] at this
    exact_mod_cast (hQv_le_Xpow.trans h1')
  set S_d := (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ))
  let lam_eff : ℕ → ℝ := fun d' =>
    if d' ∈ Finset.Icc 1 Qv ∧ Odd d' ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ) then w (2 ^ v * d') else 0
  have hlam_eff_le : ∀ d', |lam_eff d'| ≤ 1 := by
    intro d'; dsimp only [lam_eff]; split_ifs with h
    · refine hw.abs_le_one hQ1 (Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (Finset.mem_Icc.mp h.1).1, ?_⟩)
      refine Nat.le_floor ?_
      have hd_le : (d' : ℝ) ≤ Q / ((2 ^ v : ℕ) : ℝ) :=
        (by exact_mod_cast (Finset.mem_Icc.mp h.1).2 : (d' : ℝ) ≤ (Qv : ℝ)).trans (Nat.floor_le (by positivity))
      exact_mod_cast (le_div_iff₀' (by positivity : (0 : ℝ) < ((2 ^ v : ℕ) : ℝ))).mp hd_le
    · simp
  have hSd_all : ∀ F : ℕ → ℂ,
      ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F =
      ∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Nat.Coprime d' a.natAbs),
        (lam_eff d' : ℂ) * centeredErrZ a X d' F := by
    intro F
    have hfilt : S_d = ((Finset.Icc 1 Qv).filter (fun d' => Nat.Coprime d' a.natAbs)).filter
        (fun d' => d' ∈ Finset.Icc 1 Qv ∧ Odd d' ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)) := by
      ext d'; simp only [S_d, Finset.mem_filter]; tauto
    rw [hfilt, Finset.sum_filter]
    exact Finset.sum_congr rfl fun d' _ => by dsimp only [lam_eff]; split_ifs <;> simp
  have hSd_odd : ∀ F : ℕ → ℂ,
      ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F =
      ∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
        (lam_eff d' : ℂ) * centeredErrZ a X d' F := by
    intro F
    have hfilt : S_d = ((Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs)).filter
        (fun d' => d' ∈ Finset.Icc 1 Qv ∧ Odd d' ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)) := by
      ext d'; simp only [S_d, Finset.mem_filter]; tauto
    rw [hfilt, Finset.sum_filter]
    exact Finset.sum_congr rfl fun d' _ => by dsimp only [lam_eff]; split_ifs <;> simp
  -- Step 1: Restrict `Λ` to `P₀`-rough integers via `vonMangoldt_sub_rough_sum_bound`!
  have hRough_drop :
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) -
       ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0)‖ ≤
      (1 / 8 : ℝ) * (x / (Real.log x) ^ (A + 5)) := by
    have hsub :
        (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))) -
        (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0)) =
        ∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Nat.Coprime d' a.natAbs),
          (lam_eff d' : ℂ) * centeredErrZ a X d'
            (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) - if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ d' ∈ S_d,
          (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) -
          (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0) =
          (w (2 ^ v * d') : ℂ) * centeredErrZ a X d'
            (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) - if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0) := fun d' _ => by
        rw [← mul_sub, ← centeredErrZ_sub]
      rw [Finset.sum_congr rfl h1, hSd_all]
    rw [hsub]
    have hbd := vonMangoldt_sub_rough_sum_bound a (X := X) (Q := Qv) (by omega) (by omega : 2 ≤ P₀) χ lam_eff hlam_eff_le
    refine hbd.trans ?_
    have hQv47 : (Qv : ℝ) ≤ x ^ ((4 : ℝ) / 7) :=
      hQv_le_Xpow.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans
        (Real.rpow_le_rpow hX_pos.le hX_le_x (by norm_num)))
    have hP₀x : (P₀ : ℝ) ≤ (Real.log x) ^ B_P :=
      hP₀_le.trans (Real.rpow_le_rpow hlogX_pos.le hlogX_le hBP_pos.le)
    have hpow_comb : (Real.log x) ^ B_P * Real.log x * Real.log x * (Real.log x) ^ (A + 5) =
        (Real.log x) ^ (B_P + A + 7) := by
      have h1 : Real.log x * Real.log x = (Real.log x) ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
      rw [mul_assoc ((Real.log x) ^ B_P), h1, ← Real.rpow_add hlogx_pos, ← Real.rpow_add hlogx_pos]
      congr 1; ring
    have hx_split : x ^ ((4 : ℝ) / 7) * x ^ ((3 : ℝ) / 7) = x := by
      rw [← Real.rpow_add hx_pos]; norm_num
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc 2 * (Qv : ℝ) * (P₀ : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) * (Real.log x) ^ (A + 5)
        ≤ 2 * (x ^ ((4 : ℝ) / 7)) * ((Real.log x) ^ B_P) * (2 * Real.log x) * Real.log x * (Real.log x) ^ (A + 5) := by
          have hlog2R : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 2 * Real.log x := by push_cast; exact hlog2_le
          gcongr
      _ = x ^ ((4 : ℝ) / 7) * (4 * ((Real.log x) ^ B_P * Real.log x * Real.log x * (Real.log x) ^ (A + 5))) := by ring
      _ = x ^ ((4 : ℝ) / 7) * (4 * (Real.log x) ^ (B_P + A + 7)) := by rw [hpow_comb]
      _ ≤ x ^ ((4 : ℝ) / 7) * ((1 / 8 : ℝ) * x ^ ((3 : ℝ) / 7)) := mul_le_mul_of_nonneg_left hrough_dom (by positivity)
      _ = (1 / 8 : ℝ) * (x ^ ((4 : ℝ) / 7) * x ^ ((3 : ℝ) / 7)) := by ring
      _ = (1 / 8 : ℝ) * x := by rw [hx_split]
  -- Step 2: Set up `E_err`, `E_tii`, `L`, `L_in` and call `hb2_two_var_rough_bound` + `hb2_four_var_rough_bound`!
  let E_err : ℝ := C_sm * (X : ℝ) ^ (1 - ε₂ / 50) * (1 + Real.log (X : ℝ)) ^ 3 + x / (Real.log x) ^ (A + 15)
  let E_tii : ℝ := (1 + Real.log (X : ℝ)) ^ 2 * (x / (Real.log x) ^ (A + 15))
  let L : ℝ := (Real.log (X : ℝ)) ^ B_L
  let L_in : ℝ := (Real.log (X : ℝ)) ^ B_L_in
  have hL1 : 1 ≤ L := Real.one_le_rpow (by linarith) hBL_pos.le
  have hLLin : L ≤ L_in := Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [B_L_in]; linarith)
  have hdom_lift : 512 * (1 + Real.log (X : ℝ)) ^ 5 * L ^ 16 ≤ L_in ^ 4 := by
    have h16 : L ^ 16 = (Real.log (X : ℝ)) ^ (16 * B_L) := by
      dsimp only [L]; rw [← Real.rpow_natCast _ 16, ← Real.rpow_mul hlogX_pos.le]; congr 1; push_cast; ring
    have h4 : L_in ^ 4 = (Real.log (X : ℝ)) ^ (16 * B_L) * (Real.log (X : ℝ)) ^ 16 := by
      dsimp only [L_in, B_L_in]
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hlogX_pos.le, ← Real.rpow_natCast (Real.log (X : ℝ)) 16,
        ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
    rw [h16, h4]
    have h1l : (1 + Real.log (X : ℝ)) ^ 5 ≤ (2 * Real.log (X : ℝ)) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
    have h516 : 512 * (2 * Real.log (X : ℝ)) ^ 5 ≤ (Real.log (X : ℝ)) ^ 16 := by
      have h1 : 512 * (2 * Real.log (X : ℝ)) ^ 5 = 16384 * (Real.log (X : ℝ)) ^ 5 := by ring
      have h2 : (Real.log (X : ℝ)) ^ 16 = (Real.log (X : ℝ)) ^ 11 * (Real.log (X : ℝ)) ^ 5 := by ring
      have h3' : (16384 : ℝ) ≤ (Real.log (X : ℝ)) ^ 11 := by
        have : (Real.log (X : ℝ)) ^ 1 ≤ (Real.log (X : ℝ)) ^ 11 := pow_le_pow_right₀ (by linarith) (by decide)
        linarith [pow_one (Real.log (X : ℝ))]
      rw [h1, h2]; gcongr
    calc 512 * (1 + Real.log (X : ℝ)) ^ 5 * (Real.log (X : ℝ)) ^ (16 * B_L)
        ≤ 512 * (2 * Real.log (X : ℝ)) ^ 5 * (Real.log (X : ℝ)) ^ (16 * B_L) := by gcongr
      _ ≤ (Real.log (X : ℝ)) ^ 16 * (Real.log (X : ℝ)) ^ (16 * B_L) := by gcongr
      _ = (Real.log (X : ℝ)) ^ (16 * B_L) * (Real.log (X : ℝ)) ^ 16 := mul_comm _ _
  have hhv_X : ((2 ^ v : ℕ) : ℝ) ≤ 96 * (Real.log (X : ℝ)) ^ (A + 6) :=
    hv_le.trans (hv_shift.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (Real.log_le_log (by linarith) hX_ge_half) (by positivity)) (by norm_num)))
  have hTypeI_log_cmp : (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 16) ≤ x / (Real.log x) ^ (A + 15) := by
    have hlog_ratio : Real.log x ≤ 2 * Real.log (X : ℝ) := by
      have h1 : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx_pos.ne' (by norm_num)
      have h2 : Real.log (x / 2) ≤ Real.log (X : ℝ) := Real.log_le_log (by linarith) hX_ge_half
      linarith [Real.log_two_lt_d9]
    have hpow_le : (Real.log x) ^ (A + 15) ≤ (Real.log (X : ℝ)) ^ (A + 16) := by
      have h2le : (2 : ℝ) ^ (A + 15) ≤ Real.log (X : ℝ) :=
        h2A15_le.trans (Real.log_le_log (by linarith) hX_ge_half)
      calc (Real.log x) ^ (A + 15)
          ≤ (2 * Real.log (X : ℝ)) ^ (A + 15) := Real.rpow_le_rpow hlogx_pos.le hlog_ratio (by positivity)
        _ = (2 : ℝ) ^ (A + 15) * (Real.log (X : ℝ)) ^ (A + 15) := Real.mul_rpow (by norm_num) hlogX_pos.le
        _ ≤ Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 15) := mul_le_mul_of_nonneg_right h2le (by positivity)
        _ = (Real.log (X : ℝ)) ^ (A + 16) := by
            conv_lhs => lhs; rw [← Real.rpow_one (Real.log (X : ℝ))]
            rw [← Real.rpow_add hlogX_pos]; congr 1; ring
    exact div_le_div₀ hx_pos.le hX_le_x (by positivity) hpow_le
  have hCallSmall : ∀ (Y_raw : ℕ) (F : ℕ → ℂ),
      (Y_raw : ℝ) ≤ 64 * (X : ℝ) ^ (1 - ε₂ / 40) →
      (∀ n, Y_raw < n → F n = 0) →
      (∀ n, ‖F n‖ ≤ (n.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ))) →
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F‖ ≤ E_err := by
    intro Y_raw F hYpow hFsupp hFnorm
    let F_tr : ℕ → ℂ := fun n => if n ≤ X then F n else 0
    have hcongr : ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F =
        ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F_tr :=
      Finset.sum_congr rfl fun d' _ => by
        congr 1; exact centeredErrZ_congr fun n hn => by dsimp only [F_tr]; rw [ite_eq_left (Finset.mem_Icc.mp hn).2]
    rw [hcongr, hSd_all]
    have hQ47 : (Qv : ℝ) ≤ (X : ℝ) ^ ((4 : ℝ) / 7) :=
      hQv_le_Xpow.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    have h1 := hSmall X (min X Y_raw) Qv F_tr lam_eff (by omega) (min_le_left _ _) hQv_le_X
      ((by exact_mod_cast min_le_right X Y_raw : ((min X Y_raw : ℕ) : ℝ) ≤ (Y_raw : ℝ)).trans hYpow) hQ47
      (fun n hn => by
        dsimp only [F_tr]; split_ifs with hXle
        · exact hFsupp n (by omega)
        · rfl)
      (fun n => by
        dsimp only [F_tr]; split_ifs
        · exact hFnorm n
        · rw [norm_zero]; positivity) hlam_eff_le
    exact h1.trans (by dsimp only [E_err]; linarith [show 0 ≤ x / (Real.log x) ^ (A + 15) by positivity])
  have hCallTypeI : ∀ (M K₁ K₂ : ℕ) (α : ℕ → ℂ) (wt : ℕ → ℝ),
      M ≤ X → 1 ≤ K₁ → K₂ ≤ X →
      (M : ℝ) ≤ 64 * (X : ℝ) ^ ((3 : ℝ) / 7 + ε₂ / 4) →
      (∀ m, m ∉ Finset.Icc 1 M → α m = 0) →
      (∀ m, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 2 * (1 + Real.log (X : ℝ))) →
      (∀ k, 0 ≤ wt k) → Monotone wt → wt K₂ ≤ 1 + Real.log (X : ℝ) →
      ‖∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
        (lam_eff d' : ℂ) * centeredErrZ a X d'
          (dirConv α (fun k => if k ∈ Finset.Icc K₁ K₂ ∧ IsRough P₀ k then χ (k : ZMod (2 ^ v)) * (wt k : ℂ) else 0))‖ ≤ E_err := by
    intro M K₁ K₂ α wt hMX hK₁ hK₂ hMpow hαs hαn hwn hwm hwK₂
    have hTI := hTypeI v X Qv M K₁ K₂ P₀ χ α wt lam_eff hX_ti hQv_le_X hMX hK₁ hK₂
      (by omega : 2 ≤ P₀) hP₀_le hhv_X hMpow hQv_le_Xpow hαs hαn hwn hwm hwK₂ hlam_eff_le
    exact (hTI.trans hTypeI_log_cmp).trans (by
      dsimp only [E_err]; linarith [show 0 ≤ C_sm * (X : ℝ) ^ (1 - ε₂ / 50) * (1 + Real.log (X : ℝ)) ^ 3 by positivity])
  have hCallTII : ∀ (M₁ K₁ : ℕ) (α_raw β_raw : ℕ → ℂ),
      1 ≤ M₁ → 1 ≤ K₁ →
      (X : ℝ) ^ ((1 : ℝ) / 3 - ε' / 40) ≤ (K₁ : ℝ) →
      (K₁ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) →
      (X : ℝ) ^ (1 - ε' / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
      M₁ * K₁ ≤ X →
      (∀ m, m ∉ Finset.Icc M₁ (8 * M₁) → α_raw m = 0) →
      (∀ m, ‖α_raw m‖ ≤ (1 + Real.log (X : ℝ)) * (m.divisors.card : ℝ) ^ 2) →
      (∀ k, k ∉ Finset.Icc K₁ (8 * K₁) → β_raw k = 0) →
      (∀ k, ‖β_raw k‖ ≤ (1 + Real.log (X : ℝ)) * (k.divisors.card : ℝ) ^ 2) →
      (∀ k, ¬ IsRough P₀ k → β_raw k = 0) →
      HasLogSW K₁ L β_raw →
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv α_raw β_raw)‖ ≤ E_tii := by
    intro M₁ K₁ α_raw β_raw hM₁ hK₁ hK_lo hK_hi hMK_lo hMK_hi hαs hαn hβs hβn hβr hβsw
    let sR : ℝ := 1 + Real.log (X : ℝ)
    have hsR_ge1 : 1 ≤ sR := by dsimp only [sR]; linarith
    have hsR_pos : 0 < sR := by linarith
    let invS : ℂ := ((sR⁻¹ : ℝ) : ℂ)
    have hinvS_norm : ‖invS‖ ≤ 1 := by
      dsimp only [invS]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsR_pos)]
      exact inv_le_one_of_one_le₀ hsR_ge1
    let α' : ℕ → ℂ := fun m => invS * α_raw m
    let β' : ℕ → ℂ := fun k => invS * β_raw k
    have hscale_conv : ∀ n, dirConv α_raw β_raw n = ((sR ^ 2 : ℝ) : ℂ) * dirConv α' β' n := by
      intro n; dsimp only [α', β']; rw [dirConv_const_mul_left_r, dirConv_const_mul_right_r]
      have h1 : ((sR ^ 2 : ℝ) : ℂ) * (invS * (invS * dirConv α_raw β_raw n)) =
          (((sR ^ 2 * sR⁻¹ * sR⁻¹ : ℝ)) : ℂ) * dirConv α_raw β_raw n := by dsimp only [invS]; push_cast; ring
      have h2 : sR ^ 2 * sR⁻¹ * sR⁻¹ = 1 := by field_simp [hsR_pos.ne']
      rw [h1, h2, Complex.ofReal_one, one_mul]
    have hsum_scale :
        ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv α_raw β_raw) =
        ((sR ^ 2 : ℝ) : ℂ) * ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv α' β') := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d' _ => ?_
      rw [centeredErrZ_congr (fun n _ => hscale_conv n), centeredErrZ_const_mul]; ring
    rw [hsum_scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg sR)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg sR)
    exact hTII_b x Q w hx_tii hD₀Q hQle hw v hv_le M₁ (8 * M₁) K₁ (8 * K₁) α' β'
      hM₁ (by omega) le_rfl hK₁ (by omega) le_rfl hK_lo hK_hi hMK_lo hMK_hi
      (fun m hm => by dsimp only [α']; rw [hαs m hm, mul_zero])
      (fun m _ => by
        dsimp only [α', invS]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsR_pos)]
        calc sR⁻¹ * ‖α_raw m‖ ≤ sR⁻¹ * (sR * (m.divisors.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hαn m) (by positivity)
          _ = (m.divisors.card : ℝ) ^ 2 := by field_simp [hsR_pos.ne'])
      (fun k hk => by dsimp only [β']; rw [hβs k hk, mul_zero])
      (fun k _ => by
        dsimp only [β', invS]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsR_pos)]
        calc sR⁻¹ * ‖β_raw k‖ ≤ sR⁻¹ * (sR * (k.divisors.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hβn k) (by positivity)
          _ = (k.divisors.card : ℝ) ^ 2 := by field_simp [hsR_pos.ne'])
      (fun k hk => by dsimp only [β']; rw [hβr k hk, mul_zero])
      (hβsw.scale hinvS_norm)
  have hSW_log : ∀ i : ℕ, 2 ^ i ≤ X → (X : ℝ) ^ ((1 : ℝ) / 10) ≤ ((2 ^ i : ℕ) : ℝ) →
      HasLogSW (2 ^ i) L_in (dyadRestrict X i (fun k => if IsRough P₀ k then χ (k : ZMod (2 ^ v)) * (Real.log (k : ℝ) : ℂ) else 0)) := by
    intro i hiX hbig
    have hA1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
    have hAB : 2 ^ i ≤ min X (2 ^ (i + 1) - 1) := le_min hiX (by rw [pow_succ']; omega)
    have hB2H : min X (2 ^ (i + 1) - 1) ≤ 2 * 2 ^ i := by
      have : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
      exact (min_le_right _ _).trans (by omega)
    have hBX : min X (2 ^ (i + 1) - 1) ≤ X := min_le_left _ _
    have hwB : Real.log ((min X (2 ^ (i + 1) - 1) : ℕ) : ℝ) ≤ 1 + Real.log (X : ℝ) := by
      have h1 : 0 < min X (2 ^ (i + 1) - 1) := by omega
      have := Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast hBX : ((min X (2 ^ (i + 1) - 1) : ℕ) : ℝ) ≤ (X : ℝ)); linarith
    refine hasLogSW_congr_r (fun k => ?_)
      (hMoSW X v (2 ^ i) (2 ^ i) (min X (2 ^ (i + 1) - 1)) P₀ χ (fun k => Real.log (k : ℝ))
        hX_mo hhv_X hbig hA1 hAB hB2H hBX (by omega : 2 ≤ P₀) hP₀_le nat_log_nonneg_l nat_log_monotone_l hwB)
    rw [dyadRestrict_eq_ite_Icc_r]
    by_cases h1 : k ∈ Finset.Icc (2 ^ i) (min X (2 ^ (i + 1) - 1)) <;> by_cases h2 : IsRough P₀ k <;>
      simp only [h1, h2, and_self, and_false, false_and, ite_true, ite_false]
  have hSW_one : ∀ i : ℕ, 2 ^ i ≤ X → (X : ℝ) ^ ((1 : ℝ) / 10) ≤ ((2 ^ i : ℕ) : ℝ) →
      HasLogSW (2 ^ i) L_in (dyadRestrict X i (fun k => if IsRough P₀ k then χ (k : ZMod (2 ^ v)) else 0)) := by
    intro i hiX hbig
    have hA1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
    have hAB : 2 ^ i ≤ min X (2 ^ (i + 1) - 1) := le_min hiX (by rw [pow_succ']; omega)
    have hB2H : min X (2 ^ (i + 1) - 1) ≤ 2 * 2 ^ i := by
      have : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
      exact (min_le_right _ _).trans (by omega)
    have hsw := hMoSW X v (2 ^ i) (2 ^ i) (min X (2 ^ (i + 1) - 1)) P₀ χ (fun _ => (1 : ℝ))
      hX_mo hhv_X hbig hA1 hAB hB2H (min_le_left _ _) (by omega : 2 ≤ P₀) hP₀_le (fun _ => zero_le_one) monotone_const (by linarith)
    refine hasLogSW_congr_r (fun k => ?_) hsw
    rw [dyadRestrict_eq_ite_Icc_r]
    by_cases h1 : k ∈ Finset.Icc (2 ^ i) (min X (2 ^ (i + 1) - 1)) <;> by_cases h2 : IsRough P₀ k <;>
      simp only [h1, h2, and_self, and_false, false_and, ite_true, ite_false, Complex.ofReal_one, mul_one]
  have hSW_mu : ∀ i : ℕ, 2 ^ i ≤ Nat.sqrt X → (X : ℝ) ^ ((1 : ℝ) / 10) ≤ ((2 ^ i : ℕ) : ℝ) →
      HasLogSW (2 ^ i) L_in (dyadRestrict (Nat.sqrt X) i
        (fun k => if IsRough P₀ k then χ (k : ZMod (2 ^ v)) *
          (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ) else 0)) := by
    intro i hisq hbig
    have hA1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
    have hAB : 2 ^ i ≤ min (Nat.sqrt X) (2 ^ (i + 1) - 1) := le_min hisq (by rw [pow_succ']; omega)
    have hB2H : min (Nat.sqrt X) (2 ^ (i + 1) - 1) ≤ 2 * 2 ^ i := by
      have : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
      exact (min_le_right _ _).trans (by omega)
    refine hasLogSW_congr_r (fun k => ?_)
      (hMuSW X v (2 ^ i) (2 ^ i) (min (Nat.sqrt X) (2 ^ (i + 1) - 1)) P₀ χ
        hX_mu hhv_X hbig hA1 hAB hB2H ((min_le_left _ _).trans (Nat.sqrt_le_self X)) hP₀_ge4 hP₀_le)
    rw [dyadRestrict_eq_ite_Icc_r]
    by_cases h1 : k ∈ Finset.Icc (2 ^ i) (min (Nat.sqrt X) (2 ^ (i + 1) - 1)) <;> by_cases h2 : IsRough P₀ k
    · have hk_sq : k ≤ Nat.sqrt X := (Finset.mem_Icc.mp h1).2.trans (min_le_left _ _)
      have htm : Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k = (moebius k : ℝ) := by
        change (if k ≤ Nat.sqrt X then (moebius k : ℝ) else 0) = _; rw [ite_eq_left hk_sq]
      simp only [h1, h2, and_self, ite_true, htm, Complex.ofReal_intCast]
    · simp only [h1, h2, and_false, ite_true, ite_false]
    · simp only [h1, h2, false_and, ite_false]
    · simp only [h1, h2, and_false, ite_false]
  have hTerm2 := hb2_two_var_rough_bound hX_ge4 hε' hε'_le hL1 hLLin
    (by dsimp only [E_err]; positivity) (by dsimp only [E_tii]; positivity)
    S_d w lam_eff χ hSd_odd hCallSmall hCallTypeI hCallTII hSW_mu
  have hTerm4 := hb2_four_var_rough_bound hX_ge4 hε' hε'_le hL1 hLLin hdom_lift
    (by dsimp only [E_err]; positivity) (by dsimp only [E_tii]; positivity)
    S_d w lam_eff χ hSd_odd hCallSmall hCallTypeI hCallTII hSW_log hSW_one hSW_mu
  -- Combine via `isRough_twisted_vonMangoldt_eq_hbTwo`!
  let fLogR : ℕ → ℂ := fun k => if IsRough P₀ k then χ (k : ZMod (2 ^ v)) * (Real.log (k : ℝ) : ℂ) else 0
  let fOneR : ℕ → ℂ := fun k => if IsRough P₀ k then χ (k : ZMod (2 ^ v)) else 0
  let fMuR : ℕ → ℂ := fun k => if IsRough P₀ k then χ (k : ZMod (2 ^ v)) *
    (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ) else 0
  have hhb_eq :
      ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0) =
      2 * (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv fLogR fMuR)) -
      (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv (dirConv fLogR fMuR) (dirConv fOneR fMuR))) := by
    have hpt : ∀ d' ∈ S_d,
        (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0) =
        2 * ((w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv fLogR fMuR)) -
        ((w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv (dirConv fLogR fMuR) (dirConv fOneR fMuR))) := by
      intro d' _
      have hc := centeredErrZ_congr (a := a) (X := X) (d := d')
        (fun n hn => isRough_twisted_vonMangoldt_eq_hbTwo (P₀ := P₀) (Finset.mem_Icc.mp hn).2 χ)
      rw [hc, centeredErrZ_sub, centeredErrZ_const_mul]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  let LX : ℕ := Nat.log 2 X + 1
  have hLX_le : (LX : ℝ) ≤ 2 * Real.log x := by dsimp only [LX]; push_cast; exact hlog2_le
  have hLX_ge1 : (1 : ℝ) ≤ (LX : ℝ) := by dsimp only [LX]; exact_mod_cast Nat.succ_pos _
  have hLX24 : (LX : ℝ) ^ 2 ≤ (LX : ℝ) ^ 4 := pow_le_pow_right₀ hLX_ge1 (by decide)
  have hLX4 : (LX : ℝ) ^ 4 ≤ (2 * Real.log x) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hLX_le 4
  have hRough_bd :
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0)‖ ≤
      (3 / 4 : ℝ) * (x / (Real.log x) ^ (A + 5)) := by
    rw [hhb_eq]
    have hcomb : ‖2 * (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv fLogR fMuR)) -
          (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv (dirConv fLogR fMuR) (dirConv fOneR fMuR)))‖ ≤
        3 * (LX : ℝ) ^ 4 * (C_sm * (X : ℝ) ^ (1 - ε₂ / 50) * (1 + Real.log (X : ℝ)) ^ 3) +
        3 * (LX : ℝ) ^ 4 * (((1 + Real.log (X : ℝ)) ^ 2 + 1) * (x / (Real.log x) ^ (A + 15))) := by
      have h1 := norm_sub_le (2 * ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv fLogR fMuR))
        (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv (dirConv fLogR fMuR) (dirConv fOneR fMuR)))
      rw [norm_mul, Complex.norm_ofNat] at h1
      have hnn : 0 ≤ E_err + E_tii := by dsimp only [E_err, E_tii]; positivity
      have h2 : 2 * ((LX : ℝ) ^ 2 * (E_err + E_tii)) ≤ 2 * ((LX : ℝ) ^ 4 * (E_err + E_tii)) := by gcongr
      have heq : 3 * (LX : ℝ) ^ 4 * (E_err + E_tii) =
          3 * (LX : ℝ) ^ 4 * (C_sm * (X : ℝ) ^ (1 - ε₂ / 50) * (1 + Real.log (X : ℝ)) ^ 3) +
          3 * (LX : ℝ) ^ 4 * (((1 + Real.log (X : ℝ)) ^ 2 + 1) * (x / (Real.log x) ^ (A + 15))) := by
        dsimp only [E_err, E_tii]; ring
      linarith only [h1, h2, hTerm2, hTerm4, heq]
    have hPartA : 3 * (LX : ℝ) ^ 4 * (C_sm * (X : ℝ) ^ (1 - ε₂ / 50) * (1 + Real.log (X : ℝ)) ^ 3) ≤
        (1 / 4 : ℝ) * (x / (Real.log x) ^ (A + 5)) := by
      have hX_split : (X : ℝ) ^ (1 - ε₂ / 50) = (X : ℝ) / (X : ℝ) ^ (ε₂ / 50) := by rw [Real.rpow_sub hX_pos, Real.rpow_one]
      have hhalf_X : (x / 2) ^ (ε₂ / 50) ≤ (X : ℝ) ^ (ε₂ / 50) := Real.rpow_le_rpow (by linarith) hX_ge_half (by positivity)
      have h1l : (1 + Real.log (X : ℝ)) ^ 3 ≤ (1 + Real.log x) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      have hXeps_pos : (0 : ℝ) < (X : ℝ) ^ (ε₂ / 50) := by positivity
      have hpowA_pos : (0 : ℝ) < (Real.log x) ^ (A + 5) := by positivity
      calc 3 * (LX : ℝ) ^ 4 * (C_sm * (X : ℝ) ^ (1 - ε₂ / 50) * (1 + Real.log (X : ℝ)) ^ 3)
          = (3 * (LX : ℝ) ^ 4 * (C_sm * (1 + Real.log (X : ℝ)) ^ 3) * (Real.log x) ^ (A + 5)) /
              (X : ℝ) ^ (ε₂ / 50) * ((X : ℝ) / (Real.log x) ^ (A + 5)) := by
            rw [hX_split]; field_simp [hXeps_pos.ne', hpowA_pos.ne']
        _ ≤ (3 * (2 * Real.log x) ^ 4 * (C_sm * (1 + Real.log x) ^ 3) * (Real.log x) ^ (A + 5)) /
              (X : ℝ) ^ (ε₂ / 50) * (x / (Real.log x) ^ (A + 5)) := by gcongr
        _ ≤ ((1 / 4 : ℝ) * (X : ℝ) ^ (ε₂ / 50)) / (X : ℝ) ^ (ε₂ / 50) * (x / (Real.log x) ^ (A + 5)) := by
            have hnum : 3 * (2 * Real.log x) ^ 4 * (C_sm * (1 + Real.log x) ^ 3) * (Real.log x) ^ (A + 5) ≤
                (1 / 4 : ℝ) * (X : ℝ) ^ (ε₂ / 50) := hpoly_sm.trans (mul_le_mul_of_nonneg_left hhalf_X (by norm_num))
            gcongr
        _ = (1 / 4 : ℝ) * (x / (Real.log x) ^ (A + 5)) := by field_simp [hXeps_pos.ne']
    have hPartB : 3 * (LX : ℝ) ^ 4 * (((1 + Real.log (X : ℝ)) ^ 2 + 1) * (x / (Real.log x) ^ (A + 15))) ≤
        (1 / 2 : ℝ) * (x / (Real.log x) ^ (A + 5)) := by
      have h1l : (1 + Real.log (X : ℝ)) ^ 2 + 1 ≤ (1 + Real.log x) ^ 2 + 1 := by
        have hle1 : 1 + Real.log (X : ℝ) ≤ 1 + Real.log x := by linarith only [hlogX_le]
        have hnn1 : 0 ≤ 1 + Real.log (X : ℝ) := by linarith only [hlogX_pos]
        have := pow_le_pow_left₀ hnn1 hle1 2; linarith only [this]
      have hcoef : 3 * (LX : ℝ) ^ 4 * ((1 + Real.log (X : ℝ)) ^ 2 + 1) ≤ (1 / 2 : ℝ) * (Real.log x) ^ 10 :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hLX4 (by norm_num)) h1l (by positivity) (by positivity)).trans hpoly_tii
      have hpow15 : (Real.log x) ^ (A + 15) = (Real.log x) ^ 10 * (Real.log x) ^ (A + 5) := by
        rw [← Real.rpow_natCast (Real.log x) 10, ← Real.rpow_add hlogx_pos]; congr 1; push_cast; ring
      have h10_ne : (Real.log x) ^ 10 ≠ 0 := by positivity
      calc 3 * (LX : ℝ) ^ 4 * (((1 + Real.log (X : ℝ)) ^ 2 + 1) * (x / (Real.log x) ^ (A + 15)))
          = (3 * (LX : ℝ) ^ 4 * ((1 + Real.log (X : ℝ)) ^ 2 + 1)) * (x / (Real.log x) ^ (A + 15)) := by ring
        _ ≤ ((1 / 2 : ℝ) * (Real.log x) ^ 10) * (x / (Real.log x) ^ (A + 15)) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (1 / 2 : ℝ) * (x / (Real.log x) ^ (A + 5)) := by rw [hpow15]; field_simp [h10_ne]
    linarith only [hcomb, hPartA, hPartB]
  -- Combine `hRough_drop` (`1/8`) + `hRough_bd` (`3/4`) ≤ `1`!
  have htri :
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))‖ ≤
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) -
       ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0)‖ +
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0)‖ := by
    simpa [sub_add_cancel] using norm_add_le
      (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) -
       ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0))
      (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0))
  linarith only [htri, hRough_drop, hRough_bd, show (0 : ℝ) ≤ x / (Real.log x) ^ (A + 5) by positivity]

end
end Bfi47

/-!
Part 1 Final Assembly (`BfiPart1Assembly`):
Combines ALL verified Part 1 layers unconditionally (ZERO GRH, arbitrary nonzero signed `a : ℤ`):
1. `stage1S1_sub_M1_rough_diag_bound` (`BfiS1RoughDiag`), `stage1S1GoodPar_sub_M1GoodPar_approx`
   (`BfiS1Trunc`), and the three Kuznetsov spectral cases (`BfiS1Case1`, `BfiS1Case2A`, `BfiS1Case2B`),
2. `stage1S2Bfi_sub_M3_bound` (`BfiDispS2`), `stage1S3Bfi_sub_M3_bound` (`BfiDispS3`),
   `main_term_diff_bound_bfi` (`BfiDispMain`), and `delta2_box_bound_bfi` (`BfiDispDelta2`),
3. `typeII_of_separated_box_bound_pred_at` (`BfiBoxAssembly`) and
   `bfi_part1_of_rough_typeII_bound` (`BfiLayer1Rough`)
to prove **`bfi_part1_theorem`** (Bombieri–Friedlander–Iwaniec 1986 well-factorable level `4/7 - ε`)!
-/

namespace Bfi47

open Finset ArithmeticFunction Filter
open scoped FourierTransform SchwartzMap BigOperators Classical

noncomputable section

private theorem stage1S1GoodParBfi_scale {a : ℤ} {M₁ C₀ K₁ K₂ : ℕ} {Dset Rset : Finset ℕ}
    {γr : ℕ → ℝ} {β : ℕ → ℂ} {P_k1 : ℕ → Prop} {c : ℝ} :
    stage1S1GoodParBfi a M₁ C₀ Dset Rset γr K₁ K₂ (fun k => (c : ℂ) * β k) P_k1 =
      ((c ^ 2 : ℝ) : ℂ) * stage1S1GoodParBfi a M₁ C₀ Dset Rset γr K₁ K₂ β P_k1 := by
  unfold stage1S1GoodParBfi
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [← mul_assoc, mul_comm ((c ^ 2 : ℝ) : ℂ) _, mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
  split_ifs
  · simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_pow]; ring
  · rw [mul_zero]

private theorem stage1M1GoodParBfi_scale {M₁ C₀ K₁ K₂ : ℕ} {Dset Rset : Finset ℕ}
    {γr : ℕ → ℝ} {β : ℕ → ℂ} {P_k1 : ℕ → Prop} {c : ℝ} :
    stage1M1GoodParBfi M₁ C₀ Dset Rset γr K₁ K₂ (fun k => (c : ℂ) * β k) P_k1 =
      ((c ^ 2 : ℝ) : ℂ) * stage1M1GoodParBfi M₁ C₀ Dset Rset γr K₁ K₂ β P_k1 := by
  unfold stage1M1GoodParBfi
  rw [mul_left_comm ((c ^ 2 : ℝ) : ℂ) ((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0)]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ => ?_
  dsimp only
  rw [mul_left_comm ((c ^ 2 : ℝ) : ℂ)]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
  split_ifs
  · simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_pow]; ring
  · rw [mul_zero]

set_option maxHeartbeats 1200000 in
/-- Complete unconditional `P₀`-rough separated 2-fold box bound (`SeparatedBoxBoundBfiPred`)
for ANY `A_box ≥ 1`, with `B_P = 4 * A_box + 20001` and `B_L = 4 * A_box + 450`! -/
theorem separated_box_bound_rough_bfi {a : ℤ} {ε A_box : ℝ}
    (ha : a ≠ 0) (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) (hA : 1 ≤ A_box) :
    let B_P : ℝ := 4 * A_box + 20001
    let B_L : ℝ := 4 * A_box + 450
    SeparatedBoxBoundBfiPred (fun X k => IsRough ⌊(Real.log (X : ℝ)) ^ B_P⌋₊ k) a ε A_box B_L := by
  intro B_P B_L
  let η : ℝ := ε / 1000
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨Cdiv, hCdiv_pos, hDiv⟩ := exists_divisors_card_le_rpow (η := η) hη
  -- Collect all component thresholds `X₀`:
  obtain ⟨X_d2, _, hDelta2⟩ := delta2_box_bound_bfi a ε A_box B_L hε hε_le hA (by dsimp only [B_L]; linarith only [hA])
  obtain ⟨X_mt, _, hMainDiff⟩ := main_term_diff_bound_bfi a ε (2 * A_box + 202) B_L hε hε_le
    (by linarith only [hA]) (by dsimp only [B_L]; linarith only [hA])
  obtain ⟨X_s3, _, hS3⟩ := stage1S3Bfi_sub_M3_bound (a := a) hε hε_le
  obtain ⟨X_s2, _, hS2⟩ := stage1S2Bfi_sub_M3_bound ha hε hε_le
  obtain ⟨X_rd, _, hRoughDiag⟩ := stage1S1_sub_M1_rough_diag_bound (a := a) hε hε_le hA
  obtain ⟨X_tr, _, hS1Trunc⟩ := stage1S1GoodPar_sub_M1GoodPar_approx ha hε hε_le
  obtain ⟨X_c1, _, hCase1⟩ := stage1S1TruncPerGCoprime_case1_bound ha hε hε_le
  obtain ⟨X_c2a, _, hCase2A⟩ := stage1S1TruncPerGCoprime_case2A_bound ha hε hε_le
  obtain ⟨X_c2b, _, hCase2B⟩ := stage1S1TruncPerGCoprime_case2B_bound ha hε hε_le
  let X_all : ℝ := max X_d2 (max X_mt (max X_s3 (max X_s2 (max X_rd (max X_tr (max X_c1 (max X_c2a (max X_c2b (Real.exp 2000)))))))))
  have hev : ∀ᶠ x : ℝ in atTop,
      X_all ≤ x ∧
      Cdiv ^ 4 * (1 + Real.log x) * (Real.log x) ^ (2 * A_box + 200) ≤ (1 / 64 : ℝ) * x ^ (3 * ε / 500) ∧
      ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤ (1 / 32 : ℝ) * (Real.log x) ^ 2 ∧
      2 * x ^ ((4 : ℝ) / 7 - ε) ≤ x := by
    have h0 : ∀ᶠ x : ℝ in atTop, X_all ≤ x := eventually_ge_atTop _
    have h1 : ∀ᶠ x : ℝ in atTop,
        Cdiv ^ 4 * (1 + Real.log x) * (Real.log x) ^ (2 * A_box + 200) ≤ (1 / 64 : ℝ) * x ^ (3 * ε / 500) := by
      let K1 : ℝ := 2 * Cdiv ^ 4
      have hK1 : 0 < K1 := by dsimp only [K1]; positivity
      have ho := (isLittleO_log_rpow_rpow_atTop (2 * A_box + 201) (show (0 : ℝ) < 3 * ε / 500 by positivity)).bound
        (show 0 < (1 / 64 : ℝ) / K1 by positivity)
      filter_upwards [ho, eventually_ge_atTop (Real.exp 2000)] with x hx hx2000
      have hlogx : 2000 ≤ Real.log x := by rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hx2000
      have hlog_pos : 0 < Real.log x := by linarith only [hlogx]
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2000) hx2000
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _), Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hx
      have hsplit : (Real.log x) * (Real.log x) ^ (2 * A_box + 200) = (Real.log x) ^ (2 * A_box + 201) := by
        nth_rw 1 [← Real.rpow_one (Real.log x)]
        rw [← Real.rpow_add hlog_pos]; congr 1; ring
      calc Cdiv ^ 4 * (1 + Real.log x) * (Real.log x) ^ (2 * A_box + 200)
          ≤ Cdiv ^ 4 * (2 * Real.log x) * (Real.log x) ^ (2 * A_box + 200) := by gcongr; linarith only [hlogx]
        _ = K1 * ((Real.log x) * (Real.log x) ^ (2 * A_box + 200)) := by dsimp only [K1]; ring
        _ = K1 * (Real.log x) ^ (2 * A_box + 201) := by rw [hsplit]
        _ ≤ K1 * ((1 / 64 : ℝ) / K1 * x ^ (3 * ε / 500)) := mul_le_mul_of_nonneg_left hx hK1.le
        _ = (1 / 64 : ℝ) * x ^ (3 * ε / 500) := by field_simp [hK1.ne']
    have h2 : ∀ᶠ x : ℝ in atTop, ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤ (1 / 32 : ℝ) * (Real.log x) ^ 2 := by
      have ht : Tendsto (fun x : ℝ => (Real.log x) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_log_atTop
      filter_upwards [ht.eventually_ge_atTop (32 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖)] with x hx
      linarith only [hx]
    have h3 : ∀ᶠ x : ℝ in atTop, 2 * x ^ ((4 : ℝ) / 7 - ε) ≤ x := by
      filter_upwards [eventually_ge_atTop (Real.exp 2000)] with x hx
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2000) hx
      have hx1 : 1 ≤ x := by linarith only [Real.add_one_le_exp (2000 : ℝ), hx]
      have h2_le : (2 : ℝ) ≤ x ^ ((3 : ℝ) / 7) := by
        have h1' : (Real.exp 2000) ^ ((3 : ℝ) / 7) ≤ x ^ ((3 : ℝ) / 7) := Real.rpow_le_rpow (Real.exp_pos 2000).le hx (by norm_num)
        rw [← Real.exp_mul] at h1'
        have h2e : (2 : ℝ) ≤ Real.exp (2000 * ((3 : ℝ) / 7)) := by
          linarith only [Real.add_one_le_exp (2000 * ((3 : ℝ) / 7))]
        exact h2e.trans h1'
      calc 2 * x ^ ((4 : ℝ) / 7 - ε) ≤ x ^ ((3 : ℝ) / 7) * x ^ ((4 : ℝ) / 7) :=
            mul_le_mul h2_le (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity) (by positivity)
        _ = x := by rw [← Real.rpow_add hxpos, show (3 : ℝ) / 7 + 4 / 7 = 1 by norm_num, Real.rpow_one]
    filter_upwards [h0, h1, h2, h3] with x h0 h1 h2 h3 using ⟨h0, h1, h2, h3⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨max X₀ (Real.exp 2000), le_max_right _ _, ?_⟩
  intro X hX M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
    hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi
    α β γd γr _hα_supp hα_tau _hβ_supp hβ_tau hβ_rough hβ_sw hγd hγr
  obtain ⟨hX_all, hPow_dom, hF0_dom, h2X47_le⟩ := hX₀ (X : ℝ) ((le_max_left _ _).trans hX)
  have hX_d2 : X_d2 ≤ (X : ℝ) := (le_max_left _ _).trans hX_all
  have hX_mt : X_mt ≤ (X : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hX_all
  have hX_s3 : X_s3 ≤ (X : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX_all
  have hX_s2 : X_s2 ≤ (X : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hX_all
  have hX_rd : X_rd ≤ (X : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hX_all
  have hX_tr : X_tr ≤ (X : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hX_all
  have hX_c1 : X_c1 ≤ (X : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))).trans hX_all
  have hX_c2a : X_c2a ≤ (X : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))).trans hX_all
  have hX_c2b : X_c2b ≤ (X : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))))).trans hX_all
  have hX_exp : Real.exp 2000 ≤ (X : ℝ) := (le_max_right _ _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith only [Real.add_one_le_exp (2000 : ℝ), hX_exp]
  have hlogX_2000 : (2000 : ℝ) ≤ Real.log (X : ℝ) := by rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hX_exp
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_2000]
  have hK₂X : K₂ ≤ X := (Nat.le_mul_of_pos_left K₂ (by omega : 0 < M₂)).trans hMK_hi
  have hM₂X : M₂ ≤ X := (Nat.le_mul_of_pos_right M₂ (by omega : 0 < K₂)).trans hMK_hi
  have hR₂X : R₂ ≤ X := by
    have h1 : ((D₂ * R₂ : ℕ) : ℝ) ≤ (X : ℝ) := hDR_hi.trans h2X47_le
    have h2 : D₂ * R₂ ≤ X := by exact_mod_cast h1
    exact (Nat.le_mul_of_pos_left R₂ (by omega : 0 < D₂)).trans h2
  set Dset := (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs)
  set Rset := (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs)
  set Gset := (Finset.Icc 1 R₂).filter (fun g => Odd g ∧ Nat.Coprime g a.natAbs)
  set P₀ : ℕ := ⌊(Real.log (X : ℝ)) ^ B_P⌋₊
  have hP₀_ge : (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (4 * A_box + 20000) ≤ (P₀ : ℝ) := by
    have hsplit : (Real.log (X : ℝ)) ^ B_P = (Real.log (X : ℝ)) * (Real.log (X : ℝ)) ^ (4 * A_box + 20000) := by
      have h1 : (Real.log (X : ℝ)) ^ B_P = (Real.log (X : ℝ)) ^ (1 : ℝ) * (Real.log (X : ℝ)) ^ (4 * A_box + 20000) := by
        dsimp only [B_P]; rw [← Real.rpow_add hlogX_pos]; congr 1; ring
      rwa [Real.rpow_one] at h1
    have hge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (4 * A_box + 20000) :=
      Real.one_le_rpow (by linarith only [hlogX_2000]) (by linarith only [hA])
    have hlt := Nat.lt_floor_add_one ((Real.log (X : ℝ)) ^ B_P)
    dsimp only [P₀]
    nlinarith only [hsplit, hge1, hlt, hlogX_2000]
  have hP₀3 : 3 ≤ P₀ := by
    have hge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (4 * A_box + 20000) :=
      Real.one_le_rpow (by linarith only [hlogX_2000]) (by linarith only [hA])
    have hge2 : (4 : ℝ) ≤ (Real.log (X : ℝ)) ^ B_P := by
      have hsplit : (Real.log (X : ℝ)) ^ B_P = (Real.log (X : ℝ)) * (Real.log (X : ℝ)) ^ (4 * A_box + 20000) := by
        have h1 : (Real.log (X : ℝ)) ^ B_P = (Real.log (X : ℝ)) ^ (1 : ℝ) * (Real.log (X : ℝ)) ^ (4 * A_box + 20000) := by
          dsimp only [B_P]; rw [← Real.rpow_add hlogX_pos]; congr 1; ring
        rwa [Real.rpow_one] at h1
      nlinarith only [hsplit, hge1, hlogX_2000]
    exact (by norm_num : 3 ≤ 4).trans (Nat.le_floor hge2)
  -- Split `boxCenteredErrZ = delta1TermZ + delta2TermZ`!
  have hsplit_d12 :
      (∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * boxCenteredErrZ a (d * r) M₁ M₂ K₁ K₂ α β) =
      (∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta1TermZ a d r M₁ M₂ K₁ K₂ α β) +
      (∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun r hr => ?_
    have hd1 : 1 ≤ d := hD₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hr1 : 1 ≤ r := hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    rw [boxCenteredErrZ_eq_delta1_add_delta2 hd1 hr1, mul_add]
  -- Bound `Δ_2` directly via `delta2_box_bound_bfi`!
  have hD2_bd : ‖∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β‖ ≤
      (1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box) := by
    have hrew : (∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β) =
        ∑ d ∈ Dset, ∑ r ∈ Rset, (γd d : ℂ) * (γr r : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β := by
      simp only [Complex.ofReal_mul]
    rw [hrew]
    exact hDelta2 X M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ hX_d2 hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
      hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hDR_hi α β γd γr hα_tau hβ_tau hβ_sw hγd hγr
  -- Normalize `β` by `C_β := Cdiv^2 * X^(2*η)` for the power-saving components (`S3`, `S2`, `S1Good - M1Good`)!
  let C_β : ℝ := Cdiv ^ 2 * (X : ℝ) ^ (2 * η)
  have hCβ_pos : 0 < C_β := by dsimp only [C_β]; positivity
  let β_norm (k : ℕ) : ℂ := ((C_β⁻¹ : ℝ) : ℂ) * β k
  have hβ_eq : β = fun k => (C_β : ℂ) * β_norm k := by
    ext k; dsimp only [β_norm]; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hCβ_pos.ne', Complex.ofReal_one, one_mul]
  have hβ_norm1 : ∀ k ∈ Finset.Icc K₁ K₂, ‖β_norm k‖ ≤ 1 := fun k hk => by
    have hk1 : 1 ≤ k := hK₁.trans (Finset.mem_Icc.mp hk).1
    have hkX : (k : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2.trans hK₂X
    have hτ : (k.divisors.card : ℝ) ≤ Cdiv * (X : ℝ) ^ η :=
      (hDiv k hk1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hkX hη.le) hCdiv_pos.le)
    have hβk : ‖β k‖ ≤ C_β := by
      calc ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2 := hβ_tau k hk
        _ ≤ (Cdiv * (X : ℝ) ^ η) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hτ 2
        _ = Cdiv ^ 2 * ((X : ℝ) ^ η) ^ 2 := mul_pow _ _ 2
        _ = C_β := by
            dsimp only [C_β]; rw [← Real.rpow_natCast ((X : ℝ) ^ η) 2, ← Real.rpow_mul hXpos.le]; ring_nf
    dsimp only [β_norm]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hCβ_pos)]
    exact (inv_mul_le_one₀ hCβ_pos).mpr hβk
  have hCβ_sq : C_β ^ 2 = Cdiv ^ 4 * (X : ℝ) ^ (ε / 250) := by
    dsimp only [C_β, η]
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((X : ℝ) ^ (2 * (ε / 1000))) 2, ← Real.rpow_mul hXpos.le]
    congr 2; push_cast; ring
  have hCβ_save_100 : C_β ^ 2 * ((1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100))) ≤
      (1 / 64 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
    rw [hCβ_sq]
    have hexp : (X : ℝ) ^ (ε / 250) * (X : ℝ) ^ (-(ε / 100)) = ((X : ℝ) ^ (3 * ε / 500))⁻¹ := by
      rw [← Real.rpow_add hXpos, show ε / 250 + -(ε / 100) = -(3 * ε / 500) by ring, Real.rpow_neg hXpos.le]
    calc Cdiv ^ 4 * (X : ℝ) ^ (ε / 250) * ((1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100)))
        = (Cdiv ^ 4 * (1 + Real.log (X : ℝ))) * ((X : ℝ) ^ (ε / 250) * (X : ℝ) ^ (-(ε / 100))) := by ring
      _ = (Cdiv ^ 4 * (1 + Real.log (X : ℝ))) / (X : ℝ) ^ (3 * ε / 500) := by rw [hexp, ← div_eq_mul_inv]
      _ ≤ (1 / 64 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact hPow_dom
  have hCβ_save_40 : C_β ^ 2 * (X : ℝ) ^ (-(ε / 40)) ≤ (1 / 64 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
    have h1 : (X : ℝ) ^ (-(ε / 40)) ≤ (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100)) := by
      have hl1 : (1 : ℝ) ≤ 1 + Real.log (X : ℝ) := by linarith only [hlogX_2000]
      have hx_le : (X : ℝ) ^ (-(ε / 40)) ≤ (X : ℝ) ^ (-(ε / 100)) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
      nlinarith only [hl1, hx_le, Real.rpow_pos_of_pos hXpos (-(ε / 100))]
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg C_β)).trans hCβ_save_100
  -- Component 1: `‖stage1S1Bfi - stage1M1Bfi‖ ≤ (1 / 32) * (M₁ K₁² / D₁) / (log X)^(2 A_box + 200)`!
  have hS1_M1_bd : ‖stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β‖ ≤
      (1 / 32 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
    have hRD := hRoughDiag X P₀ hX_rd hP₀3 hP₀_ge M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
      hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hDR_hi
      β γr hβ_tau hβ_rough hγr
    have hGood_par : stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β =
        ((C_β ^ 2 : ℝ) : ℂ) *
          (stage1S1GoodParBfi a M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd -
           stage1M1GoodParBfi M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd) := by
      rw [stage1S1Good_eq_GoodPar_of_rough hP₀3 hK₁ Dset Rset γr β hβ_rough,
        stage1M1Good_eq_GoodPar_of_rough hP₀3 hK₁ Dset Rset γr β hβ_rough,
        hβ_eq, stage1S1GoodParBfi_scale, stage1M1GoodParBfi_scale, ← mul_sub]
    have hTrunc := hS1Trunc X hX_tr M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
      hM₁ hM hM₂ hK₁ hK hK₂ hK_hi hMK_lo hMK_hi hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hDR_hi
      β_norm γr Odd 2 hβ_norm1 hγr
    have hPerG : ∀ g ∈ Gset,
        let L_g : ℝ := (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (g : ℝ)
        let H_g : ℕ := ⌊(8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊
        ‖stage1S1TruncPerG a M₁ 2 g H_g Dset Rset γr K₁ K₂ β_norm Odd‖ ≤
          (1 / 128 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 100)) / (g : ℝ) := by
      intro g hg L_g H_g
      rw [stage1S1TruncPerG_eq_coprime a hK₁]
      have hX20_100 : (X : ℝ) ^ (-(ε / 20)) ≤ (X : ℝ) ^ (-(ε / 100)) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
      by_cases hK1 : (K₁ : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 7)
      · exact (hCase1 X hX_c1 M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK1 hMK_lo hMK_hi
          hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi β_norm γr hβ_norm1 hγr g hg).trans (by gcongr)
      · push Not at hK1
        by_cases hK2 : (K₁ : ℝ) ≤ (X : ℝ) ^ ((49 : ℝ) / 100)
        · exact (hCase2A X hX_c2a M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ hM₁ hM hM₂ hK₁ hK hK₂ hK1.le hK2 hMK_lo hMK_hi
            hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi β_norm γr hβ_norm1 hγr g hg).trans (by gcongr)
        · push Not at hK2
          exact hCase2B X hX_c2b M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ hM₁ hM hM₂ hK₁ hK hK₂ hK2.le hK_hi hMK_lo hMK_hi
            hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi β_norm γr hβ_norm1 hγr g hg
    have hSumG :
        ‖∑ g ∈ Gset,
          let L_g : ℝ := (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (g : ℝ)
          let H_g : ℕ := ⌊(8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊
          stage1S1TruncPerG a M₁ 2 g H_g Dset Rset γr K₁ K₂ β_norm Odd‖ ≤
        (1 / 64 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100)) := by
      have hinvG : (∑ g ∈ Gset, (1 / (g : ℝ))) ≤ 1 + Real.log (X : ℝ) := by
        have hsub : Gset ⊆ Finset.Icc 1 R₂ := Finset.filter_subset _ _
        have h1 : (∑ g ∈ Gset, (1 / (g : ℝ))) ≤ ∑ g ∈ Finset.Icc 1 R₂, (1 / (g : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        have h2 := sum_inv_Icc_le_one_add_log (hR₁.trans hR)
        have hlogR : Real.log (R₂ : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (by exact_mod_cast (hR₁.trans hR)) (by exact_mod_cast hR₂X)
        linarith only [h1, h2, hlogR]
      calc _ ≤ ∑ g ∈ Gset, ((1 / 128 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 100)) / (g : ℝ)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hPerG)
        _ = ((1 / 128 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 100))) * ∑ g ∈ Gset, (1 / (g : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
        _ ≤ ((1 / 128 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 100))) * (1 + Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hinvG (by positivity)
        _ ≤ _ := by
            have hnn : 0 ≤ (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100)) := by positivity
            linarith only [hnn]
    have hGood_norm_bd :
        ‖stage1S1GoodParBfi a M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd -
         stage1M1GoodParBfi M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd‖ ≤
        (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * ((1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100))) := by
      have hX40_100 : (X : ℝ) ^ (-(ε / 40)) ≤ (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100)) := by
        have hl1 : (1 : ℝ) ≤ 1 + Real.log (X : ℝ) := by linarith only [hlogX_2000]
        have hx_le : (X : ℝ) ^ (-(ε / 40)) ≤ (X : ℝ) ^ (-(ε / 100)) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
        nlinarith only [hl1, hx_le, Real.rpow_pos_of_pos hXpos (-(ε / 100))]
      have htri : ‖stage1S1GoodParBfi a M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd -
            stage1M1GoodParBfi M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd‖ ≤
          ‖(stage1S1GoodParBfi a M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd -
            stage1M1GoodParBfi M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd) -
            ∑ g ∈ Gset,
              let L_g : ℝ := (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (g : ℝ)
              let H_g : ℕ := ⌊(8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊
              stage1S1TruncPerG a M₁ 2 g H_g Dset Rset γr K₁ K₂ β_norm Odd‖ +
          ‖∑ g ∈ Gset,
            let L_g : ℝ := (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (g : ℝ)
            let H_g : ℕ := ⌊(8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊
            stage1S1TruncPerG a M₁ 2 g H_g Dset Rset γr K₁ K₂ β_norm Odd‖ := by
        set A_t := stage1S1GoodParBfi a M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd -
            stage1M1GoodParBfi M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd
        set B_t := ∑ g ∈ Gset,
            let L_g : ℝ := (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (g : ℝ)
            let H_g : ℕ := ⌊(8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊
            stage1S1TruncPerG a M₁ 2 g H_g Dset Rset γr K₁ K₂ β_norm Odd
        calc ‖A_t‖ = ‖(A_t - B_t) + B_t‖ := by congr 1; ring
          _ ≤ ‖A_t - B_t‖ + ‖B_t‖ := norm_add_le _ _
      have hnn : 0 ≤ (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * ((1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100))) := by positivity
      have hT1 : (1 / 64 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 40)) ≤
          (1 / 64 : ℝ) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * ((1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100)))) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX40_100 (by positivity)) (by norm_num)
      linarith only [htri, hTrunc, hSumG, hT1, hnn]
    have hGood_bd :
        ‖stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β‖ ≤
        (1 / 64 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
      rw [hGood_par, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg C_β)]
      calc C_β ^ 2 * ‖stage1S1GoodParBfi a M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd -
              stage1M1GoodParBfi M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd‖
          ≤ C_β ^ 2 * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * ((1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100)))) :=
            mul_le_mul_of_nonneg_left hGood_norm_bd (sq_nonneg C_β)
        _ = (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (C_β ^ 2 * ((1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100)))) := by ring
        _ ≤ (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * ((1 / 64 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)) :=
            mul_le_mul_of_nonneg_left hCβ_save_100 (by positivity)
        _ = _ := by ring
    have hsplit_g : stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β =
        ((stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β) -
         (stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β)) +
        (stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β) := by ring
    dsimp only at hRD
    calc ‖stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β‖
        = ‖((stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β) -
            (stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β)) +
          (stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β)‖ :=
          congrArg norm hsplit_g
      _ ≤ ‖(stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β) -
            (stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β)‖ +
          ‖stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β‖ :=
          norm_add_le _ _
      _ ≤ (1 / 64 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) +
          (1 / 64 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
          exact add_le_add hRD hGood_bd
      _ = (1 / 32 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by ring
  -- Component 2: `2 * ‖stage1S2Bfi - stage1M3Bfi‖ ≤ (1 / 32) * (M₁ K₁² / D₁) / (log X)^(2 A_box + 200)`!
  have hS2_M3_bd : 2 * ‖stage1S2Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β‖ ≤
      (1 / 32 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
    have hsc : stage1S2Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β =
        ((C_β ^ 2 : ℝ) : ℂ) * (stage1S2Bfi a M₁ Dset Rset γr K₁ K₂ β_norm - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β_norm) := by
      rw [hβ_eq, stage1S2Bfi_scale, stage1M3Bfi_scale, ← mul_sub]
    have hb := hS2 X hX_s2 M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ hM₁ hM hM₂ hK₁ hK hK₂ hK_hi hMK_lo hMK_hi
      hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_hi β_norm γr hβ_norm1 hγr
    rw [hsc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg C_β)]
    calc 2 * (C_β ^ 2 * ‖stage1S2Bfi a M₁ Dset Rset γr K₁ K₂ β_norm - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β_norm‖)
        ≤ 2 * (C_β ^ 2 * ((1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 40)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (sq_nonneg C_β)) (by norm_num)
      _ = (1 / 8 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (C_β ^ 2 * (X : ℝ) ^ (-(ε / 40))) := by ring
      _ ≤ (1 / 8 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * ((1 / 64 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)) :=
          mul_le_mul_of_nonneg_left hCβ_save_40 (by positivity)
      _ = (1 / 512 : ℝ) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)) := by ring
      _ ≤ (1 / 32 : ℝ) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  -- Component 3: `‖stage1S3Bfi - stage1M3Bfi‖ ≤ (1 / 32) * (M₁ K₁² / D₁) / (log X)^(2 A_box + 200)`!
  have hS3_M3_bd : ‖stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β‖ ≤
      (1 / 32 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
    have hsc : stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β =
        ((C_β ^ 2 : ℝ) : ℂ) * (stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ β_norm - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β_norm) := by
      rw [hβ_eq, stage1S3Bfi_scale, stage1M3Bfi_scale, ← mul_sub]
    have hb := hS3 X hX_s3 M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ hM₁ hM hM₂ hK₁ hK hK₂ hK_hi hMK_lo
      hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hDR_hi β_norm γr hβ_norm1 hγr
    rw [hsc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg C_β)]
    calc C_β ^ 2 * ‖stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ β_norm - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β_norm‖
        ≤ C_β ^ 2 * ((1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 40))) :=
          mul_le_mul_of_nonneg_left hb (sq_nonneg C_β)
      _ = (1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (C_β ^ 2 * (X : ℝ) ^ (-(ε / 40))) := by ring
      _ ≤ (1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * ((1 / 64 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)) :=
          mul_le_mul_of_nonneg_left hCβ_save_40 (by positivity)
      _ = (1 / 1024 : ℝ) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)) := by ring
      _ ≤ (1 / 32 : ℝ) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  -- Component 4: `‖stage1M1Bfi - stage1M3Bfi‖ ≤ (1 / 32) * (M₁ K₁² / D₁) / (log X)^(2 A_box + 200)`!
  have hM1_M3_bd : ‖stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β‖ ≤
      (1 / 32 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
    rw [stage1M1Bfi_sub_stage1M3Bfi_eq, norm_mul, norm_mul, Complex.norm_natCast]
    have hmt := hMainDiff X K₁ K₂ D₁ D₂ R₁ R₂ hX_mt hK₁ hK hK₂ hK₂X hD₁ hD hD₂ hR₁ hR hR₂ hR₂X hD_hi β γr hβ_tau hβ_sw hγr
    have hsplit_log : (Real.log (X : ℝ)) ^ (2 * A_box + 202) =
        (Real.log (X : ℝ)) ^ (2 : ℕ) * (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
      rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos,
        show (2 * A_box + 202 : ℝ) = ((2 : ℕ) : ℝ) + (2 * A_box + 200) by push_cast; ring]
    calc (M₁ : ℝ) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * ‖mainTermDiffSumBfi Dset Rset γr K₁ K₂ β‖
        ≤ (M₁ : ℝ) * ((1 / 32 : ℝ) * (Real.log (X : ℝ)) ^ 2) *
            (((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 202)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hF0_dom (Nat.cast_nonneg _)) hmt (norm_nonneg _) (by positivity)
      _ = (1 / 32 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
          rw [hsplit_log]; field_simp [hlogX_pos.ne', (show (D₁ : ℝ) ≠ 0 by positivity),
            (Real.rpow_pos_of_pos hlogX_pos (2 * A_box + 200)).ne']
  -- Combine all 4 components into `stage1EnergyBfi` and take Cauchy–Schwarz for `Δ_1`!
  have hEn_bd : stage1EnergyBfi a M₁ Dset Rset γr K₁ K₂ β ≤
      (1 / 8 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
    have hcomp := stage1EnergyBfi_le_components a M₁ Dset Rset γr K₁ K₂ β
    set Q_en : ℝ := (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)
    have hQ : (1 / 32 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) = (1 / 32 : ℝ) * Q_en := by
      dsimp only [Q_en]; ring
    have hQ8 : (1 / 8 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) = (1 / 8 : ℝ) * Q_en := by
      dsimp only [Q_en]; ring
    rw [hQ] at hS1_M1_bd hS2_M3_bd hS3_M3_bd hM1_M3_bd
    rw [hQ8]
    linarith only [hcomp, hS1_M1_bd, hS2_M3_bd, hS3_M3_bd, hM1_M3_bd]
  have hD1_bd : ‖∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta1TermZ a d r M₁ M₂ K₁ K₂ α β‖ ≤
      (1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box) := by
    have hsq := norm_sum_delta1_sq_le_stage1Energy_bfi (a := a) (K₁ := K₁) (K₂ := K₂)
      hM₁ hM hM₂ Dset Rset α β γd γr hα_tau hγd
    have hDcard : (Dset.card : ℝ) ≤ 2 * (D₁ : ℝ) := by
      have : Dset.card ≤ 2 * D₁ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast this
    have hlog2M : 1 + Real.log (2 * (M₁ : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
      have h2M_le : 2 * (M₁ : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 (hM.trans hM₂X)
      have hlg := Real.log_le_log (by positivity : (0 : ℝ) < 2 * (M₁ : ℝ)) h2M_le
      rw [Real.log_mul (by norm_num) hXpos.ne'] at hlg
      linarith only [hlg, Real.log_two_lt_d9, hlogX_2000]
    have hMK_X : (M₁ : ℝ) * (K₁ : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul hM hK).trans hMK_hi
    have hlog_pow : (Real.log (X : ℝ)) ^ (2 * A_box + 200) =
        (Real.log (X : ℝ)) ^ (16 : ℕ) * (Real.log (X : ℝ)) ^ (184 : ℕ) * ((Real.log (X : ℝ)) ^ A_box) ^ 2 := by
      rw [← Real.rpow_natCast (Real.log (X : ℝ)) 16, ← Real.rpow_natCast (Real.log (X : ℝ)) 184,
        ← Real.rpow_natCast ((Real.log (X : ℝ)) ^ A_box) 2, ← Real.rpow_mul hlogX_pos.le,
        ← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos,
        show (2 * A_box + 200 : ℝ) = ((16 : ℕ) : ℝ) + ((184 : ℕ) : ℝ) + A_box * ((2 : ℕ) : ℝ) by push_cast; ring]
    have h2_16 : (1 / 2 : ℝ) * (2 : ℝ) ^ 16 / (Real.log (X : ℝ)) ^ (184 : ℕ) ≤ 1 / 16 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (2000 : ℝ) ^ (184 : ℕ) ≤ (Real.log (X : ℝ)) ^ (184 : ℕ) := pow_le_pow_left₀ (by norm_num) hlogX_2000 184
      have h2 : (2000 : ℝ) ^ (2 : ℕ) ≤ (2000 : ℝ) ^ (184 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
      nlinarith only [h1, h2]
    have hsq_le : ‖∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta1TermZ a d r M₁ M₂ K₁ K₂ α β‖ ^ 2 ≤
        ((1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box)) ^ 2 := by
      have hlogM_nn : 0 ≤ 1 + Real.log (2 * (M₁ : ℝ)) := by
        have : (1 : ℝ) ≤ 2 * (M₁ : ℝ) := by
          have : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
          linarith only [this]
        linarith only [Real.log_nonneg this]
      calc ‖∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta1TermZ a d r M₁ M₂ K₁ K₂ α β‖ ^ 2
          ≤ (Dset.card : ℝ) * (2 * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) ^ 16) *
              stage1EnergyBfi a M₁ Dset Rset γr K₁ K₂ β := hsq
        _ ≤ (2 * (D₁ : ℝ)) * (2 * (M₁ : ℝ) * (2 * Real.log (X : ℝ)) ^ 16) *
              ((1 / 8 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)) := by
            have h1 : (Dset.card : ℝ) * (2 * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) ^ 16) ≤
                (2 * (D₁ : ℝ)) * (2 * (M₁ : ℝ) * (2 * Real.log (X : ℝ)) ^ 16) :=
              mul_le_mul hDcard (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogM_nn hlog2M 16) (by positivity))
                (by positivity) (by positivity)
            exact mul_le_mul h1 hEn_bd
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (dispPhi_nonneg _) (sq_nonneg _))
              (by positivity)
        _ = ((1 / 2 : ℝ) * (2 : ℝ) ^ 16 / (Real.log (X : ℝ)) ^ (184 : ℕ)) *
              (((M₁ : ℝ) * (K₁ : ℝ)) ^ 2 / ((Real.log (X : ℝ)) ^ A_box) ^ 2) := by
            rw [mul_pow, hlog_pow]
            field_simp [(show (D₁ : ℝ) ≠ 0 by positivity), hlogX_pos.ne',
              (Real.rpow_pos_of_pos hlogX_pos A_box).ne']; ring
        _ ≤ (1 / 16 : ℝ) * ((X : ℝ) ^ 2 / ((Real.log (X : ℝ)) ^ A_box) ^ 2) := by
            exact mul_le_mul h2_16
              (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hMK_X 2) (sq_nonneg _))
              (by positivity) (by norm_num)
        _ = ((1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box)) ^ 2 := by ring
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity)))
  -- Final triangle inequality: `1/4 + 1/4 ≤ 1`!
  have hrew_fin : (∑ d ∈ Dset, ∑ r ∈ Rset, (γd d : ℂ) * (γr r : ℂ) * boxCenteredErrZ a (d * r) M₁ M₂ K₁ K₂ α β) =
      ∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * boxCenteredErrZ a (d * r) M₁ M₂ K₁ K₂ α β := by
    simp only [Complex.ofReal_mul]
  rw [hrew_fin, hsplit_d12]
  have htri := norm_add_le
    (∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta1TermZ a d r M₁ M₂ K₁ K₂ α β)
    (∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β)
  have hnn : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A_box := by positivity
  linarith only [htri, hD1_bd, hD2_bd, hnn]

/-- **Part 1 of the frozen theorem (BFI 1986, Acta Math., Well-Factorable Level `4/7 - ε`, UNCONDITIONAL!)**:
For all `ε > 0`, `A > 0`, and nonzero `a : ℤ`, there exists `C_bfi > 0` such that for all
`3 ≤ x`, `1 ≤ Q ≤ x^(4/7 - ε)`, and any well-factorable weight `w` of level `Q`:
`|wfSum a x Q w| ≤ C_bfi * x / (Real.log x)^A`! -/
theorem bfi_part1_theorem (a : ℤ) (ha : a ≠ 0) (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A) :
    ∃ C_bfi : ℝ, 0 < C_bfi ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ),
        3 ≤ x → 1 ≤ Q → Q ≤ x ^ ((4 : ℝ) / 7 - ε) → IsWf Q w →
        |wfSum a x Q w| ≤ C_bfi * x / (Real.log x) ^ A := by
  refine bfi_part1_of_rough_typeII_bound a ha ε A hε hA ?_
  let ε' : ℝ := min ε (1 / 100)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ 1 / 100 := min_le_right _ _
  let A_box : ℝ := ((12 * (⌈A⌉₊ + 2500) + ⌈A⌉₊ + 40 : ℕ) : ℝ)
  have hAbox : 1 ≤ A_box := by dsimp only [A_box]; exact_mod_cast (by omega : 1 ≤ 12 * (⌈A⌉₊ + 2500) + ⌈A⌉₊ + 40)
  let B_P : ℝ := 4 * A_box + 20001
  have hBP1 : 1 ≤ B_P := by dsimp only [B_P]; linarith only [hAbox]
  let B_L : ℝ := 4 * A_box + 450
  have hBL1 : 1 ≤ B_L := by dsimp only [B_L]; linarith only [hAbox]
  obtain ⟨B_L', hBL'1, hTII⟩ :=
    typeII_of_separated_box_bound_pred_at
      (fun X k => IsRough ⌊(Real.log (X : ℝ)) ^ B_P⌋₊ k) a ha ε' A hε' hε'_le hA
      ⟨B_L, hBL1, separated_box_bound_rough_bfi ha hε' hε'_le hAbox⟩
  exact ⟨B_L', B_P, hBL'1, hBP1, hTII⟩

end
end Bfi47

theorem Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution : (letI := Classical.propDecidable;
(∀ (ε A : ℝ), 0 < ε → 0 < A →
  ∀ (a : ℤ), a ≠ 0 →
    ∃ C_bfi : ℝ, 0 < C_bfi ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ),
        3 ≤ x → 1 ≤ Q → Q ≤ (x ^ (((4 : ℝ) / 7) - ε)) →
        (∀ R S : ℝ, 1 ≤ R → 1 ≤ S → R * S = Q →
          ∃ α β : ℕ → ℝ,
            (∀ u : ℕ, (u = 0 ∨ R < (u : ℝ) → α u = 0) ∧ |α u| ≤ 1) ∧
            (∀ v : ℕ, (v = 0 ∨ S < (v : ℝ) → β v = 0) ∧ |β v| ≤ 1) ∧
            (∀ q ∈ Finset.Icc 1 ⌊Q⌋₊,
              w q = ∑ u ∈ q.divisors, α u * β (q / u))) →
        |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
          w q *
            ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
                ArithmeticFunction.vonMangoldt n) -
             (1 / (Nat.totient q : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
                ArithmeticFunction.vonMangoldt n))| ≤
        C_bfi * x / ((Real.log x) ^ A)) ∧
(∃ (c₀ c₁ c₂ c₃ : ℕ → ℝ),
  (∀ h : ℕ, 1 ≤ h → 0 < c₃ h) ∧
  ∀ (ε : ℝ), 0 < ε →
    ∃ C_scs : ℝ, 0 < C_scs ∧
      ∀ (x : ℝ) (h : ℕ),
        2 ≤ x → 1 ≤ h → (h : ℝ) ≤ (x ^ ((2 : ℝ) / 3)) →
        (let τ₃ : ℕ → ℝ := fun n =>
           ∑ d ∈ n.divisors, (((n / d).divisors.card : ℕ) : ℝ);
         |∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
           τ₃ n * (((n + h).divisors.card : ℕ) : ℝ) -
          x * (c₃ h * ((Real.log x) ^ 3) + c₂ h * ((Real.log x) ^ 2) +
               c₁ h * (Real.log x) + c₀ h)| ≤
         C_scs * (x ^ (((8 : ℝ) / 9) + ε))))) := by
  constructor
  · intro ε A hε hA a ha
    obtain ⟨C_bfi, hCpos, hbd⟩ := Bfi47.bfi_part1_theorem a ha ε A hε hA
    refine ⟨C_bfi, hCpos, fun x Q w hx hQ hQx hw => ?_⟩
    have h1 := hbd x Q w hx hQ hQx hw
    dsimp only [Bfi47.wfSum] at h1
    convert h1
  · exact Bfi47Scs.scs_part2_theorem
