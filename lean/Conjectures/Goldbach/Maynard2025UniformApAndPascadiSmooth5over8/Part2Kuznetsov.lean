import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2KuzAux
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2KuzCore

/-!
`Part2Kuznetsov`: Main grouped spectral Kuznetsov bound `stage2GeomBlockGrouped_kuznetsov_bound`
(`M_dy ≤ Q_min`, `r_eff ≤ Q_min`).
-/

noncomputable section

namespace MaynardPascadi.Part2Kuznetsov

open MeasureTheory Complex Filter Set
open scoped ComplexConjugate ContDiff Real
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Goldbach.Dyadic2k.HighModulus.R15Spec
open PascadiTwf.Exc
open PascadiTwf.Weighted
open PascadiTwf.Bilinear
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part2Stage2Smooth
open MaynardPascadi.Part2DispStage2B
open MaynardPascadi.Part2WattShift
open MaynardPascadi.Part2KuzCore

/-! ### 5. Main grouped spectral Kuznetsov bound (`M_dy ≤ Q_min`, `r_eff ≤ Q_min`) -/

private lemma kuz_combine_final (C0 C1 Ct a b c d e f g h s0 s1 : ℝ)
    (h0 : C0 ≤ Ct) (h1 : C1 ≤ Ct) (hP : 0 ≤ a * b * c * d * e * f * g * h)
    (hs0 : 0 ≤ s0) (hs1 : 0 ≤ s1) :
    C0 * a * b * c * d * e * f * g * h * s0 + C1 * a * b * c * d * e * f * g * h * s1 ≤
      Ct * a * b * c * d * e * f * g * h * (s0 + s1) := by
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0 hP) hs0
  have hq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hP) hs1
  have hsum := add_le_add hp hq
  calc C0 * a * b * c * d * e * f * g * h * s0 + C1 * a * b * c * d * e * f * g * h * s1
      = C0 * (a * b * c * d * e * f * g * h) * s0 + C1 * (a * b * c * d * e * f * g * h) * s1 := by ring
    _ ≤ Ct * (a * b * c * d * e * f * g * h) * s0 + Ct * (a * b * c * d * e * f * g * h) * s1 := hsum
    _ = Ct * a * b * c * d * e * f * g * h * (s0 + s1) := by ring

set_option maxHeartbeats 1200000 in
theorem stage2GeomBlockGrouped_kuznetsov_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {g_k g_kv r_eff scale : ℕ} {b_eff ε_kuz : ℤ}
        {B ξ V_eff G_lo G_hi M_dy N_dy X_geom K_B η ζ : ℝ}
        {W₁ W₂ : ℝ → ℂ} {Gset : Finset ℕ} {PairsOf : ℕ → Finset (ℕ × ℕ)}
        {α_gp : ℕ → (ℕ × ℕ) → ℂ},
        Odd g_k → Odd g_kv → 1 ≤ g_k → 1 ≤ g_kv → 1 ≤ r_eff → 1 ≤ scale →
        1 ≤ V_eff → 0 < G_lo → G_lo ≤ G_hi → G_hi ≤ (3 / 2 : ℝ) * G_lo → G_hi ≤ 3 * V_eff →
        let S_ref : ℝ := ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi
        let Q_min : ℝ := max 1 (S_ref / 4)
        let U_ref : ℝ := max 1 (V_eff / G_hi)
        1 ≤ K_B → 1 ≤ B → B ≤ K_B * (max 1 ⌊V_eff / G_hi⌋₊ : ℝ) →
        (r_eff : ℝ) ≤ Q_min → 1 ≤ M_dy → M_dy ≤ Q_min → 1 ≤ N_dy →
        0 < X_geom → |ε_kuz| = 1 →
        ((W₁ = stage2WeightB B ξ ∧ W₂ = (fun x => starRingEnd ℂ (stage2WeightB B ξ x))) ∨
         (W₁ = (fun x => starRingEnd ℂ (stage2WeightB B ξ x)) ∧ W₂ = stage2WeightB B ξ)) →
        (∀ g_vv ∈ Gset, Odd g_vv ∧ 1 ≤ g_vv ∧ G_lo ≤ (g_vv : ℝ) ∧ (g_vv : ℝ) ≤ G_hi) →
        (∀ g_vv ∈ Gset, ∀ p ∈ PairsOf g_vv,
          Odd p.1 ∧ Odd p.2 ∧ p.1.Coprime p.2 ∧
          V_eff ≤ ((g_vv * p.1 : ℕ) : ℝ) ∧ ((g_vv * p.1 : ℕ) : ℝ) ≤ 2 * V_eff ∧
          V_eff ≤ ((g_vv * p.2 : ℕ) : ℝ) ∧ ((g_vv * p.2 : ℕ) : ℝ) ≤ 2 * V_eff) →
        (∀ g_vv ∈ Gset, ∀ p ∈ PairsOf g_vv, ‖α_gp g_vv p‖ ≤ 1) →
        let Y₀ : ℝ := max 1 (4 * Real.pi / X_geom)
        let Y₁ : ℝ := min Q_min Y₀
        let Y₂ : ℝ := min Q_min (Y₀ ^ 2 / Y₁)
        let Y_rem : ℝ := max 1 (Y₀ ^ 2 / (Y₁ * Y₂))
        let T₁_ref : ℝ := U_ref ^ 2 * B ^ 2 * min 1 (N_dy / ((scale : ℝ) * B * U_ref))
        let T₂_ref : ℝ := B ^ 2 * (max 1 (U_ref / B)) ^ 2 * (N_dy * Y₂) / S_ref
        ‖stage2GeomBlockGrouped g_k g_kv r_eff scale b_eff ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
            Gset PairsOf α_gp‖ ≤
          C * (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * (1 + |ξ|) ^ 8 *
            (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 *
            (Y_rem ^ (1 / 4 : ℝ)) *
            ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ) *
            (Real.sqrt ((S_ref + (r_eff : ℝ) * M_dy + (r_eff : ℝ) ^ 2 * Y₁) * M_dy *
              ((Gset.card : ℝ) * (K_B ^ 2 * T₁_ref + (if (scale : ℝ) ≤ N_dy then K_B else K_B ^ 2) * T₂_ref))) +
             Real.sqrt ((S_ref + M_dy) * M_dy *
              ((Gset.card : ℝ) * (1 + N_dy / S_ref) * K_B ^ 2 * T₁_ref))) := by
  obtain ⟨A_r7, hA_nn, hres⟩ := weighted_resolution
  obtain ⟨Cw, hCw, hwatt⟩ := watt_smooth_sieve_shifted_grouped hδ
  obtain ⟨Cb, hCb, hbil⟩ := bilDiff_sieve_pairs_level_kb_scale hδ
  obtain ⟨Cτ, hCτ, hτ⟩ := divisor_card_le_rpow hδ
  obtain ⟨Ckuz, hCkuz, hkuz4⟩ := exists_kuzPhiLog_C4_bound
  obtain ⟨C2, hC2, hwt2⟩ := exists_stage2WeightB_Ck_bound 2
  obtain ⟨C4, hC4, hwt4⟩ := exists_stage2WeightB_Ck_bound 4
  have hloss0 : 0 < loss 0 := loss_pos 0
  have hPC : 0 < priceConstant := priceConstant_pos
  have hsm : 0 < small := small_pos
  set C_ord : ℝ := 2 + 16 * Real.pi / (small * Real.exp (-8))
  have hCord_pos : 0 < C_ord := by unfold C_ord; positivity
  set C_log : ℝ := 1 + Real.log 2 + δ⁻¹
  have hClog_pos : 0 < C_log := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    unfold C_log; positivity
  set C_ker : ℝ := loss 0 * Ckuz * (A_r7 + 1)
  have hCker_pos : 0 < C_ker := by unfold C_ker; positivity
  set C_Rfac : ℝ := 36 * (9 : ℝ) ^ δ * Cb
  set C_j0 : ℝ := C_ker * Real.sqrt (Cw * C_Rfac) * C2 ^ 2 * C4 ^ 2
  set C_L1 : ℝ := Cτ * (12 : ℝ) ^ δ * (96 * 4 * C_ord * 36)
  set C_R1 : ℝ := 4 * C_ord * 18 * 432 * C_log * 27
  set C_j1 : ℝ := 2 * C_ker * priceConstant * Real.sqrt (C_L1 * C_R1) * C2 ^ 2 * C4 ^ 2
  set C_tot : ℝ := C_j0 + C_j1 + 1
  refine ⟨C_tot, by unfold C_tot C_j0 C_j1 C_Rfac C_L1 C_R1; positivity, ?_⟩
  intro g_k g_kv r_eff scale b_eff ε_kuz B ξ V_eff G_lo G_hi M_dy N_dy X_geom K_B η ζ
    W₁ W₂ Gset PairsOf α_gp hgk_odd hgkv_odd hgk hgkv hr hscale hV1 hGlo hG_le hG_rat hG_3V
    S_ref Q_min U_ref hKB hB1 hB_le hrQ hM1 hMQ hN1 hXpos hε hWcases hG hP hα
    Y₀ Y₁ Y₂ Y_rem T₁_ref T₂_ref
  have hBpos : 0 < B := by linarith only [hB1]
  have hMpos : 0 < M_dy := by linarith only [hM1]
  have hNpos : 0 < N_dy := by linarith only [hN1]
  have hGhi_pos : 0 < G_hi := lt_of_lt_of_le hGlo hG_le
  have hSref_pos : 0 < S_ref := by dsimp only [S_ref]; positivity
  have hQmin1 : 1 ≤ Q_min := le_max_left 1 _
  have hUref1 : 1 ≤ U_ref := le_max_left 1 _
  have hY0_1 : 1 ≤ Y₀ := le_max_left 1 _
  have hY1_1 : 1 ≤ Y₁ := le_min hQmin1 hY0_1
  have hY1_Q : Y₁ ≤ Q_min := min_le_left _ _
  have hY1_le0 : Y₁ ≤ Y₀ := min_le_right _ _
  have hY2_1 : 1 ≤ Y₂ := le_min hQmin1 ((one_le_div (by linarith only [hY1_1])).mpr (by nlinarith only [hY1_1, hY1_le0, hY0_1]))
  have hY2_Q : Y₂ ≤ Q_min := min_le_left _ _
  have hYrem1 : 1 ≤ Y_rem := le_max_left 1 _
  have hY0sq_le : Y₀ ^ 2 ≤ Y_rem * Y₁ * Y₂ := by
    have h1 : Y₀ ^ 2 / (Y₁ * Y₂) ≤ Y_rem := le_max_right _ _
    have h2 : Y₀ ^ 2 ≤ Y_rem * (Y₁ * Y₂) := (div_le_iff₀ (mul_pos (by linarith only [hY1_1]) (by linarith only [hY2_1]))).mp h1
    linarith only [h2]
  have hMarg1 : 1 ≤ max 1 S_ref * B * (scale : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_max_left 1 _) hB1) (by exact_mod_cast hscale)
  have hlog2B : 1 + Real.log (2 * B) ≤ C_log * (max 1 S_ref * B * (scale : ℝ)) ^ δ := by
    have hMpos : 0 < max 1 S_ref * B * (scale : ℝ) := by linarith only [hMarg1]
    have hB_le_M : B ≤ max 1 S_ref * B * (scale : ℝ) := by
      calc B = 1 * B * 1 := by ring
        _ ≤ max 1 S_ref * B * (scale : ℝ) := by gcongr; exact le_max_left _ _; exact_mod_cast hscale
    have h1 : Real.log (2 * B) ≤ Real.log 2 + Real.log (max 1 S_ref * B * (scale : ℝ)) := by
      rw [Real.log_mul (by norm_num) hBpos.ne']
      linarith only [Real.log_le_log hBpos hB_le_M]
    have h2 : Real.log (max 1 S_ref * B * (scale : ℝ)) ≤ δ⁻¹ * (max 1 S_ref * B * (scale : ℝ)) ^ δ := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hMpos δ)
      rw [Real.log_rpow hMpos] at h
      rw [← mul_le_mul_iff_right₀ hδ, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]; linarith only [h]
    have h3 : 1 ≤ (max 1 S_ref * B * (scale : ℝ)) ^ δ := Real.one_le_rpow hMarg1 hδ.le
    have h4 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h5 : 1 + Real.log 2 ≤ (1 + Real.log 2) * (max 1 S_ref * B * (scale : ℝ)) ^ δ :=
      le_mul_of_one_le_right (by linarith only [h4]) h3
    dsimp only [C_log]; linarith only [h1, h2, h5]
  -- Step 1: Smooth weights and `C^k` bounds.
  let S_L : Finset ℕ := (Finset.Icc 1 ⌊2 * M_dy⌋₊).filter fun m => M_dy / 2 ≤ (m : ℝ)
  let S_R : Finset ℕ := (Finset.Icc 1 ⌊2 * N_dy⌋₊).filter fun n => N_dy / 2 ≤ (n : ℝ)
  have hSL_pos : ∀ m ∈ S_L, 0 < m := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hSR_pos : ∀ n ∈ S_R, 0 < n := fun n hn => (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hSL_band : ∀ m ∈ S_L, M_dy / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M_dy := fun m hm =>
    ⟨(Finset.mem_filter.mp hm).2, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2⟩
  have hSR_band : ∀ n ∈ S_R, N_dy / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N_dy := fun n hn =>
    ⟨(Finset.mem_filter.mp hn).2, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2⟩
  let W_L : ℝ → ℂ := stage2WeightB M_dy (η - ζ / 2)
  let c_L : ℕ → ℂ := fun m => W_L (m : ℝ) * crossCuspExp (((b_eff : ℝ) * (m : ℝ)) / (r_eff : ℝ))
  let χ_R : ℝ → ℂ := fun t => starRingEnd ℂ (stage2WeightUnit (-ζ / 2) t)
  let W₁' : ℝ → ℂ := fun x => starRingEnd ℂ (W₁ x)
  let W₂' : ℝ → ℂ := fun x => starRingEnd ℂ (W₂ x)
  let c_R' : (ℕ × ℕ) → ℕ → ℂ := fun p n => bilDiffCoeff χ_R W₁' W₂' B N_dy 0 0 scale p.1 p.2 n
  have hcR_star : ∀ p n, star (c_R' p n) =
      bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n := fun p n => by
    change starRingEnd ℂ (bilDiffCoeff χ_R W₁' W₂' B N_dy 0 0 scale p.1 p.2 n) = _
    rw [star_bilDiffCoeff_zero]
    congr 1 <;> (funext x; exact Complex.conj_conj _)
  set K_L : ℝ := C2 * (1 + |η|) ^ 2 * (1 + |ζ|) ^ 2
  set Kχ : ℝ := C2 * (1 + |ζ|) ^ 2
  set Kw : ℝ := C4 * (1 + |ξ|) ^ 4
  have hKL_pos : 0 < K_L := by dsimp only [K_L]; positivity
  have hKχ_pos : 0 < Kχ := by dsimp only [Kχ]; positivity
  have hKw_pos : 0 < Kw := by dsimp only [Kw]; positivity
  have hWL_sm : ContDiff ℝ 2 W_L := (stage2WeightB_contDiff hMpos _).of_le (by simp)
  have hWL_supp : ∀ x ∉ Set.Icc (M_dy / 2) (2 * M_dy), W_L x = 0 := fun x hx =>
    stage2WeightB_eq_zero_of_not_mem hMpos _ hx
  have hWL_deriv : ∀ k ≤ 2, ∀ x, ‖iteratedDeriv k W_L x‖ ≤ K_L * M_dy ^ (-(k : ℤ)) := fun k hk x => by
    refine (hwt2 hMpos (η - ζ / 2) k hk x).trans ?_
    have htri : 1 + |η - ζ / 2| ≤ (1 + |η|) * (1 + |ζ|) := by
      have h1 : |η - ζ / 2| ≤ |η| + |ζ / 2| := abs_sub η (ζ / 2)
      have h2 : |ζ / 2| = |ζ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [h1, h2, abs_nonneg η, abs_nonneg ζ]
    have hsq : (1 + |η - ζ / 2|) ^ 2 ≤ ((1 + |η|) * (1 + |ζ|)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) htri 2
    have hle : C2 * (1 + |η - ζ / 2|) ^ 2 ≤ K_L := by
      dsimp only [K_L]
      calc C2 * (1 + |η - ζ / 2|) ^ 2 ≤ C2 * ((1 + |η|) * (1 + |ζ|)) ^ 2 := by gcongr
        _ = C2 * (1 + |η|) ^ 2 * (1 + |ζ|) ^ 2 := by ring
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hχR_sm : ContDiff ℝ 2 χ_R := contDiff_star_comp ((stage2WeightUnit_contDiff _).of_le (by simp))
  have hχR_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ_R t = 0 := fun t ht => by
    dsimp only [χ_R]; rw [stage2WeightUnit_eq_zero_of_not_mem _ ht, map_zero]
  have hχR_deriv : ∀ k ≤ 2, ∀ t, ‖iteratedDeriv k χ_R t‖ ≤ Kχ := fun k hk t => by
    dsimp only [χ_R]
    rw [iteratedDeriv_star_comp, RCLike.norm_conj]
    have hunit_eq : stage2WeightUnit (-ζ / 2) = stage2WeightB 1 (-ζ / 2) := by
      funext u; unfold stage2WeightB; rw [div_one]
    rw [hunit_eq]
    refine (hwt2 zero_lt_one (-ζ / 2) k hk t).trans ?_
    rw [one_zpow, mul_one]
    have h1 : 1 + |-ζ / 2| ≤ 1 + |ζ| := by
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [abs_nonneg ζ]
    dsimp only [Kχ]; gcongr
  have hW_props : ∀ W : ℝ → ℂ,
      (W = stage2WeightB B ξ ∨ W = fun x => starRingEnd ℂ (stage2WeightB B ξ x)) →
      ContDiff ℝ 4 W ∧ (∀ x ∉ Set.Icc (B / 2) (2 * B), W x = 0) ∧
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ Kw * B ^ (-(k : ℤ))) := by
    intro W hW
    rcases hW with rfl | rfl
    · exact ⟨(stage2WeightB_contDiff hBpos ξ).of_le (by simp),
        fun x hx => stage2WeightB_eq_zero_of_not_mem hBpos ξ hx,
        fun k hk x => hwt4 hBpos ξ k hk x⟩
    · refine ⟨contDiff_star_comp ((stage2WeightB_contDiff hBpos ξ).of_le (by simp)),
        fun x hx => by dsimp only; rw [stage2WeightB_eq_zero_of_not_mem hBpos ξ hx, map_zero],
        fun k hk x => ?_⟩
      rw [iteratedDeriv_star_comp, RCLike.norm_conj]
      exact hwt4 hBpos ξ k hk x
  have hW₁'_case : W₁' = stage2WeightB B ξ ∨ W₁' = fun x => starRingEnd ℂ (stage2WeightB B ξ x) := by
    rcases hWcases with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · right; rfl
    · left; funext x; exact Complex.conj_conj _
  have hW₂'_case : W₂' = stage2WeightB B ξ ∨ W₂' = fun x => starRingEnd ℂ (stage2WeightB B ξ x) := by
    rcases hWcases with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · left; funext x; exact Complex.conj_conj _
    · right; rfl
  obtain ⟨hW₁'_sm, hW₁'_supp, hW₁'_deriv⟩ := hW_props W₁' hW₁'_case
  obtain ⟨hW₂'_sm, hW₂'_supp, hW₂'_deriv⟩ := hW_props W₂' hW₂'_case
  -- Step 2: Choose ONE weighted R7 resolution `P q` indexed by `q = (g_k * g_kv * g_vv * p.1, p.2) ∈ Qset`!
  let qOf : (Σ _ : ℕ, ℕ × ℕ) → ℕ × ℕ := fun x => (g_k * g_kv * x.1 * x.2.1, x.2.2)
  let Qset : Finset (ℕ × ℕ) := (Gset.sigma PairsOf).image qOf
  have hQ_odd : ∀ q ∈ Qset, Odd (q.1 * q.2) := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hg_m, hp_m⟩ := Finset.mem_sigma.mp hx
    have hgp := hG x.1 hg_m
    have hpp := hP x.1 hg_m x.2 hp_m
    exact (((hgk_odd.mul hgkv_odd).mul hgp.1).mul hpp.1).mul hpp.2.1
  have hres_q : ∀ q : ℕ × ℕ,
      ∃ (Ωq : Type) (mΩq : MeasurableSpace Ωq) (μq : ℕ → @Measure Ωq mΩq)
        (Bq B'q : Ωq → ℕ → ℂ) (aq : Ωq → ℝ) (Gq : Ωq → ℂ),
        (q ∈ Qset →
          (∀ i, aq i ≤ 1 / 4) ∧
          (∀ j, ∀ᵐ i ∂(μq j), 0 ≤ aq i) ∧
          (∀ j, AEStronglyMeasurable Gq (μq j)) ∧
          (∀ j, ∀ᵐ i ∂(μq j),
            ‖Gq i‖ ≤ C_ker * (1 + |ζ|) ^ 4 * (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 *
              Y₀ ^ (2 * aq i) / ((2 : ℝ) ^ j) ^ 7) ∧
          Side (q.1 * q.2) 1 μq Bq ∧
          Side (q.1 * q.2) ε_kuz μq B'q ∧
          WeightedSide (q.1 * q.2) 1 μq Bq aq ∧
          WeightedSide (q.1 * q.2) ε_kuz μq B'q aq ∧
          ExceptionalSide (q.1 * q.2) 1 μq Bq aq ∧
          (∀ m ∈ S_L, ∀ n ∈ S_R,
            geom 1 (q.1 * q.2) ε_kuz (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m n =
              ∫ i, atom Bq B'q Gq m n i ∂Measure.sum μq)) := by
    intro q
    by_cases hq : q ∈ Qset
    · have hs_odd : Odd (q.1 * q.2) := hQ_odd q hq
      have h1s_pos : 0 < 1 * (q.1 * q.2) := by rw [one_mul]; exact hs_odd.pos
      let : NeZero (1 * (q.1 * q.2)) := ⟨h1s_pos.ne'⟩
      obtain ⟨P, ha_le, ha_nn, hR15, hW1, hW2, hE1, _⟩ :=
        hres 1 (q.1 * q.2) odd_one hs_odd (Nat.coprime_one_left _) ε_kuz hε
      let _ := P.mΩ
      let Gq : P.Ω → ℂ := fun i => r7SpectralIntegral X_geom (kuzPhiLog ζ) (P.K i)
      obtain ⟨hG_meas, hform⟩ := P.formula X_geom hXpos (kuzPhiLog ζ) (kuzPhiLog_contDiff ζ) (kuzPhiLog_support ζ)
      have h1mul : 1 * (q.1 * q.2) = q.1 * q.2 := one_mul _
      have hS1' : Side (q.1 * q.2) 1 (fun j => P.μd j + P.μc j) P.B := by
        have := hR15.1; rwa [h1mul] at this
      have hS2' : Side (q.1 * q.2) ε_kuz (fun j => P.μd j + P.μc j) P.B' := by
        have := hR15.2; rwa [h1mul] at this
      rw [h1mul] at hW1 hW2 hE1
      refine ⟨P.Ω, P.mΩ, fun j => P.μd j + P.μc j, P.B, P.B', P.a, Gq, fun _ => ?_⟩
      refine ⟨ha_le, ha_nn, hG_meas, ?_, hS1', hS2', hW1, hW2, hE1,
        fun m hm n hn => hform m n (hSL_pos m hm) (hSR_pos n hn)⟩
      intro j
      filter_upwards [P.kernel j X_geom hXpos, ha_nn j] with i hker _
      have hGeq : Gq i = ∫ u : ℝ, kuzPhiLog ζ u * P.K i (X_geom * Real.exp u) := by
        dsimp only [Gq]; unfold r7SpectralIntegral
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
          have h0 : kuzPhiLog ζ u = 0 := by
            by_contra hne; exact hu (kuzPhiLog_support ζ (Function.mem_support.mpr hne))
          rw [h0, zero_mul]
      rw [hGeq]
      have hkd := kernel_decay 0 hXpos.le (A := Ckuz * (1 + |ζ|) ^ 4)
        (B := A_r7 * (1 + |Real.log X_geom|) ^ 1 * (max 1 ((4 * Real.pi / X_geom) ^ 2)) ^ P.a i)
        (by positivity) (by positivity) (kuzPhiLog_contDiff ζ) (kuzPhiLog_support ζ)
        (fun u _ m hm => hkuz4 ζ u m hm) hker
      have hmax_sq : max (1 : ℝ) ((4 * Real.pi / X_geom) ^ 2) = Y₀ ^ 2 := by
        dsimp only [Y₀]
        rcases le_total 1 (4 * Real.pi / X_geom) with h | h
        · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
        · rw [max_eq_left h, max_eq_left (by nlinarith only [h, show 0 ≤ 4 * Real.pi / X_geom by positivity]), one_pow]
      have hpow_eq : (max (1 : ℝ) ((4 * Real.pi / X_geom) ^ 2)) ^ P.a i = Y₀ ^ (2 * P.a i) := by
        rw [hmax_sq, ← Real.rpow_natCast Y₀ 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ Y₀)]
        norm_num
      rw [pow_one, hpow_eq] at hkd
      refine hkd.trans ?_
      have hA_le : A_r7 ≤ A_r7 + 1 := by linarith only []
      dsimp only [C_ker]
      calc loss 0 * (Ckuz * (1 + |ζ|) ^ 4) * (A_r7 * (1 + |Real.log X_geom|) * Y₀ ^ (2 * P.a i)) *
            (1 + X_geom) ^ (2 * 0 + 4) / ((2 : ℝ) ^ j) ^ (4 * 0 + 7)
          = loss 0 * Ckuz * A_r7 * (1 + |ζ|) ^ 4 * (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 *
              Y₀ ^ (2 * P.a i) / ((2 : ℝ) ^ j) ^ 7 := by simp only [Nat.mul_zero, zero_add]; ring
        _ ≤ loss 0 * Ckuz * (A_r7 + 1) * (1 + |ζ|) ^ 4 * (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 *
              Y₀ ^ (2 * P.a i) / ((2 : ℝ) ^ j) ^ 7 := by gcongr
    · refine ⟨PUnit, inferInstance, fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0,
        fun h => absurd h hq⟩
  choose Ωq mΩq μq Bq B'q aq Gq hres_spec using hres_q
  have hsplit := kuz_split_core (r_eff := r_eff) (scale := scale) (b_eff := b_eff) (B := B) (η := η) (W₁ := W₁) (W₂ := W₂) hMpos hNpos hε hCker_pos hPC hα Ωq mΩq μq Bq B'q aq Gq hQ_odd hres_spec
  have hpair_int_j := hsplit.1
  have htri_j01 := hsplit.2
  have hg_params : ∀ g_vv ∈ Gset,
      let U₀ : ℕ := max 1 ⌊V_eff / (g_vv : ℝ)⌋₊
      let g_tot : ℕ := g_k * g_kv * g_vv
      let Q_g : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
      (U_ref / 3 ≤ (U₀ : ℝ) ∧ (U₀ : ℝ) ≤ 3 * U_ref) ∧
      (Q_min ≤ Q_g ∧ Q_g ≤ 9 * S_ref) ∧
      B ≤ K_B * (U₀ : ℝ) ∧
      (∀ p ∈ PairsOf g_vv, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2) := by
    intro g_vv hg_vv U₀ g_tot Q_g
    have hgp := hG g_vv hg_vv
    have hg_posR : (0 : ℝ) < (g_vv : ℝ) := Nat.cast_pos.mpr hgp.2.1
    have hVg_ge : V_eff / G_hi ≤ V_eff / (g_vv : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hg_posR hgp.2.2.2
    have hVg_le : V_eff / (g_vv : ℝ) ≤ (3 / 2 : ℝ) * (V_eff / G_hi) := by
      rw [show (3 / 2 : ℝ) * (V_eff / G_hi) = (3 / 2 * V_eff) / G_hi by ring,
        div_le_div_iff₀ hg_posR (by positivity)]
      nlinarith only [hgp.2.2.1, hG_rat, hV1]
    have hU0_pos : 1 ≤ U₀ := le_max_left 1 _
    have hU0_ge_half : V_eff / (g_vv : ℝ) / 2 ≤ (U₀ : ℝ) := by
      by_cases h1 : 1 ≤ V_eff / (g_vv : ℝ)
      · have hfl := Nat.lt_floor_add_one (V_eff / (g_vv : ℝ))
        have hfl1 : (1 : ℝ) ≤ (⌊V_eff / (g_vv : ℝ)⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by exact_mod_cast h1)
        have hle : (⌊V_eff / (g_vv : ℝ)⌋₊ : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast le_max_right 1 _
        linarith only [hfl, hfl1, hle]
      · push Not at h1
        have h1' : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU0_pos
        linarith only [h1, h1']
    have hU0_le_2Vg : (U₀ : ℝ) ≤ 3 * (V_eff / (g_vv : ℝ)) := by
      have hthird : (1 / 3 : ℝ) ≤ V_eff / (g_vv : ℝ) :=
        ((le_div_iff₀ hGhi_pos).mpr (by linarith only [hG_3V])).trans hVg_ge
      dsimp only [U₀]
      rcases le_total 1 ⌊V_eff / (g_vv : ℝ)⌋₊ with h | h
      · rw [max_eq_right h]; exact (Nat.floor_le (div_nonneg (by linarith only [hV1]) hg_posR.le)).trans (by linarith only [hthird])
      · rw [max_eq_left h]; push_cast; linarith only [hthird]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · dsimp only [U_ref]
      rcases le_total 1 (V_eff / G_hi) with h | h
      · rw [max_eq_right h]; linarith only [hU0_ge_half, hVg_ge]
      · rw [max_eq_left h]
        have h1' : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU0_pos
        linarith only [h1']
    · dsimp only [U₀]
      rcases le_total 1 ⌊V_eff / (g_vv : ℝ)⌋₊ with h | h
      · rw [max_eq_right h]
        calc (⌊V_eff / (g_vv : ℝ)⌋₊ : ℝ) ≤ V_eff / (g_vv : ℝ) := Nat.floor_le (by positivity)
          _ ≤ (3 / 2 : ℝ) * (V_eff / G_hi) := hVg_le
          _ ≤ 3 * U_ref := by linarith only [le_max_right (1 : ℝ) (V_eff / G_hi), div_nonneg (by linarith only [hV1] : (0 : ℝ) ≤ V_eff) hGhi_pos.le]
      · rw [max_eq_left h]; push_cast; linarith only [hUref1]
    · dsimp only [Q_min]
      refine max_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hgk hgkv) hgp.2.1)
        (one_le_pow₀ (by exact_mod_cast hU0_pos))) ?_
      dsimp only [Q_g, g_tot, S_ref]
      have h1 : (V_eff / (g_vv : ℝ)) ^ 2 / 4 ≤ (U₀ : ℝ) ^ 2 := by nlinarith only [hU0_ge_half, div_nonneg (by linarith only [hV1] : (0 : ℝ) ≤ V_eff) hg_posR.le]
      calc ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi / 4
          ≤ ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / (g_vv : ℝ) / 4 := by
            gcongr; exact hgp.2.2.2
        _ = ((g_k * g_kv : ℕ) : ℝ) * (g_vv : ℝ) * ((V_eff / (g_vv : ℝ)) ^ 2 / 4) := by
            field_simp [hg_posR.ne']
        _ ≤ ((g_k * g_kv : ℕ) : ℝ) * (g_vv : ℝ) * (U₀ : ℝ) ^ 2 := by gcongr
        _ = ((g_k * g_kv * g_vv : ℕ) : ℝ) * (U₀ : ℝ) ^ 2 := by push_cast; ring
    · dsimp only [Q_g, g_tot, S_ref]
      by_cases h1 : 1 ≤ V_eff / (g_vv : ℝ)
      · have hU0_le_Vg : (U₀ : ℝ) ≤ V_eff / (g_vv : ℝ) := by
          dsimp only [U₀]; rw [max_eq_right (Nat.le_floor (by exact_mod_cast h1))]
          exact Nat.floor_le (by positivity)
        calc ((g_k * g_kv * g_vv : ℕ) : ℝ) * (U₀ : ℝ) ^ 2
            ≤ ((g_k * g_kv : ℕ) : ℝ) * (g_vv : ℝ) * (V_eff / (g_vv : ℝ)) ^ 2 := by
              rw [Nat.cast_mul]; gcongr
          _ = ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / (g_vv : ℝ) := by field_simp [hg_posR.ne']
          _ ≤ ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_lo := by gcongr; exact hgp.2.2.1
          _ ≤ 9 * (((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi) := by
              rw [show 9 * (((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi) =
                  ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 * 9 / G_hi by ring,
                div_le_div_iff₀ hGlo (by positivity)]
              nlinarith only [hG_rat, show (0 : ℝ) ≤ ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 by positivity, hGlo]
      · push Not at h1
        have hU0_eq1 : (U₀ : ℝ) = 1 := by
          dsimp only [U₀]; rw [max_eq_left (by have := Nat.floor_eq_zero.mpr h1; omega)]; norm_num
        rw [hU0_eq1, one_pow, mul_one, Nat.cast_mul]
        calc ((g_k * g_kv : ℕ) : ℝ) * (g_vv : ℝ)
            ≤ ((g_k * g_kv : ℕ) : ℝ) * G_hi := by gcongr; exact hgp.2.2.2
          _ ≤ 9 * (((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi) := by
              rw [show 9 * (((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi) =
                  ((g_k * g_kv : ℕ) : ℝ) * (9 * V_eff ^ 2) / G_hi by ring,
                le_div_iff₀ (by positivity)]
              have hGsq : G_hi * G_hi ≤ 9 * V_eff ^ 2 := by nlinarith only [hG_3V, hGhi_pos, hV1]
              calc ((g_k * g_kv : ℕ) : ℝ) * G_hi * G_hi
                  = ((g_k * g_kv : ℕ) : ℝ) * (G_hi * G_hi) := by ring
                _ ≤ ((g_k * g_kv : ℕ) : ℝ) * (9 * V_eff ^ 2) := by gcongr
    · have hfl_le : max 1 ⌊V_eff / G_hi⌋₊ ≤ U₀ :=
        max_le_max le_rfl (Nat.floor_mono hVg_ge)
      exact hB_le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hfl_le) (by positivity))
    · intro p hp
      have hpp := hP g_vv hg_vv p hp
      have hp1_lo : V_eff / (g_vv : ℝ) ≤ (p.1 : ℝ) := (div_le_iff₀ hg_posR).mpr (by
        have h := hpp.2.2.2.1; rw [Nat.cast_mul, mul_comm] at h; exact h)
      have hp1_hi : (p.1 : ℝ) ≤ 2 * (V_eff / (g_vv : ℝ)) := by
        rw [← mul_div_assoc]; exact (le_div_iff₀ hg_posR).mpr (by
          have h := hpp.2.2.2.2.1; rw [Nat.cast_mul, mul_comm] at h; exact h)
      have hp2_lo : V_eff / (g_vv : ℝ) ≤ (p.2 : ℝ) := (div_le_iff₀ hg_posR).mpr (by
        have h := hpp.2.2.2.2.2.1; rw [Nat.cast_mul, mul_comm] at h; exact h)
      have hp2_hi : (p.2 : ℝ) ≤ 2 * (V_eff / (g_vv : ℝ)) := by
        rw [← mul_div_assoc]; exact (le_div_iff₀ hg_posR).mpr (by
          have h := hpp.2.2.2.2.2.2; rw [Nat.cast_mul, mul_comm] at h; exact h)
      refine ⟨?_, ?_, ?_, ?_, hpp.2.2.1⟩
      · dsimp only [U₀]; exact max_le hpp.1.pos (Nat.floor_le_of_le hp1_lo)
      · have hR : (p.1 : ℝ) ≤ ((4 * U₀ : ℕ) : ℝ) := by push_cast; linarith only [hp1_hi, hU0_ge_half]
        exact_mod_cast hR
      · dsimp only [U₀]; exact max_le hpp.2.1.pos (Nat.floor_le_of_le hp2_lo)
      · have hR : (p.2 : ℝ) ≤ ((4 * U₀ : ℕ) : ℝ) := by push_cast; linarith only [hp2_hi, hU0_ge_half]
        exact_mod_cast hR
  -- Useful `T₁` and `T₂` comparisons for any `g_vv ∈ Gset`:
  have hT1_cmp : ∀ g_vv ∈ Gset,
      let U₀ : ℕ := max 1 ⌊V_eff / (g_vv : ℝ)⌋₊
      (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N_dy / ((scale : ℝ) * B * (U₀ : ℝ))) ≤ 27 * T₁_ref := by
    intro g_vv hg_vv U₀
    obtain ⟨⟨hU_lo, hU_hi⟩, _, _, _⟩ := hg_params g_vv hg_vv
    have hU0_posR : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast (le_max_left 1 _ : 1 ≤ U₀)
    have hfrac : N_dy / ((scale : ℝ) * B * (U₀ : ℝ)) ≤ 3 * (N_dy / ((scale : ℝ) * B * U_ref)) := by
      rw [show 3 * (N_dy / ((scale : ℝ) * B * U_ref)) = (3 * N_dy) / ((scale : ℝ) * B * U_ref) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hnn : (0 : ℝ) ≤ N_dy * ((scale : ℝ) * B) := by positivity
      calc N_dy * ((scale : ℝ) * B * U_ref) = (N_dy * ((scale : ℝ) * B)) * U_ref := by ring
        _ ≤ (N_dy * ((scale : ℝ) * B)) * (3 * (U₀ : ℝ)) := mul_le_mul_of_nonneg_left (by linarith only [hU_lo]) hnn
        _ = 3 * N_dy * ((scale : ℝ) * B * (U₀ : ℝ)) := by ring
    have hmin : min (1 : ℝ) (N_dy / ((scale : ℝ) * B * (U₀ : ℝ))) ≤
        3 * min 1 (N_dy / ((scale : ℝ) * B * U_ref)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3), mul_one]
      exact le_min ((min_le_left _ _).trans (by norm_num)) ((min_le_right _ _).trans hfrac)
    have hsq : (U₀ : ℝ) ^ 2 ≤ 9 * U_ref ^ 2 := by nlinarith only [hU_hi, hU0_posR]
    dsimp only [T₁_ref]
    calc (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N_dy / ((scale : ℝ) * B * (U₀ : ℝ)))
        ≤ (9 * U_ref ^ 2) * B ^ 2 * (3 * min 1 (N_dy / ((scale : ℝ) * B * U_ref))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hsq (sq_nonneg B)) hmin
            (le_min zero_le_one (by positivity)) (by positivity)
      _ = 27 * (U_ref ^ 2 * B ^ 2 * min 1 (N_dy / ((scale : ℝ) * B * U_ref))) := by ring
  have hT2_cmp : ∀ g_vv ∈ Gset,
      let U₀ : ℕ := max 1 ⌊V_eff / (g_vv : ℝ)⌋₊
      let Q_g : ℝ := ((g_k * g_kv * g_vv : ℕ) : ℝ) * (U₀ : ℝ) ^ 2
      B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N_dy * Y₂) / Q_g ≤ 36 * T₂_ref := by
    intro g_vv hg_vv U₀ Q_g
    obtain ⟨⟨_, hU_hi⟩, ⟨hQ_lo, _⟩, _, _⟩ := hg_params g_vv hg_vv
    have hmax : max (1 : ℝ) ((U₀ : ℝ) / B) ≤ 3 * max 1 (U_ref / B) := by
      refine max_le (by linarith only [le_max_left (1 : ℝ) (U_ref / B)]) ?_
      calc (U₀ : ℝ) / B ≤ (3 * U_ref) / B := by gcongr
        _ = 3 * (U_ref / B) := by ring
        _ ≤ 3 * max 1 (U_ref / B) := by gcongr; exact le_max_right _ _
    have hmsq : (max (1 : ℝ) ((U₀ : ℝ) / B)) ^ 2 ≤ 9 * (max 1 (U_ref / B)) ^ 2 := by
      have h0 : 0 ≤ max (1 : ℝ) ((U₀ : ℝ) / B) := le_trans zero_le_one (le_max_left _ _)
      nlinarith only [hmax, h0]
    have hQ_ge : S_ref / 4 ≤ Q_g := (le_max_right 1 _).trans hQ_lo
    dsimp only [T₂_ref]
    calc B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N_dy * Y₂) / Q_g
        ≤ B ^ 2 * (9 * (max 1 (U_ref / B)) ^ 2) * (N_dy * Y₂) / (S_ref / 4) := by
          exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hQ_ge
      _ = 36 * (B ^ 2 * (max 1 (U_ref / B)) ^ 2 * (N_dy * Y₂) / S_ref) := by
          field_simp [hSref_pos.ne']; ring
  -- Non-negativity of `T₁_ref`, `T₂_ref`, and polynomial factor helper:
  have hS_j0 := kuz_j0_core (b_eff := b_eff) hδ hCw hCb hC2 hC4 hCker_pos hgk hgkv hr hscale hV1 hGlo hG_le hG_rat hG_3V
    hKB hB1 hM1 hN1 hXpos hε hrQ hMQ hG hP hWL_sm hWL_supp hWL_deriv hχR_sm hχR_supp hχR_deriv
    hW₁'_sm hW₁'_supp hW₁'_deriv hW₂'_sm hW₂'_supp hW₂'_deriv hwatt hbil Ωq mΩq μq Bq B'q aq Gq
    hres_spec hpair_int_j hg_params hT1_cmp hT2_cmp
  have hS_j1 := kuz_j1_core (r_eff := r_eff) (b_eff := b_eff) hδ hCτ hC2 hC4 hCker_pos hCord_pos hClog_pos rfl hτ hgk hgkv hscale
    hV1 hGlo hG_le hG_rat hG_3V hKB hB1 hM1 hN1 hXpos hε hlog2B hG hP
    hWL_deriv hχR_deriv hW₁'_supp hW₁'_deriv hW₂'_supp hW₂'_deriv Ωq mΩq μq Bq B'q aq Gq
    hQ_odd hres_spec hpair_int_j hg_params hT1_cmp
  -- Step 6: Final combine of `htri_j01`, `hS_j0`, and `hS_j1`!
  refine htri_j01.trans ((add_le_add hS_j0 hS_j1).trans ?_)
  set P_common : ℝ := (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * (1 + |ξ|) ^ 8 *
    (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 * (Y_rem ^ (1 / 4 : ℝ)) *
    ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ)
  have hPc_nn : 0 ≤ P_common := by
    dsimp only [P_common]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) _)
      (pow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) _))
      (pow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) _))
      (add_nonneg zero_le_one (abs_nonneg _)))
      (pow_nonneg (by linarith only [hXpos]) _))
      (Real.rpow_nonneg (by linarith only [hYrem1]) _))
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left 1 _)) (by linarith only [hB1])) (Nat.cast_nonneg _)) _))
      (Nat.cast_nonneg _)
  set S0 : ℝ := Real.sqrt ((S_ref + (r_eff : ℝ) * M_dy + (r_eff : ℝ) ^ 2 * Y₁) * M_dy *
    ((Gset.card : ℝ) * (K_B ^ 2 * T₁_ref + (if (scale : ℝ) ≤ N_dy then K_B else K_B ^ 2) * T₂_ref)))
  set S1 : ℝ := Real.sqrt ((S_ref + M_dy) * M_dy *
    ((Gset.card : ℝ) * (1 + N_dy / S_ref) * K_B ^ 2 * T₁_ref))
  have hS0_nn : 0 ≤ S0 := Real.sqrt_nonneg _
  have hS1_nn : 0 ≤ S1 := Real.sqrt_nonneg _
  have hCker_nn' : 0 ≤ C_ker := by dsimp only [C_ker]; positivity
  have hCj0_nn : 0 ≤ C_j0 := by
    dsimp only [C_j0]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCker_nn' (Real.sqrt_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  have hCj1_nn : 0 ≤ C_j1 := by
    dsimp only [C_j1]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCker_nn') hPC.le)
      (Real.sqrt_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  have hCj0_le : C_j0 ≤ C_tot := by dsimp only [C_tot]; linarith only [hCj1_nn]
  have hCj1_le : C_j1 ≤ C_tot := by dsimp only [C_tot]; linarith only [hCj0_nn]
  exact kuz_combine_final C_j0 C_j1 C_tot
    ((1 + |η|) ^ 8) ((1 + |ζ|) ^ 10) ((1 + |ξ|) ^ 8)
    (1 + |Real.log X_geom|) ((1 + X_geom) ^ 4) (Y_rem ^ (1 / 4 : ℝ))
    (((max 1 S_ref) * B * (scale : ℝ)) ^ δ) (scale : ℝ) S0 S1
    hCj0_le hCj1_le hPc_nn hS0_nn hS1_nn

end MaynardPascadi.Part2Kuznetsov
end