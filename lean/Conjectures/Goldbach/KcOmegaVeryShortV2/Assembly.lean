import Mathlib
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.AssemblyPrep
import Conjectures.Goldbach.KcOmegaVeryShortV2.MajorArcsSub
import Conjectures.Goldbach.KcOmegaVeryShortV2.TransferSub
import Conjectures.Goldbach.KcOmegaVeryShortV2.MertensGrh
import Conjectures.Goldbach.KcOmegaVeryShortV2.MainTermHit

/-!
# Final Assembly for `KcOmegaVeryShortV2`

Combines:
- `short_interval_parseval` and `minor_arc_short_interval_L2` (`KcOmegaVeryShortAsymptotic`),
- `major_arc_main_eval` (`KcOmegaVeryShortAsymptotic.MajorArcs`) and
  `major_arc_main_eval_sub` (`MajorArcsSub`),
- `pi_vs_weighted_F_j` (`KcOmegaVeryShortAsymptotic.Assembly`) and
  `cnt_vs_weighted_F_j_sub` (`TransferSub`),
- `bsum_bounds_grh` and `main_term_hit_eval` (`MainTermHit`)
to prove the exact statement of `Conjectures.Goldbach.KcOmegaVeryShortV2`.
-/

namespace KcOmegaVeryShortV2.Assembly

open Finset Real Complex MeasureTheory Set Filter Topology
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval
open KcOmegaVeryShortAsymptotic.MinorArcs KcOmegaVeryShortAsymptotic.MajorArcs
open KcOmegaVeryShortAsymptotic.Assembly
open KcOmegaVeryShortV2.MajorArcsSub KcOmegaVeryShortV2.TransferSub
open KcOmegaVeryShortV2.MertensGrh KcOmegaVeryShortV2.MainTermHit
open scoped BigOperators Classical

noncomputable section

lemma cntHit_mono {sqfree : Bool} {LB Z₁ Z₂ : ℝ} {j N : ℕ} (hZ : Z₁ ≤ Z₂) :
    cntHit sqfree LB Z₁ j N ≤ cntHit sqfree LB Z₂ j N := by
  unfold cntHit
  refine Finset.card_le_card fun p hp => ?_
  rw [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, ?_⟩
  rcases hp.2.2.2.2 with ⟨r, hr_mem, hrp, hrLB, hrZ₁, hrdvd⟩
  have hfl : Nat.floor Z₁ ≤ Nat.floor Z₂ := Nat.floor_mono hZ
  have hr_mem2 : r ∈ Finset.range (Nat.floor Z₂ + 1) := by
    rw [Finset.mem_range] at hr_mem ⊢; omega
  exact ⟨r, hr_mem2, hrp, hrLB, hrZ₁.trans hZ, hrdvd⟩

lemma cntHit_false_le_piJ {LB Z : ℝ} {j N : ℕ} :
    cntHit false LB Z j N ≤ piJ j N := by
  unfold cntHit piJ
  refine Finset.card_le_card fun p hp => ?_
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

lemma cntHit_true_le_piJb {LB Z : ℝ} {j N : ℕ} :
    cntHit true LB Z j N ≤ piJb j N := by
  unfold cntHit piJb
  refine Finset.card_le_card fun p hp => ?_
  rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
  have hsf : Squarefree (N - p) := hp.2.2.2.1 rfl
  have hcf := cardFactors_eq_primeFactors_card_of_squarefree (by omega : 1 ≤ N - p) hsf
  exact ⟨hp.1, hp.2.1, hsf, hcf.symm.trans hp.2.2.1⟩

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 4000 in
/-- Core theorem of `KcOmegaVeryShortV2` parameterized by `hGRH` and `hSD`. -/
theorem kcOmegaVeryShortV2_core (hGRH : SingleN2sSelberg.GRHProp) (hSD : SDProp) :
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let S : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let H : ℕ → ℕ → ℝ := fun j N => S N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (j - 1) / (((Nat.factorial (j - 1)) : ℝ) * (Real.log (N : ℝ)) ^ 2)
    let piJ_ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card
    let piJb_ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card
    let _pi : ℕ → ℕ := fun N => ((Finset.range (N + 1)).filter Nat.Prime).card
    ∀ j : ℕ, 2 ≤ j → ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε →
      let B : ℝ := 600000 * (112 * A + 426)
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ a len : ℕ, X ≤ a → a + len ≤ 2 * X → (Real.log (X : ℝ)) ^ (8 * B) ≤ (len : ℝ) →
        ∀ Z : ℝ, (Real.log (X : ℝ)) ^ (2 * B) ≤ Z → Z ≤ min ((len : ℝ) ^ (1 / 4 : ℝ)) (Real.exp (Real.log (X : ℝ) / Real.log (Real.log (X : ℝ)))) →
        let L : ℝ := Real.log (X : ℝ)
        let L2 : ℝ := Real.log (Real.log (X : ℝ))
        let bsum : ℝ := ∑ r ∈ Finset.range (Nat.floor Z + 1), if Nat.Prime r ∧ L ^ B < (r : ℝ) ∧ (r : ℝ) ≤ Z then 1 / (r : ℝ) else 0
        let betaZ : ℝ := 1 - (1 - bsum / L2) ^ (j - 1)
        ∃ E : Finset ℕ, E ⊆ (Finset.Icc a (a + len)).filter Even ∧ (E.card : ℝ) ≤ (len : ℝ) / L ^ A ∧
          ∀ N ∈ Finset.Icc a (a + len), Even N → N ∉ E →
            let cnt : ℕ := ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j ∧ ∃ r ∈ Finset.range (Nat.floor Z + 1), Nat.Prime r ∧ L ^ B < (r : ℝ) ∧ (r : ℝ) ≤ Z ∧ r ∣ (N - p))).card
            let cntb : ℕ := ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j ∧ Squarefree (N - p) ∧ ∃ r ∈ Finset.range (Nat.floor Z + 1), Nat.Prime r ∧ L ^ B < (r : ℝ) ∧ (r : ℝ) ≤ Z ∧ r ∣ (N - p))).card
            (1 - ε) * betaZ * H j N ≤ (cnt : ℝ) ∧ (cnt : ℝ) ≤ (1 + ε) * betaZ * H j N ∧
            (1 - ε) * betaZ * H j N ≤ (cntb : ℝ) ∧ (cntb : ℝ) ≤ (1 + ε) * betaZ * H j N ∧
            (betaZ - ε) * H j N ≤ (piJb_ j N : ℝ) ∧ (piJb_ j N : ℝ) ≤ (piJ_ j N : ℝ) ∧ (piJ_ j N : ℝ) ≤ (4 - 3 * betaZ + ε) * H j N := by
  intro C₂ S H piJ_ piJb_ _pi j hj A hA ε hε B
  have hB100 : (100 : ℝ) ≤ B := by dsimp [B]; linarith
  let ε' : ℝ := min (1 / 10 : ℝ) (ε / 4)
  have hε'_pos : 0 < ε' := lt_min (by norm_num) (by positivity)
  have hε'_le10 : ε' ≤ 1 / 10 := min_le_left _ _
  have hε'_le4 : ε' ≤ ε / 4 := min_le_right _ _
  -- Gather GRH minor/major arc bounds, Mertens bounds, and main-term evaluators
  obtain ⟨C_M, hCM, hMin⟩ := minor_arc_short_interval_L2 hGRH
  obtain ⟨C_maj_full, hCmaj_full, hMaj_full⟩ := major_arc_main_eval hGRH
  obtain ⟨C_maj_sub, hCmaj_sub, hMaj_sub⟩ := major_arc_main_eval_sub hGRH
  let C_maj : ℝ := max C_maj_full C_maj_sub
  have hCmaj : 0 < C_maj := lt_of_lt_of_le hCmaj_full (le_max_left _ _)
  obtain ⟨C_sd, hCsd, X0_sd, hSD_1⟩ := hSD (1 : ℝ) zero_lt_one
  obtain ⟨X_mert, hMertBds⟩ := bsum_bounds_grh hGRH hj hB100 hε'_pos
  obtain ⟨X_main, hMainHit⟩ := main_term_hit_eval hGRH hSD hj hB100 hε'_pos
  -- Properties of pR, R1g, R1f at R = 1 (for full piJ/piJb main term)
  let pR : ℕ := sInf {p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)}
  have hpR_ne : ({p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)}).Nonempty := ⟨2, Nat.prime_two, by norm_num⟩
  have hpR_mem : pR.Prime ∧ (1 : ℝ) < (pR : ℝ) := Nat.sInf_mem hpR_ne
  let R1g : ℝ := ((1 : ℝ) + ((1 : ℝ) + (pR : ℝ)) / 2) / 2
  have h1_lt_R1g : (1 : ℝ) < R1g := by dsimp [R1g]; linarith [hpR_mem.2]
  let η : ℝ := min (1 / 10 : ℝ) (ε' / 40)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le10 : η ≤ 1 / 10 := min_le_left _ _
  have hη_leε : η ≤ ε' / 40 := min_le_right _ _
  have hGam_cont : ContinuousAt (fun x : ℝ => Real.Gamma (1 + x)) 0 := by
    have hne : ∀ m : ℕ, (1 : ℝ) + 0 ≠ -(m : ℝ) := fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (Real.differentiableAt_Gamma hne).continuousAt.comp (continuousAt_const.add continuousAt_id)
  have hGam_nhds : ∀ᶠ x : ℝ in nhds (0 : ℝ), |Real.Gamma (1 + x) - 1| < η := by
    have h1 := hGam_cont.tendsto.eventually (Metric.ball_mem_nhds (Real.Gamma (1 + 0)) hη_pos)
    filter_upwards [h1] with x hx
    simpa [Metric.mem_ball, Real.dist_eq] using hx
  obtain ⟨δ_Γ, hδΓ_pos, hδΓ⟩ := Metric.eventually_nhds_iff.mp hGam_nhds
  let r' : ℕ := j - 1
  have hr'_pos : 1 ≤ r' := by dsimp [r']; omega
  have hr'_R_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast hr'_pos
  have hL_atTop : Filter.Tendsto (fun x : ℝ => Real.log x) Filter.atTop Filter.atTop := Real.tendsto_log_atTop
  have hL2_atTop : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlog_vs_sqrt : ∀ K : ℝ, 0 < K →
      ∀ᶠ x : ℝ in Filter.atTop, K * Real.log (Real.log x) ≤ Real.sqrt (Real.log x) := by
    intro K hK
    have h0 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
    filter_upwards [(h0.comp hL_atTop).eventually (Iio_mem_nhds (show 0 < 1 / K by positivity)),
      hL_atTop.eventually_ge_atTop (3 : ℝ)] with x hx hL3
    simp only [Function.comp_apply, Set.mem_Iio, Real.rpow_one] at hx
    rw [← Real.sqrt_eq_rpow] at hx
    have hsq_pos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr (by linarith)
    rw [div_lt_div_iff₀ hsq_pos hK] at hx; linarith
  have hpoly_vs_x14 : ∀ P : ℝ, ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ P ≤ x ^ (1 / 4 : ℝ) := by
    intro P
    have h0 := (isLittleO_log_rpow_rpow_atTop P (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero
    filter_upwards [h0.eventually (Iio_mem_nhds zero_lt_one), Filter.eventually_ge_atTop (2 : ℝ)] with x hx _
    exact ((div_lt_one (Real.rpow_pos_of_pos (by linarith) (1 / 4))).mp hx).le
  have hL3_vs_L2 : ∀ c : ℝ, 0 < c →
      ∀ᶠ x : ℝ in Filter.atTop, 12 * Real.log (Real.log (Real.log x)) + 34 ≤ c * Real.log (Real.log x) := by
    intro c hc
    have h0 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    filter_upwards [(h0.comp hL2_atTop).eventually (Iio_mem_nhds (show 0 < c / 24 by positivity)),
      hL2_atTop.eventually_ge_atTop (max 10 (68 / c))] with x hx hL2
    simp only [Function.comp_apply, Set.mem_Iio, Real.rpow_one] at hx
    have hL2_pos : 0 < Real.log (Real.log x) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hL2)
    have h1 : 12 * Real.log (Real.log (Real.log x)) < (c / 2) * Real.log (Real.log x) := by
      have := (div_lt_iff₀ hL2_pos).mp hx; linarith
    have h2 : 34 ≤ (c / 2) * Real.log (Real.log x) := by
      have := (div_le_iff₀ hc).mp (le_trans (le_max_right _ _) hL2); linarith
    linarith
  let c_small : ℝ := min (1 / 4 : ℝ) (η / (100 * ((r' : ℝ) + 1)))
  have hc_small_pos : 0 < c_small := lt_min (by norm_num) (by positivity)
  let M_L2 : ℝ := max 1000 (max (16 * ((Nat.factorial r' : ℕ) : ℝ))
    (max (4 * (r' : ℝ) / δ_Γ) (max (100 * ((r' : ℝ) + 1) / η)
      (100 * (4 * C_sd + 100) * ((r' : ℝ) + 1) / ε'))))
  let M_L : ℝ := max (100000000 : ℝ) (max (1000 * (C_M + C_maj + C_sd + 100) * (1 + Real.exp 130))
    (max ((1000 / ε') ^ 2) (1000 * (A + 100))))
  have hEv : ∀ᶠ x : ℝ in Filter.atTop,
      (100000 : ℝ) ≤ x ∧ X0_sd ≤ x ∧
      M_L ≤ Real.log x ∧
      M_L2 ≤ Real.log (Real.log x) ∧
      ((A + 120) * Real.log (Real.log x) ≤ 10 * Real.sqrt (Real.log x)) ∧
      ((1000000 : ℝ) * Real.log (Real.log x) ≤ Real.sqrt (Real.log x)) ∧
      ((Real.log x) ^ (100 : ℝ) ≤ x ^ (1 / 4 : ℝ)) ∧
      (12 * Real.log (Real.log (Real.log x)) + 34 ≤ c_small * Real.log (Real.log x)) := by
    filter_upwards [Filter.eventually_ge_atTop (100000 : ℝ),
      Filter.eventually_ge_atTop X0_sd,
      hL_atTop.eventually_ge_atTop M_L,
      hL2_atTop.eventually_ge_atTop M_L2,
      hlog_vs_sqrt ((A + 120) / 10) (by positivity),
      hlog_vs_sqrt (1000000 : ℝ) (by norm_num),
      hpoly_vs_x14 100,
      hL3_vs_L2 c_small hc_small_pos] with x h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, by linarith, h6, h7, h8⟩
  obtain ⟨X_thresh, hX_thresh⟩ := Filter.eventually_atTop.mp hEv
  refine ⟨max X_mert (max X_main (max 100000 (⌈X_thresh⌉₊ + 1))), ?_⟩
  intro X hX a len ha hlen_hi hlen_lo Z hZ_lo hZ_hi L L2 bsum betaZ
  have hX_ge_mert : X_mert ≤ X := le_trans (le_max_left _ _) hX
  have hX_ge_main : X_main ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX_ge_thresh : X_thresh ≤ (X : ℝ) := by
    have h1 : (⌈X_thresh⌉₊ : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (show ⌈X_thresh⌉₊ ≤ X by
        have := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX; omega)
    exact (Nat.le_ceil X_thresh).trans h1
  obtain ⟨hX1000R, hXsd, hL_ML, hL2_ML2, hL2_sq10, hL2_sq6, hL100_x14, hsN_csmall⟩ :=
    hX_thresh (X : ℝ) hX_ge_thresh
  have hX1000 : 1000 ≤ X := by
    have := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX; omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hL_ge_1e8 : (100000000 : ℝ) ≤ L := le_trans (le_max_left _ _) hL_ML
  have hL_pos : 0 < L := by linarith
  have hL2_ge_1000 : (1000 : ℝ) ≤ L2 := le_trans (le_max_left _ _) hL2_ML2
  have hL2_pos : 0 < L2 := by linarith
  have hsqL_ge_1e4 : (10000 : ℝ) ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hsqL_le_L : 10000 * Real.sqrt L ≤ L := by
    have h1 := mul_le_mul_of_nonneg_right hsqL_ge_1e4 (Real.sqrt_nonneg L)
    rwa [Real.mul_self_sqrt hL_pos.le] at h1
  -- Circle method parameters (identical to KcOmegaVeryShortAsymptotic)
  let Q₀ : ℝ := Real.exp (100 * Real.sqrt L)
  let Q₁ : ℝ := Real.exp (400 * Real.sqrt L)
  let Y_sm : ℝ := (X : ℝ) ^ (1 / (200 * L2))
  let M₀ : ℕ := ⌊(X : ℝ) / L ^ (20 : ℝ)⌋₊
  let R_tent : ℕ := Nat.log 2 (2 * X / M₀)
  let Q_max : ℕ := ⌊(len : ℝ) / L ^ (A + 50)⌋₊
  -- Clamped threshold Z' := min Z Y_sm
  let Z' : ℝ := min Z Y_sm
  have hZ_exp : Z ≤ Real.exp (L / L2) := hZ_hi.trans (min_le_right _ _)
  obtain ⟨_, hL2B_le_Y, hY_le_exp, hZ_bds_all, hY_beta⟩ := hMertBds X hX_ge_mert
  have hZ'_lo : L ^ (2 * B) ≤ Z' := le_min hZ_lo hL2B_le_Y
  have hZ'_le_Y : Z' ≤ Y_sm := min_le_right _ _
  have hZ'_le_Z : Z' ≤ Z := min_le_left _ _
  have hZ'_exp : Z' ≤ Real.exp (L / L2) := hZ'_le_Y.trans hY_le_exp
  obtain ⟨_, hbsumZ_le, _, hbetaZ_lo, hbetaZ_hi⟩ := hZ_bds_all Z hZ_lo hZ_exp
  obtain ⟨_, hbsumZ'_le, _, hbetaZ'_lo, hbetaZ'_hi⟩ := hZ_bds_all Z' hZ'_lo hZ'_exp
  have hbsum_eq_def : bsum = bsumDef L B Z := rfl
  have hbeta_eq_def : betaZ = betaZDef j L L2 B Z := rfl
  rw [← hbeta_eq_def] at hbetaZ_lo hbetaZ_hi
  have hbetaZ_pos : 0 < betaZ := lt_of_lt_of_le (by positivity) hbetaZ_lo
  -- Basic parameter inequalities
  have hQ₀_ge1 : 1 ≤ Q₀ := Real.one_le_exp (by positivity)
  have hQ₁_ge1 : 1 ≤ Q₁ := Real.one_le_exp (by positivity)
  have hLA120_le_exp10 : L ^ (A + 120) ≤ Real.exp (10 * Real.sqrt L) := by
    rw [Real.rpow_def_of_pos hL_pos, mul_comm]; exact Real.exp_le_exp.mpr hL2_sq10
  have hLA120_le_Q₀ : L ^ (A + 120) ≤ Q₀ :=
    hLA120_le_exp10.trans (Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg L]))
  have hQ03Q12_eq : Q₀ ^ 3 * Q₁ ^ 2 = Real.exp (1100 * Real.sqrt L) := by
    dsimp [Q₀, Q₁]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hQ03Q12_le_x14 : Q₀ ^ 3 * Q₁ ^ 2 ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hQ03Q12_eq, Real.rpow_def_of_pos hX_pos]
    exact Real.exp_le_exp.mpr (by change 1100 * Real.sqrt L ≤ L * (1 / 4); linarith)
  have hQ₀_le_x14 : Q₀ ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Q₀ ≤ Q₀ ^ 3 * Q₁ ^ 2 := by
      have hQ03 : Q₀ ≤ Q₀ ^ 3 := by
        calc Q₀ = Q₀ * 1 * 1 := by ring
          _ ≤ Q₀ * Q₀ * Q₀ := mul_le_mul (mul_le_mul_of_nonneg_left hQ₀_ge1 (by linarith)) hQ₀_ge1 zero_le_one (by positivity)
          _ = Q₀ ^ 3 := by ring
      nlinarith only [hQ₀_ge1, hQ03, one_le_pow₀ hQ₁_ge1 (n := 2)]
    exact h1.trans hQ03Q12_le_x14
  have hdisj : 2 * Q₀ ^ 2 * Q₁ < (X : ℝ) := by
    have hprod : 2 * Q₀ ^ 2 * Q₁ ≤ Q₀ ^ 3 * Q₁ ^ 2 := by
      have h2 : (2 : ℝ) ≤ Q₀ := by
        have : L ≤ L ^ (A + 120) := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : (1 : ℝ) ≤ A + 120)
        linarith
      have hQ12 : Q₁ ≤ Q₁ ^ 2 := by nlinarith only [hQ₁_ge1]
      have hstep1 : 2 * Q₀ ^ 2 ≤ Q₀ ^ 3 := by
        have := mul_le_mul_of_nonneg_right h2 (sq_nonneg Q₀); linarith [show Q₀ * Q₀ ^ 2 = Q₀ ^ 3 by ring]
      exact mul_le_mul hstep1 hQ12 (by linarith) (by positivity)
    have hlt : (X : ℝ) ^ (1 / 4 : ℝ) < (X : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < (X : ℝ)) (by norm_num : (1 / 4 : ℝ) < 1)
    exact (hprod.trans hQ03Q12_le_x14).trans_lt hlt
  have hL20_le_x14 : L ^ (20 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hL100_x14
  have hx14_le_sqrt : (X : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hX_div_L20 : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) / L ^ (20 : ℝ) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
    have h1 := mul_le_mul_of_nonneg_left hL20_le_x14 (Real.rpow_pos_of_pos hX_pos (3 / 4)).le
    rw [← Real.rpow_add hX_pos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one] at h1; exact h1
  have hM₀_ge500 : 500 ≤ M₀ := by
    refine Nat.le_floor ?_
    have h500 : (500 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : (500 : ℝ) ^ (4 : ℝ) ≤ (X : ℝ) ^ (3 : ℝ) := by
        have : (500 : ℝ) ^ 4 ≤ (100000 : ℝ) ^ 3 := by norm_num
        simpa [Real.rpow_natCast] using this.trans (pow_le_pow_left₀ (by norm_num) hX1000R 3)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hX_pos.le] at h2; norm_num at h2; exact h2
    exact h500.trans hX_div_L20
  have hM₀_le_real : (M₀ : ℝ) ≤ (X : ℝ) / L ^ (20 : ℝ) := Nat.floor_le (by positivity)
  have h4M₀_le_X : 4 * M₀ ≤ X := by
    have hL20_ge4 : (4 : ℝ) ≤ L ^ (20 : ℝ) := by
      have : L ≤ L ^ (20 : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num : (1 : ℝ) ≤ 20)
      linarith
    have h2 : 4 * (M₀ : ℝ) ≤ (X : ℝ) := by
      have h3 := mul_le_mul_of_nonneg_left hM₀_le_real (by norm_num : (0 : ℝ) ≤ 4)
      have h4 : 4 * ((X : ℝ) / L ^ (20 : ℝ)) ≤ (X : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ (Real.rpow_pos_of_pos hL_pos _)]; nlinarith only [hX_pos, hL20_ge4]
      exact h3.trans h4
    exact_mod_cast h2
  have hRcov : 2 * X ≤ 2 ^ (R_tent + 1) * M₀ := by
    have h1 : 2 * X / M₀ < 2 ^ (R_tent + 1) := Nat.lt_pow_succ_log_self (by norm_num) (2 * X / M₀)
    have h2 : 2 * X < (2 * X / M₀ + 1) * M₀ := by
      have hdm := Nat.div_add_mod (2 * X) M₀; have hml := Nat.mod_lt (2 * X) (by omega : 0 < M₀); nlinarith only [hdm, hml]
    have h3 : (2 * X / M₀ + 1) * M₀ ≤ 2 ^ (R_tent + 1) * M₀ := Nat.mul_le_mul_right M₀ (by omega)
    omega
  have hRmax : 4 * (2 ^ R_tent * M₀) ≤ 8 * X := by
    have h1 : 2 ^ R_tent ≤ 2 * X / M₀ := Nat.pow_log_le_self 2 (Nat.div_pos (by omega) (by omega)).ne'
    have h2 : 2 ^ R_tent * M₀ ≤ 2 * X := (Nat.mul_le_mul_right M₀ h1).trans (Nat.div_mul_le_self (2 * X) M₀)
    omega
  have hRtent_le : ((R_tent + 1 : ℕ) : ℝ) ≤ 3 * L := by
    have h1 : 2 ^ R_tent ≤ 2 * X := (Nat.pow_log_le_self 2 (Nat.div_pos (by omega) (by omega)).ne').trans (Nat.div_le_self _ _)
    have hlog := Real.log_le_log (by positivity) (show ((2 ^ R_tent : ℕ) : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast h1)
    rw [Nat.cast_pow, Real.log_pow] at hlog
    have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by
      have h1' : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith only [hsq, he, Real.exp_pos (1 / 2 : ℝ)]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1'
    have hlog2X : Real.log (2 * (X : ℝ)) ≤ L + 1 := by
      rw [Real.log_mul (by norm_num) hX_pos.ne']
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    push_cast; norm_num at hlog
    nlinarith only [hlog, hlog2_ge, hlog2X, hL_ge_1e8, Nat.cast_nonneg (α := ℝ) R_tent]
  -- Bounds on len and Q_max using len ≥ L ^ (8 * B)
  have h8B_ge : 2 * A + 200 ≤ 8 * B := by dsimp [B]; linarith
  have hlen_ge_L2A : L ^ (2 * A + 200) ≤ (len : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) h8B_ge).trans hlen_lo
  have hlen_le_X : len ≤ X := by omega
  have hlen_ge4 : 4 ≤ len := by
    have h1 : (4 : ℝ) ≤ L ^ (2 * A + 200) := by
      have : L ≤ L ^ (2 * A + 200) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by linarith : (1 : ℝ) ≤ 2 * A + 200)
      linarith
    exact_mod_cast h1.trans hlen_ge_L2A
  have hlen_div_ge : L ^ (A + 150) ≤ (len : ℝ) / L ^ (A + 50) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _), ← Real.rpow_add hL_pos,
        show (A + 150) + (A + 50) = 2 * A + 200 by ring]
    exact hlen_ge_L2A
  have hQmax4 : 4 ≤ Q_max := by
    refine Nat.le_floor ?_
    have h1 : (4 : ℝ) ≤ L ^ (A + 150) := by
      have : L ≤ L ^ (A + 150) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by linarith : (1 : ℝ) ≤ A + 150)
      linarith
    exact h1.trans hlen_div_ge
  have hQmax_le_2M₀ : Q_max ≤ 2 * M₀ := by
    have h1 : (Q_max : ℝ) ≤ (len : ℝ) / L ^ (A + 50) := Nat.floor_le (by positivity)
    have h2 : (len : ℝ) / L ^ (A + 50) ≤ (X : ℝ) / L ^ (A + 50) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlen_le_X) (by positivity)
    have h3 : (X : ℝ) / L ^ (A + 50) ≤ (X : ℝ) / L ^ (20 : ℝ) - 1 := by
      have hsplit : L ^ (A + 50) = L ^ (20 : ℝ) * L ^ (A + 30) := by rw [← Real.rpow_add hL_pos]; congr 1; ring
      have hL30 : (4 : ℝ) ≤ L ^ (A + 30) := by
        have : L ≤ L ^ (A + 30) := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by linarith : (1 : ℝ) ≤ A + 30)
        linarith
      have hhalf : (X : ℝ) / L ^ (A + 50) ≤ ((X : ℝ) / L ^ (20 : ℝ)) / 4 := by
        rw [hsplit, div_div]
        exact div_le_div_of_nonneg_left hX_pos.le (by positivity) (mul_le_mul_of_nonneg_left hL30 (by positivity))
      have hM500R : (500 : ℝ) ≤ (X : ℝ) / L ^ (20 : ℝ) :=
        (by exact_mod_cast hM₀_ge500 : (500 : ℝ) ≤ (M₀ : ℝ)).trans hM₀_le_real
      linarith
    have h4 : (X : ℝ) / L ^ (20 : ℝ) - 1 ≤ (M₀ : ℝ) := by linarith [Nat.lt_floor_add_one ((X : ℝ) / L ^ (20 : ℝ))]
    exact_mod_cast (show (Q_max : ℝ) ≤ 2 * (M₀ : ℝ) by linarith)
  -- Y_sm properties
  have hsqrt_Ysm : Real.sqrt Y_sm = Real.exp (L / (400 * L2)) := by
    dsimp [Y_sm]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le, Real.rpow_def_of_pos hX_pos]; congr 1; ring
  have hQ3Q2L_le_sqY : Q₀ ^ 3 * Q₁ ^ 2 * L ^ (100 : ℝ) ≤ Real.sqrt Y_sm := by
    rw [hQ03Q12_eq, hsqrt_Ysm, Real.rpow_def_of_pos hL_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_; rw [le_div_iff₀ (by positivity)]
    have h1 : Real.sqrt L * L2 ≤ L / 1000000 := by
      have := mul_le_mul_of_nonneg_left hL2_sq6 (Real.sqrt_nonneg L)
      rw [← mul_assoc, mul_comm (Real.sqrt L) (1000000 : ℝ), mul_assoc, Real.mul_self_sqrt hL_pos.le] at this; linarith
    have h3 : L2 * L2 ≤ L / 1000000 := (mul_le_mul_of_nonneg_right (by linarith) hL2_pos.le).trans h1
    change (1100 * Real.sqrt L + L2 * 100) * (400 * L2) ≤ L; nlinarith only [h1, h3, hL_pos]
  have hL100_le_sqY : L ^ (100 : ℝ) ≤ Real.sqrt Y_sm := by
    have h1 : (1 : ℝ) ≤ Q₀ ^ 3 * Q₁ ^ 2 := by
      simpa using mul_le_mul (one_le_pow₀ hQ₀_ge1 (n := 3)) (one_le_pow₀ hQ₁_ge1 (n := 2)) zero_le_one (by positivity)
    exact (le_mul_of_one_le_left (by positivity) h1).trans hQ3Q2L_le_sqY
  have hYsm_ge16 : 16 ≤ Y_sm := by
    have h4 : (4 : ℝ) ≤ Real.sqrt Y_sm := by
      have : L ≤ L ^ (100 : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num : (1 : ℝ) ≤ 100)
      linarith
    have hsq := pow_le_pow_left₀ (by norm_num) h4 2
    rw [Real.sq_sqrt (by dsimp [Y_sm]; positivity)] at hsq; linarith
  have hYsm_le_X : Y_sm ≤ (X : ℝ) := by
    dsimp [Y_sm]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (X : ℝ))
      (by rw [div_le_one (by positivity)]; linarith : 1 / (200 * L2) ≤ 1)
  have hYsm_ge_sq : Real.sqrt Y_sm ≤ Y_sm := by
    have h1 : (1 : ℝ) ≤ Real.sqrt Y_sm := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ Y_sm by linarith); rwa [Real.sqrt_one] at this
    nlinarith only [h1, Real.sq_sqrt (show 0 ≤ Y_sm by linarith)]
  -- Minor-arc integrals for BOTH full (S_j) and filtered (S_j_sub with hasHitPrime (L^B) Z')
  let P_hit : ℕ → Prop := hasHitPrime (L ^ B) Z'
  let I_minor_full : Bool → ℕ → ℂ := fun sqfree N =>
    ∫ β in (0 : ℝ)..1,
      if β ∈ minorArcs X Q₀ Q₁ then S_total M₀ R_tent β * S_j X Y_sm j sqfree β * ee (-(N : ℝ) * β) else 0
  let I_minor_sub : Bool → ℕ → ℂ := fun sqfree N =>
    ∫ β in (0 : ℝ)..1,
      if β ∈ minorArcs X Q₀ Q₁ then S_total M₀ R_tent β * S_j_sub X Y_sm j sqfree P_hit β * ee (-(N : ℝ) * β) else 0
  let E_full : Bool → Finset ℕ := fun sqfree =>
    (Finset.Icc a (a + len)).filter (fun N => (X : ℝ) / L ^ (5 : ℝ) < ‖I_minor_full sqfree N‖)
  let E_sub_pair : Bool → Finset ℕ := fun sqfree =>
    (Finset.Icc a (a + len)).filter (fun N => (X : ℝ) / L ^ (5 : ℝ) < ‖I_minor_sub sqfree N‖)
  -- Uniform MF bound from minor_arc_short_interval_L2: ≤ X / L ^ (A + 25)
  have hMF_bd : ∀ θ : ℝ,
      ∫ β in (θ - 1 / (4 * (len : ℝ)))..(θ + 1 / (4 * (len : ℝ))),
        (if β ∈ minorArcs X Q₀ Q₁ then ‖S_total M₀ R_tent β‖ ^ 2 else 0) ≤
      (X : ℝ) / L ^ (A + 25) := by
    intro θ
    have hQ₁half : Q₁ / (X : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hX_pos]; nlinarith only [one_le_pow₀ hQ₀_ge1 (n := 2), hQ₁_ge1, hdisj]
    have hM := hMin X M₀ R_tent len Q_max Q₀ Q₁ (by omega) hM₀_ge500 hRmax hlen_ge4 hQmax4 hQmax_le_2M₀
      hQ₀_ge1 hQ₁_ge1 hQ₁half θ
    refine hM.trans ?_
    have hlog16 : Real.log (16 * (X : ℝ) + 2) ≤ 2 * L := by
      have h2 := Real.log_le_log (by positivity) (by nlinarith only [hX1000R] : 16 * (X : ℝ) + 2 ≤ (X : ℝ) ^ 2)
      rw [Real.log_pow] at h2; simpa [L] using h2
    have hlog16_nn : 0 ≤ Real.log (16 * (X : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hT1 : (X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 4 / Q₀ ^ 2 ≤ (X : ℝ) / L ^ (A + 40) := by
      have h1 : (Real.log (16 * (X : ℝ) + 2)) ^ 4 ≤ 16 * L ^ (4 : ℝ) := by
        have hp := pow_le_pow_left₀ hlog16_nn hlog16 4
        rw [show L ^ (4 : ℝ) = L ^ 4 by exact_mod_cast Real.rpow_natCast L 4]; linarith [show (2 * L) ^ 4 = 16 * L ^ 4 by ring]
      have hQ02 : L ^ (A + 120) ≤ Q₀ ^ 2 := hLA120_le_Q₀.trans (by nlinarith only [hQ₀_ge1])
      have h2 : 16 * L ^ (4 : ℝ) / Q₀ ^ 2 ≤ 1 / L ^ (A + 40) := by
        refine (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL_pos _) hQ02).trans ?_
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _), one_mul]
        have h3 : 16 * L ^ (4 : ℝ) * L ^ (A + 40) ≤ L ^ (A + 45) := by
          have hrhs : L ^ (A + 45) = (L ^ (4 : ℝ) * L ^ (A + 40)) * L := by
            rw [show A + 45 = ((4 : ℝ) + (A + 40)) + 1 by ring, Real.rpow_add hL_pos, Real.rpow_add hL_pos, Real.rpow_one]
          rw [hrhs]
          have h16 : (16 : ℝ) ≤ L := by linarith
          calc 16 * L ^ (4 : ℝ) * L ^ (A + 40) = (L ^ (4 : ℝ) * L ^ (A + 40)) * 16 := by ring
            _ ≤ (L ^ (4 : ℝ) * L ^ (A + 40)) * L := mul_le_mul_of_nonneg_left h16 (by positivity)
        exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      calc (X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 4 / Q₀ ^ 2
          ≤ (X : ℝ) * (16 * L ^ (4 : ℝ)) / Q₀ ^ 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hX_pos.le) (by positivity)
        _ = (X : ℝ) * (16 * L ^ (4 : ℝ) / Q₀ ^ 2) := by ring
        _ ≤ (X : ℝ) * (1 / L ^ (A + 40)) := mul_le_mul_of_nonneg_left h2 hX_pos.le
        _ = (X : ℝ) / L ^ (A + 40) := by ring
    have hT2 : (X : ℝ) / Q₁ ≤ (X : ℝ) / L ^ (A + 40) := by
      have hQ1_ge : L ^ (A + 40) ≤ Q₁ :=
        ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hLA120_le_Q₀).trans
          (Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg L]))
      exact div_le_div_of_nonneg_left hX_pos.le (Real.rpow_pos_of_pos hL_pos _) hQ1_ge
    have hT34 : ((Q_max : ℝ) / (len : ℝ) + 1 / (Q_max : ℝ)) * (X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 6 +
        (Q_max : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 6 ≤ 3 * ((X : ℝ) / L ^ (A + 40)) := by
      have hlog6 : (Real.log (16 * (X : ℝ) + 2)) ^ 6 ≤ 64 * L ^ (6 : ℝ) := by
        have hp := pow_le_pow_left₀ hlog16_nn hlog16 6
        rw [show L ^ (6 : ℝ) = L ^ 6 by exact_mod_cast Real.rpow_natCast L 6]; linarith [show (2 * L) ^ 6 = 64 * L ^ 6 by ring]
      have hQmax_div_len : (Q_max : ℝ) / (len : ℝ) ≤ 1 / L ^ (A + 50) := by
        rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < len by omega)) (Real.rpow_pos_of_pos hL_pos _), one_mul]
        have h := (le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _)).mp (Nat.floor_le (show 0 ≤ (len : ℝ) / L ^ (A + 50) by positivity))
        dsimp [Q_max]; linarith
      have hinv_Qmax : 1 / (Q_max : ℝ) ≤ 2 / L ^ (A + 50) := by
        have h1 : (len : ℝ) / L ^ (A + 50) / 2 ≤ (Q_max : ℝ) := by
          have hlt := Nat.lt_floor_add_one ((len : ℝ) / L ^ (A + 50))
          have h4 : (4 : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast hQmax4
          dsimp [Q_max] at h4 ⊢; linarith
        have h2 : L ^ (A + 50) ≤ (len : ℝ) / L ^ (A + 50) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hlen_div_ge
        rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < Q_max by omega)) (Real.rpow_pos_of_pos hL_pos _)]; linarith
      have hQmax_le_X : (Q_max : ℝ) ≤ (X : ℝ) / L ^ (A + 50) :=
        (Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_right (by exact_mod_cast hlen_le_X) (by positivity))
      have hL6_A50 : 192 * L ^ (6 : ℝ) / L ^ (A + 50) ≤ 2 / L ^ (A + 40) := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _)]
        have h1 : 192 * L ^ (6 : ℝ) * L ^ (A + 40) ≤ L ^ (A + 47) := by
          have hrhs : L ^ (A + 47) = (L ^ (6 : ℝ) * L ^ (A + 40)) * L := by
            rw [show A + 47 = ((6 : ℝ) + (A + 40)) + 1 by ring, Real.rpow_add hL_pos, Real.rpow_add hL_pos, Real.rpow_one]
          rw [hrhs]
          have h192 : (192 : ℝ) ≤ L := by linarith
          calc 192 * L ^ (6 : ℝ) * L ^ (A + 40) = (L ^ (6 : ℝ) * L ^ (A + 40)) * 192 := by ring
            _ ≤ (L ^ (6 : ℝ) * L ^ (A + 40)) * L := mul_le_mul_of_nonneg_left h192 (by positivity)
        have h2 := h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : A + 47 ≤ A + 50))
        linarith [Real.rpow_pos_of_pos hL_pos (A + 50)]
      have hpartA : ((Q_max : ℝ) / (len : ℝ) + 1 / (Q_max : ℝ)) * (X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 6 ≤
          2 * ((X : ℝ) / L ^ (A + 40)) := by
        have h1 : ((Q_max : ℝ) / (len : ℝ) + 1 / (Q_max : ℝ)) * (X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 6 ≤
            (X : ℝ) * (192 * L ^ (6 : ℝ) / L ^ (A + 50)) := by
          have hsum : (Q_max : ℝ) / (len : ℝ) + 1 / (Q_max : ℝ) ≤ 3 / L ^ (A + 50) := by
            linarith [show 1 / L ^ (A + 50) + 2 / L ^ (A + 50) = 3 / L ^ (A + 50) by ring]
          have := mul_le_mul (mul_le_mul_of_nonneg_right hsum hX_pos.le) hlog6 (by positivity) (by positivity)
          linarith [show (3 / L ^ (A + 50)) * (X : ℝ) * (64 * L ^ (6 : ℝ)) = (X : ℝ) * (192 * L ^ (6 : ℝ) / L ^ (A + 50)) by ring]
        exact h1.trans ((mul_le_mul_of_nonneg_left hL6_A50 hX_pos.le).trans (le_of_eq (by ring)))
      have hpartB : (Q_max : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 6 ≤ (X : ℝ) / L ^ (A + 40) := by
        have h1 := mul_le_mul hQmax_le_X hlog6 (by positivity) (by positivity)
        rw [show (X : ℝ) / L ^ (A + 50) * (64 * L ^ (6 : ℝ)) = (X : ℝ) * (64 * L ^ (6 : ℝ) / L ^ (A + 50)) by ring] at h1
        have h2 : 64 * L ^ (6 : ℝ) / L ^ (A + 50) ≤ 1 / L ^ (A + 40) := by
          have hpos40 : 0 < 1 / L ^ (A + 40) := by positivity
          linarith [show 64 * L ^ (6 : ℝ) / L ^ (A + 50) = (192 * L ^ (6 : ℝ) / L ^ (A + 50)) / 3 by ring,
                    show 2 / L ^ (A + 40) = 2 * (1 / L ^ (A + 40)) by ring]
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 hX_pos.le).trans (le_of_eq (by ring)))
      linarith
    have hR2 : ((R_tent + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * L ^ (2 : ℝ) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hRtent_le 2
      rw [show L ^ (2 : ℝ) = L ^ 2 by exact_mod_cast Real.rpow_natCast L 2]; rw [mul_pow] at this; linarith
    have hCM_le : 45 * C_M ≤ L :=
      (by nlinarith only [hCM, hCmaj, hCsd, Real.exp_pos 130] : 45 * C_M ≤ 1000 * (C_M + C_maj + C_sd + 100) * (1 + Real.exp 130)).trans
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ML)
    have hCM_L : C_M * (9 * L ^ (2 : ℝ)) * 5 ≤ L ^ (15 : ℝ) := by
      have h2 : 45 * C_M * L ^ (2 : ℝ) ≤ L ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.rpow_add hL_pos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right hCM_le (by positivity)
      linarith [h2, Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num : (3 : ℝ) ≤ 15)]
    have hsum4 : (X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 4 / Q₀ ^ 2 + (X : ℝ) / Q₁ +
        ((Q_max : ℝ) / (len : ℝ) + 1 / (Q_max : ℝ)) * (X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 6 +
        (Q_max : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 6 ≤ 5 * ((X : ℝ) / L ^ (A + 40)) := by
      linarith only [hT1, hT2, hT34]
    have htot := mul_le_mul (mul_le_mul_of_nonneg_left hR2 hCM.le) hsum4 (by positivity) (by positivity)
    rw [show C_M * (9 * L ^ (2 : ℝ)) * (5 * ((X : ℝ) / L ^ (A + 40))) = (C_M * (9 * L ^ (2 : ℝ)) * 5) * ((X : ℝ) / L ^ (A + 40)) by ring] at htot
    have htot3 := htot.trans (mul_le_mul_of_nonneg_right hCM_L (by positivity))
    have hfin : L ^ (15 : ℝ) * ((X : ℝ) / L ^ (A + 40)) = (X : ℝ) / L ^ (A + 25) := by
      rw [show L ^ (A + 40) = L ^ (15 : ℝ) * L ^ (A + 25) by rw [← Real.rpow_add hL_pos]; congr 1; ring]
      field_simp [(Real.rpow_pos_of_pos hL_pos _).ne']
    linarith
  -- Markov helper for any 1-periodic continuous g with ∫_0^1 ‖g‖^2 ≤ 2 X
  have hMarkov_gen : ∀ (g : ℝ → ℂ), Continuous g → Function.Periodic g 1 →
      (∫ θ in (0 : ℝ)..1, ‖g θ‖ ^ 2 ≤ 2 * (X : ℝ)) →
      (((Finset.Icc a (a + len)).filter (fun (N : ℕ) =>
        (X : ℝ) / L ^ (5 : ℝ) < ‖∫ β in (0 : ℝ)..1,
          if β ∈ minorArcs X Q₀ Q₁ then S_total M₀ R_tent β * g β * ee (-(N : ℝ) * β) else 0‖)).card : ℝ) ≤
        10 * (len : ℝ) / L ^ (A + 15) := by
    intro g hcg hpg hL2g
    have hPars := short_interval_parseval (measurableSet_minorArcs X Q₀ Q₁) (minorArcs_periodic X Q₀ Q₁)
      (continuous_S_total M₀ R_tent) (periodic_S_total M₀ R_tent) hcg hpg a len (by omega) (by positivity) hMF_bd
    have hsum_le : ∑ N ∈ Finset.Icc a (a + len), ‖∫ β in (0 : ℝ)..1,
          if β ∈ minorArcs X Q₀ Q₁ then S_total M₀ R_tent β * g β * ee (-(N : ℝ) * β) else 0‖ ^ 2 ≤
        10 * (len : ℝ) * (X : ℝ) ^ 2 / L ^ (A + 25) := by
      have hpi : Real.pi ^ 2 / 2 * 2 ≤ 10 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
      have h1 := mul_le_mul_of_nonneg_left hL2g (show 0 ≤ (Real.pi ^ 2 / 2) * (len : ℝ) * ((X : ℝ) / L ^ (A + 25)) by positivity)
      rw [show (Real.pi ^ 2 / 2) * (len : ℝ) * ((X : ℝ) / L ^ (A + 25)) * (2 * (X : ℝ)) =
        (Real.pi ^ 2 / 2 * 2) * ((len : ℝ) * (X : ℝ) ^ 2 / L ^ (A + 25)) by ring] at h1
      have h3 := mul_le_mul_of_nonneg_right hpi (show 0 ≤ (len : ℝ) * (X : ℝ) ^ 2 / L ^ (A + 25) by positivity)
      exact (hPars.trans h1).trans (h3.trans (le_of_eq (by ring)))
    let E_g : Finset ℕ := (Finset.Icc a (a + len)).filter (fun (N : ℕ) =>
      (X : ℝ) / L ^ (5 : ℝ) < ‖∫ β in (0 : ℝ)..1,
        if β ∈ minorArcs X Q₀ Q₁ then S_total M₀ R_tent β * g β * ee (-(N : ℝ) * β) else 0‖)
    have hmarkov : (E_g.card : ℝ) * ((X : ℝ) / L ^ (5 : ℝ)) ^ 2 ≤
        ∑ N ∈ Finset.Icc a (a + len), ‖∫ β in (0 : ℝ)..1,
          if β ∈ minorArcs X Q₀ Q₁ then S_total M₀ R_tent β * g β * ee (-(N : ℝ) * β) else 0‖ ^ 2 := by
      calc (E_g.card : ℝ) * ((X : ℝ) / L ^ (5 : ℝ)) ^ 2
          = ∑ _N ∈ E_g, ((X : ℝ) / L ^ (5 : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ N ∈ E_g, ‖∫ β in (0 : ℝ)..1,
              if β ∈ minorArcs X Q₀ Q₁ then S_total M₀ R_tent β * g β * ee (-(N : ℝ) * β) else 0‖ ^ 2 :=
            Finset.sum_le_sum fun N hN => pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hN).2.le 2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hthresh_pos : 0 < ((X : ℝ) / L ^ (5 : ℝ)) ^ 2 := by positivity
    rw [← le_div_iff₀ hthresh_pos] at hmarkov
    have h1 := hmarkov.trans (div_le_div_of_nonneg_right hsum_le hthresh_pos.le)
    have hsimp : 10 * (len : ℝ) * (X : ℝ) ^ 2 / L ^ (A + 25) / ((X : ℝ) / L ^ (5 : ℝ)) ^ 2 =
        10 * (len : ℝ) / L ^ (A + 15) := by
      have hpow : L ^ (A + 25) = L ^ (A + 15) * (L ^ (5 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast (L ^ (5 : ℝ)) 2, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]
        congr 1; push_cast; ring
      rw [hpow, div_pow]; field_simp [hX_pos.ne', (Real.rpow_pos_of_pos hL_pos _).ne']
    rwa [hsimp] at h1
  -- Final exceptional set E = (E_full false ∪ E_full true ∪ E_sub_pair false ∪ E_sub_pair true).filter Even
  let E : Finset ℕ := ((E_full false ∪ E_full true) ∪ (E_sub_pair false ∪ E_sub_pair true)).filter Even
  have hE_sub : E ⊆ (Finset.Icc a (a + len)).filter Even := by
    intro N hN
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union, Finset.mem_union] at hN
    refine Finset.mem_filter.mpr ⟨?_, hN.2⟩
    rcases hN.1 with (h | h) | (h | h) <;> exact (Finset.mem_filter.mp h).1
  have hE_card : (E.card : ℝ) ≤ (len : ℝ) / L ^ A := by
    have h1 : E.card ≤ (E_full false).card + (E_full true).card + (E_sub_pair false).card + (E_sub_pair true).card := by
      have ha : E.card ≤ ((E_full false ∪ E_full true) ∪ (E_sub_pair false ∪ E_sub_pair true)).card :=
        Finset.card_le_card (Finset.filter_subset Even ((E_full false ∪ E_full true) ∪ (E_sub_pair false ∪ E_sub_pair true)))
      have hb := Finset.card_union_le (E_full false ∪ E_full true) (E_sub_pair false ∪ E_sub_pair true)
      have hc := Finset.card_union_le (E_full false) (E_full true)
      have hd := Finset.card_union_le (E_sub_pair false) (E_sub_pair true)
      omega
    have hEf : ∀ sqfree : Bool, ((E_full sqfree).card : ℝ) ≤ 10 * (len : ℝ) / L ^ (A + 15) := fun sqfree =>
      hMarkov_gen (S_j X Y_sm j sqfree) (continuous_S_j X j Y_sm sqfree) (periodic_S_j X j Y_sm sqfree)
        (L2_norm_S_j (by omega) (by linarith))
    have hEs : ∀ sqfree : Bool, ((E_sub_pair sqfree).card : ℝ) ≤ 10 * (len : ℝ) / L ^ (A + 15) := fun sqfree =>
      hMarkov_gen (S_j_sub X Y_sm j sqfree P_hit) (continuous_S_j_sub X j Y_sm sqfree P_hit)
        (periodic_S_j_sub X j Y_sm sqfree P_hit) (L2_norm_S_j_sub (by omega) (by linarith))
    have h2 : (E.card : ℝ) ≤ 40 * (len : ℝ) / L ^ (A + 15) := by
      have hR : (E.card : ℝ) ≤ ((E_full false).card : ℝ) + ((E_full true).card : ℝ) +
          ((E_sub_pair false).card : ℝ) + ((E_sub_pair true).card : ℝ) := by exact_mod_cast h1
      linarith [hEf false, hEf true, hEs false, hEs true,
        show 10 * (len : ℝ) / L ^ (A + 15) + 10 * (len : ℝ) / L ^ (A + 15) +
          10 * (len : ℝ) / L ^ (A + 15) + 10 * (len : ℝ) / L ^ (A + 15) = 40 * (len : ℝ) / L ^ (A + 15) by ring]
    refine h2.trans ?_
    have hpow : L ^ (A + 15) = L ^ A * L ^ (15 : ℝ) := Real.rpow_add hL_pos A 15
    have h40 : (40 : ℝ) ≤ L ^ (15 : ℝ) := by
      have : L ≤ L ^ (15 : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num : (1 : ℝ) ≤ 15)
      linarith
    rw [hpow, show 40 * (len : ℝ) / (L ^ A * L ^ (15 : ℝ)) = ((len : ℝ) / L ^ A) * (40 / L ^ (15 : ℝ)) by ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (Real.rpow_pos_of_pos hL_pos 15)).mpr h40)
  -- Shared smoothSet bound: ((smoothSet (2 * X) Y_sm).card : ℝ) ≤ X / L^20
  have hsmooth_bd : ((smoothSet (2 * X) Y_sm).card : ℝ) ≤ (X : ℝ) / L ^ (20 : ℝ) := by
    have hq := card_smoothSet_quant (2 * X) (by omega) hYsm_ge16
    dsimp only at hq
    have hlogY : Real.log Y_sm = L / (200 * L2) := by dsimp [Y_sm]; rw [Real.log_rpow hX_pos]; ring
    have hlogY_pos : 0 < Real.log Y_sm := by rw [hlogY]; positivity
    have hlogY_le : Real.log Y_sm ≤ L := by rw [hlogY]; exact div_le_self hL_pos.le (by linarith)
    have hu_ge : 200 * L2 ≤ Real.log ((2 * X : ℕ) : ℝ) / Real.log Y_sm := by
      rw [hlogY, le_div_iff₀ (by positivity)]
      have h1 : L ≤ Real.log ((2 * X : ℕ) : ℝ) := Real.log_le_log hX_pos (by exact_mod_cast (show X ≤ 2 * X by omega))
      have h2 : 200 * L2 * (L / (200 * L2)) = L := by field_simp [(show 200 * L2 ≠ 0 by positivity)]
      linarith
    have hexp_u : Real.exp (-(Real.log ((2 * X : ℕ) : ℝ) / Real.log Y_sm) / 2) ≤ L ^ (-(100 : ℝ)) := by
      have h2 := Real.exp_le_exp.mpr (by linarith : -(Real.log ((2 * X : ℕ) : ℝ) / Real.log Y_sm) / 2 ≤ -(100 : ℝ) * L2)
      rwa [show Real.exp (-(100 : ℝ) * L2) = L ^ (-(100 : ℝ)) by rw [Real.rpow_def_of_pos hL_pos]; congr 1; dsimp [L2]; ring] at h2
    have hlogY48 : (Real.log Y_sm) ^ 48 ≤ L ^ (48 : ℝ) := by
      rw [show L ^ (48 : ℝ) = L ^ 48 by exact_mod_cast Real.rpow_natCast L 48]
      exact pow_le_pow_left₀ hlogY_pos.le hlogY_le 48
    have hexp130_le : 2 * Real.exp 130 ≤ L :=
      (by nlinarith only [hCM, hCmaj, hCsd, Real.exp_pos 130] : 2 * Real.exp 130 ≤ 1000 * (C_M + C_maj + C_sd + 100) * (1 + Real.exp 130)).trans
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ML)
    refine hq.trans ?_
    have h1 : Real.exp 130 * ((2 * X : ℕ) : ℝ) * Real.exp (-(Real.log ((2 * X : ℕ) : ℝ) / Real.log Y_sm) / 2) *
          (Real.log Y_sm) ^ 48 ≤ (2 * Real.exp 130) * (X : ℝ) * L ^ (-(100 : ℝ)) * L ^ (48 : ℝ) := by
      rw [show Real.exp 130 * ((2 * X : ℕ) : ℝ) = (2 * Real.exp 130) * (X : ℝ) by push_cast; ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_u (by positivity)) hlogY48 (by positivity) (by positivity)
    have h2 : (2 * Real.exp 130) * (X : ℝ) * L ^ (-(100 : ℝ)) * L ^ (48 : ℝ) ≤ (X : ℝ) * L ^ (-(51 : ℝ)) := by
      have h3 : (2 * Real.exp 130) * L ^ (-(100 : ℝ)) * L ^ (48 : ℝ) ≤ L ^ (1 : ℝ) * L ^ (-(100 : ℝ)) * L ^ (48 : ℝ) := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp130_le (by positivity)) (by positivity)
      rw [show L ^ (1 : ℝ) * L ^ (-(100 : ℝ)) * L ^ (48 : ℝ) = L ^ (-(51 : ℝ)) by
        rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 1; ring] at h3
      calc (2 * Real.exp 130) * (X : ℝ) * L ^ (-(100 : ℝ)) * L ^ (48 : ℝ)
          = (X : ℝ) * ((2 * Real.exp 130) * L ^ (-(100 : ℝ)) * L ^ (48 : ℝ)) := by ring
        _ ≤ (X : ℝ) * L ^ (-(51 : ℝ)) := mul_le_mul_of_nonneg_left h3 hX_pos.le
    have h3 : (X : ℝ) * L ^ (-(51 : ℝ)) ≤ (X : ℝ) / L ^ (20 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hL_pos.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) hX_pos.le
    exact h1.trans (h2.trans h3)
  refine ⟨E, hE_sub, hE_card, ?_⟩
  intro N hN_mem hEvN hN_notE cnt cntb
  have hXN : X ≤ N := le_trans ha (Finset.mem_Icc.mp hN_mem).1
  have hN2X : N ≤ 2 * X := le_trans (Finset.mem_Icc.mp hN_mem).2 hlen_hi
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_ge : L ≤ Real.log (N : ℝ) := Real.log_le_log hX_pos (by exact_mod_cast hXN)
  have hlogN_le_2L : Real.log (N : ℝ) ≤ 2 * L := by
    have h1 := Real.log_le_log hN_pos (show (N : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast hN2X)
    rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hL2N_ge : L2 ≤ Real.log (Real.log (N : ℝ)) := Real.log_le_log hL_pos hlogN_ge
  have hL2N_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hIminor_full_bd : ∀ sqfree : Bool, ‖I_minor_full sqfree N‖ ≤ (X : ℝ) / L ^ (5 : ℝ) := by
    intro sqfree; by_contra hgt; push Not at hgt
    have hm : N ∈ E_full sqfree := Finset.mem_filter.mpr ⟨hN_mem, hgt⟩
    apply hN_notE; refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ?_, hEvN⟩
    cases sqfree
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ hm
  have hIminor_sub_bd : ∀ sqfree : Bool, ‖I_minor_sub sqfree N‖ ≤ (X : ℝ) / L ^ (5 : ℝ) := by
    intro sqfree; by_contra hgt; push Not at hgt
    have hm : N ∈ E_sub_pair sqfree := Finset.mem_filter.mpr ⟨hN_mem, hgt⟩
    apply hN_notE; refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, hEvN⟩
    cases sqfree
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ hm
  -- Lower bounds on H j N and betaZ' * H j N
  have hSstar_eq : S N = Sstar N := rfl
  have hH_ge_L2 : (X : ℝ) * L2 / (4 * L ^ (2 : ℝ)) ≤ H j N := by
    have hfact_le : 16 * ((Nat.factorial r' : ℕ) : ℝ) ≤ L2 :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2_ML2
    have hpow_ge : ((Nat.factorial r' : ℕ) : ℝ) * L2 ≤ (Real.log (Real.log (N : ℝ))) ^ r' := by
      by_cases hr1 : r' = 1
      · rw [hr1, pow_one, Nat.factorial_one, Nat.cast_one, one_mul]; exact hL2N_ge
      · have hr2 : 2 ≤ r' := by omega
        have h1 : (Real.log (Real.log (N : ℝ))) ^ 2 ≤ (Real.log (Real.log (N : ℝ))) ^ r' :=
          pow_le_pow_right₀ (by linarith) hr2
        have h2 : L2 ^ 2 ≤ (Real.log (Real.log (N : ℝ))) ^ 2 := pow_le_pow_left₀ hL2_pos.le hL2N_ge 2
        nlinarith only [h1, h2, hfact_le, hL2_pos]
    have hS1 : (1 : ℝ) ≤ Sstar N := Sstar_ge_one N
    have hlogN2 : (Real.log (N : ℝ)) ^ 2 ≤ 4 * L ^ (2 : ℝ) := by
      rw [show L ^ (2 : ℝ) = L ^ 2 by exact_mod_cast Real.rpow_natCast L 2]; nlinarith only [hlogN_pos, hlogN_le_2L]
    dsimp [H]; rw [hSstar_eq]
    have hSN_ge : (X : ℝ) ≤ Sstar N * (N : ℝ) := by
      have hXN_R : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXN
      nlinarith only [hS1, hXN_R, hX_pos]
    have hnum : (X : ℝ) * (((Nat.factorial r' : ℕ) : ℝ) * L2) ≤
        Sstar N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r' :=
      mul_le_mul hSN_ge hpow_ge (by positivity) (by positivity)
    have hden : ((Nat.factorial r' : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
        ((Nat.factorial r' : ℕ) : ℝ) * (4 * L ^ (2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogN2 (by positivity)
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
    have hcancel : (X : ℝ) * (((Nat.factorial r' : ℕ) : ℝ) * L2) /
        (((Nat.factorial r' : ℕ) : ℝ) * (4 * L ^ (2 : ℝ))) = (X : ℝ) * L2 / (4 * L ^ (2 : ℝ)) := by
      field_simp [(show ((Nat.factorial r' : ℕ) : ℝ) ≠ 0 by positivity), (Real.rpow_pos_of_pos hL_pos 2).ne']
    rwa [hcancel] at hdiv
  have hH_pos : 0 < H j N := lt_of_lt_of_le (by positivity) hH_ge_L2
  let betaZ' : ℝ := betaZDef j L L2 B Z'
  have hbetaZ'_pos : 0 < betaZ' := lt_of_lt_of_le (by positivity) hbetaZ'_lo
  have hbetaH_ge : (X : ℝ) / (16 * L ^ (2 : ℝ)) ≤ betaZ' * H j N := by
    have h1 := mul_le_mul hbetaZ'_lo hH_ge_L2 (by positivity) hbetaZ'_pos.le
    have hrew : (1 / (4 * L2)) * ((X : ℝ) * L2 / (4 * L ^ (2 : ℝ))) = (X : ℝ) / (16 * L ^ (2 : ℝ)) := by
      field_simp [hL2_pos.ne', (Real.rpow_pos_of_pos hL_pos 2).ne']; ring
    rwa [hrew] at h1
  have hX_L5_le_betaH : (X : ℝ) / L ^ (5 : ℝ) ≤ (ε' / 100) * (betaZ' * H j N) := by
    have h1 : 1600 / ε' ≤ L ^ (3 : ℝ) := by
      have hεL : (1000 / ε') ^ 2 ≤ L :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ML
      have hε_sq : 1000 / ε' ≤ Real.sqrt L := Real.le_sqrt_of_sq_le hεL
      have hsq_le : 2 * Real.sqrt L ≤ L := by linarith
      have hL3 : L ≤ L ^ (3 : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num : (1 : ℝ) ≤ 3)
      have h1600 : 1600 / ε' ≤ 2 * (1000 / ε') := by
        rw [show 2 * (1000 / ε') = 2000 / ε' by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hε'_pos.le
      linarith
    have h2 : (X : ℝ) / L ^ (5 : ℝ) = ((X : ℝ) / (16 * L ^ (2 : ℝ))) * (16 / L ^ (3 : ℝ)) := by
      rw [show L ^ (5 : ℝ) = L ^ (2 : ℝ) * L ^ (3 : ℝ) by rw [← Real.rpow_add hL_pos]; norm_num]
      field_simp [(Real.rpow_pos_of_pos hL_pos _).ne']
    rw [h2]
    have h3 : 16 / L ^ (3 : ℝ) ≤ ε' / 100 := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos 3) (by norm_num)]
      linarith only [(div_le_iff₀ hε'_pos).mp h1]
    rw [mul_comm (ε' / 100)]
    exact mul_le_mul hbetaH_ge h3 (by positivity) (mul_nonneg hbetaZ'_pos.le hH_pos.le)
  have hX_L5_le_H : (X : ℝ) / L ^ (5 : ℝ) ≤ (ε' / 100) * H j N :=
    hX_L5_le_betaH.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hH_pos.le hbetaZ'_hi) (by positivity))
  -- Shared major-arc RHS bound ≤ X / L^5
  have hMaj_rhs_le : C_maj * (
      ((R_tent + 1 : ℕ) : ℝ) * Q₀ ^ 3 * Q₁ ^ 2 * Real.sqrt (X : ℝ) * (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 +
      Q₀ ^ 3 * Q₁ ^ 2 * ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2 +
      ((R_tent + 1 : ℕ) : ℝ) * Q₀ * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁ +
      (X : ℝ) * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 *
        Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2))) +
      (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 *
        ((M₀ : ℝ) * (1 + Real.log (2 * (X : ℝ))) +
         ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * (X : ℝ) + 2)) ^ 2 +
         (X : ℝ) / (Y_sm - 2) +
         (N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm))) ≤ (X : ℝ) / L ^ (5 : ℝ) := by
    have hCmaj_le : 10 * C_maj ≤ L :=
      (by nlinarith only [hCM, hCmaj, hCsd, Real.exp_pos 130] : 10 * C_maj ≤ 1000 * (C_M + C_maj + C_sd + 100) * (1 + Real.exp 130)).trans
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ML)
    have hlog8QX : Real.log (8 * Q₀ * (X : ℝ) + 2) ≤ 2 * L := by
      have hle : 8 * Q₀ * (X : ℝ) + 2 ≤ (X : ℝ) ^ 2 := by
        have h1 : 10 * Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
          nlinarith only [show (100 : ℝ) ≤ (X : ℝ) by linarith, Real.sq_sqrt hX_pos.le, Real.sqrt_nonneg (X : ℝ)]
        nlinarith only [h1, hQ₀_le_x14.trans hx14_le_sqrt, hX1000R, Real.sqrt_nonneg (X : ℝ)]
      have h2 := Real.log_le_log (by positivity) hle; rw [Real.log_pow] at h2; simpa [L] using h2
    have hlog4QX : Real.log (4 * Q₀ * (X : ℝ) + 2) ≤ 2 * L :=
      (Real.log_le_log (by positivity) (by nlinarith only [hQ₀_ge1, hX_pos])).trans hlog8QX
    have hlog4X2 : Real.log (4 * (X : ℝ) ^ 2 + 2) ≤ 3 * L := by
      have h2 := Real.log_le_log (by positivity) (by nlinarith only [hX1000R] : 4 * (X : ℝ) ^ 2 + 2 ≤ (X : ℝ) ^ 3)
      rw [Real.log_pow] at h2; simpa [L] using h2
    have hlog2X_le : 1 + Real.log (2 * (X : ℝ)) ≤ 3 * L := by
      have h1 : Real.log (2 * (X : ℝ)) ≤ L + 1 := by
        rw [Real.log_mul (by norm_num) hX_pos.ne']
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith
    have hT1 : ((R_tent + 1 : ℕ) : ℝ) * Q₀ ^ 3 * Q₁ ^ 2 * Real.sqrt (X : ℝ) *
          (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 ≤ (X : ℝ) / L ^ (7 : ℝ) := by
      have hlg2 : (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 ≤ 4 * L ^ 2 := by
        have := pow_le_pow_left₀ (Real.log_nonneg (by nlinarith only [hQ₀_ge1, hX_pos])) hlog8QX 2; linarith
      have h12L : 12 * L ^ 3 * L ^ (7 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : 12 * L ^ 3 * L ^ (7 : ℝ) ≤ L ^ (11 : ℝ) := by
          rw [show (11 : ℝ) = (3 : ℝ) + (7 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_add hL_pos,
              Real.rpow_one, show L ^ (3 : ℝ) = L ^ 3 by exact_mod_cast Real.rpow_natCast L 3]
          have h12 : (12 : ℝ) ≤ L := by linarith
          calc 12 * L ^ 3 * L ^ (7 : ℝ) = (L ^ 3 * L ^ (7 : ℝ)) * 12 := by ring
            _ ≤ (L ^ 3 * L ^ (7 : ℝ)) * L := mul_le_mul_of_nonneg_left h12 (by positivity)
        exact h1.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hL100_x14)
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hL_pos 7)]
      have hprod1 := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hRtent_le hQ03Q12_le_x14 (by positivity) (by positivity))
        (Real.sqrt_nonneg (X : ℝ))) hlg2 (by positivity) (by positivity)
      have hX_eq : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
      calc ((R_tent + 1 : ℕ) : ℝ) * Q₀ ^ 3 * Q₁ ^ 2 * Real.sqrt (X : ℝ) * (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 * L ^ (7 : ℝ)
          = (((R_tent + 1 : ℕ) : ℝ) * (Q₀ ^ 3 * Q₁ ^ 2) * Real.sqrt (X : ℝ) * (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2) * L ^ (7 : ℝ) := by ring
        _ ≤ ((3 * L) * (X : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (X : ℝ) * (4 * L ^ 2)) * L ^ (7 : ℝ) := mul_le_mul_of_nonneg_right hprod1 (by positivity)
        _ = (12 * L ^ 3 * L ^ (7 : ℝ)) * (X : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (X : ℝ) := by ring
        _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (X : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12L (by positivity)) (Real.sqrt_nonneg _)
        _ = (X : ℝ) := hX_eq
    have hT2 : Q₀ ^ 3 * Q₁ ^ 2 * ((X : ℝ) / Real.sqrt Y_sm) *
          (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2 ≤ (X : ℝ) / L ^ (7 : ℝ) := by
      have hlg2 : (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2 ≤ 4 * L ^ (2 : ℝ) := by
        have hp := pow_le_pow_left₀ (Real.log_nonneg (by nlinarith only [hQ₀_ge1, hX_pos])) hlog4QX 2
        rw [show L ^ (2 : ℝ) = L ^ 2 by exact_mod_cast Real.rpow_natCast L 2]; linarith
      have hrat : Q₀ ^ 3 * Q₁ ^ 2 / Real.sqrt Y_sm ≤ 1 / L ^ (100 : ℝ) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (Real.rpow_pos_of_pos hL_pos 100), one_mul]; exact hQ3Q2L_le_sqY
      have h4L : 4 * L ^ (2 : ℝ) / L ^ (100 : ℝ) ≤ 1 / L ^ (7 : ℝ) := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _), one_mul]
        have h1 : 4 * L ^ (2 : ℝ) * L ^ (7 : ℝ) ≤ L ^ (10 : ℝ) := by
          rw [show (10 : ℝ) = (2 : ℝ) + (7 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_add hL_pos, Real.rpow_one]
          have h4 : (4 : ℝ) ≤ L := by linarith
          calc 4 * L ^ (2 : ℝ) * L ^ (7 : ℝ) = (L ^ (2 : ℝ) * L ^ (7 : ℝ)) * 4 := by ring
            _ ≤ (L ^ (2 : ℝ) * L ^ (7 : ℝ)) * L := mul_le_mul_of_nonneg_left h4 (by positivity)
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      calc Q₀ ^ 3 * Q₁ ^ 2 * ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2
          = (X : ℝ) * (Q₀ ^ 3 * Q₁ ^ 2 / Real.sqrt Y_sm) * (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2 := by ring
        _ ≤ (X : ℝ) * (1 / L ^ (100 : ℝ)) * (4 * L ^ (2 : ℝ)) := mul_le_mul (mul_le_mul_of_nonneg_left hrat hX_pos.le) hlg2 (by positivity) (by positivity)
        _ = (X : ℝ) * (4 * L ^ (2 : ℝ) / L ^ (100 : ℝ)) := by ring
        _ ≤ (X : ℝ) * (1 / L ^ (7 : ℝ)) := mul_le_mul_of_nonneg_left h4L hX_pos.le
        _ = (X : ℝ) / L ^ (7 : ℝ) := by ring
    have hT3 : ((R_tent + 1 : ℕ) : ℝ) * Q₀ * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁ ≤
          (X : ℝ) / L ^ (7 : ℝ) := by
      have hsqQ1 : Real.sqrt Q₁ = Q₀ ^ 2 := by dsimp [Q₀, Q₁]; rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hinvQ0 : Q₀ / Real.sqrt Q₁ ≤ 1 / L ^ (100 : ℝ) := by
        rw [hsqQ1, show Q₀ / Q₀ ^ 2 = 1 / Q₀ by field_simp [(show Q₀ ≠ 0 by positivity)]]
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL_pos 100)
          ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : (100 : ℝ) ≤ A + 120)).trans hLA120_le_Q₀)
      have h27 : 27 * L ^ (3 : ℝ) / L ^ (100 : ℝ) ≤ 1 / L ^ (7 : ℝ) := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _), one_mul]
        have h1 : 27 * L ^ (3 : ℝ) * L ^ (7 : ℝ) ≤ L ^ (11 : ℝ) := by
          rw [show (11 : ℝ) = (3 : ℝ) + (7 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_add hL_pos, Real.rpow_one]
          have h27' : (27 : ℝ) ≤ L := by linarith
          calc 27 * L ^ (3 : ℝ) * L ^ (7 : ℝ) = (L ^ (3 : ℝ) * L ^ (7 : ℝ)) * 27 := by ring
            _ ≤ (L ^ (3 : ℝ) * L ^ (7 : ℝ)) * L := mul_le_mul_of_nonneg_left h27' (by positivity)
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      have hlg2 : (1 + Real.log (2 * (X : ℝ))) ^ 2 ≤ 9 * L ^ 2 := by
        have := pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (X : ℝ) by linarith)]) hlog2X_le 2; linarith
      calc ((R_tent + 1 : ℕ) : ℝ) * Q₀ * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁
          = (X : ℝ) * (Q₀ / Real.sqrt Q₁) * (((R_tent + 1 : ℕ) : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2) := by ring
        _ ≤ (X : ℝ) * (1 / L ^ (100 : ℝ)) * ((3 * L) * (9 * L ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hinvQ0 hX_pos.le) (mul_le_mul hRtent_le hlg2 (by positivity) (by positivity)) (by positivity) (by positivity)
        _ = (X : ℝ) * (27 * L ^ (3 : ℝ) / L ^ (100 : ℝ)) := by rw [show L ^ (3 : ℝ) = L ^ 3 by exact_mod_cast Real.rpow_natCast L 3]; ring
        _ ≤ (X : ℝ) * (1 / L ^ (7 : ℝ)) := mul_le_mul_of_nonneg_left h27 hX_pos.le
        _ = (X : ℝ) / L ^ (7 : ℝ) := by ring
    have hT4 : (X : ℝ) * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 *
          Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2))) ≤ (X : ℝ) / L ^ (7 : ℝ) := by
      have hQ0_half : Q₀ ^ (-(1 / 2 : ℝ)) = Real.exp (-50 * Real.sqrt L) := by dsimp [Q₀]; rw [← Real.exp_mul]; congr 1; ring
      have hlogN2 : Real.log ((N : ℝ) + 2) ≤ 2 * L := by
        have hN2XR : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN2X
        have h2 := Real.log_le_log (by positivity) (by nlinarith only [hN2XR, hX1000R] : (N : ℝ) + 2 ≤ (X : ℝ) ^ 2)
        rw [Real.log_pow] at h2; simpa [L] using h2
      have hsq24 : 24 * Real.sqrt (Real.log ((N : ℝ) + 2)) ≤ 35 * Real.sqrt L := by
        have h1 := Real.sqrt_le_sqrt hlogN2; rw [Real.sqrt_mul (by norm_num)] at h1
        have hsq2 : 24 * Real.sqrt 2 ≤ 35 := by
          have hsq : (24 * Real.sqrt 2) ^ 2 ≤ 35 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith only [hsq, Real.sqrt_nonneg 2]
        nlinarith only [h1, hsq2, Real.sqrt_nonneg L]
      have hexp_comb : Q₀ ^ (-(1 / 2 : ℝ)) * Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2))) ≤ 1 / L ^ (120 : ℝ) := by
        rw [hQ0_half, ← Real.exp_add]
        have h2 : Real.exp (-10 * Real.sqrt L) = 1 / Real.exp (10 * Real.sqrt L) := by
          rw [show -10 * Real.sqrt L = -(10 * Real.sqrt L) by ring, Real.exp_neg, one_div]
        have h3 := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : (120 : ℝ) ≤ A + 120)).trans hLA120_le_exp10
        exact (Real.exp_le_exp.mpr (by linarith)).trans (h2 ▸ one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL_pos 120) h3)
      have hlog100 : (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 ≤ L ^ (105 : ℝ) := by
        have h2 : Real.log (2 * (X : ℝ) / Y_sm + 2) ≤ 2 * L := by
          have hleY : 2 * (X : ℝ) / Y_sm ≤ 2 * (X : ℝ) := div_le_self (by positivity) (by linarith)
          have := Real.log_le_log (by positivity) (by nlinarith only [hleY, hX1000R] : 2 * (X : ℝ) / Y_sm + 2 ≤ (X : ℝ) ^ 2)
          rw [Real.log_pow] at this; simpa [L] using this
        have h3 := pow_le_pow_left₀ (Real.log_nonneg (by linarith [show 0 ≤ 2 * (X : ℝ) / Y_sm by positivity])) h2 100
        have h2100 : (2 : ℝ) ^ 100 ≤ L ^ 5 :=
          (by norm_num : (2 : ℝ) ^ 100 ≤ (100000000 : ℝ) ^ 5).trans (pow_le_pow_left₀ (by norm_num) hL_ge_1e8 5)
        rw [mul_pow] at h3
        rw [show L ^ (105 : ℝ) = L ^ 5 * L ^ 100 by rw [show (105 : ℝ) = (5 : ℝ) + (100 : ℝ) by norm_num, Real.rpow_add hL_pos]; simp [Real.rpow_natCast]]
        exact h3.trans (mul_le_mul_of_nonneg_right h2100 (by positivity))
      have hdiv : L ^ (105 : ℝ) / L ^ (120 : ℝ) ≤ 1 / L ^ (7 : ℝ) := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _), one_mul, ← Real.rpow_add hL_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc _ = (X : ℝ) * (Q₀ ^ (-(1 / 2 : ℝ)) * Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2)))) * (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 := by ring
        _ ≤ (X : ℝ) * (1 / L ^ (120 : ℝ)) * L ^ (105 : ℝ) := mul_le_mul (mul_le_mul_of_nonneg_left hexp_comb hX_pos.le) hlog100 (by positivity) (by positivity)
        _ = (X : ℝ) * (L ^ (105 : ℝ) / L ^ (120 : ℝ)) := by ring
        _ ≤ (X : ℝ) * (1 / L ^ (7 : ℝ)) := mul_le_mul_of_nonneg_left hdiv hX_pos.le
        _ = (X : ℝ) / L ^ (7 : ℝ) := by ring
    have hT5 : (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 *
          ((M₀ : ℝ) * (1 + Real.log (2 * (X : ℝ))) + ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * (X : ℝ) + 2)) ^ 2 +
           (X : ℝ) / (Y_sm - 2) + (N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm)) ≤ (X : ℝ) / L ^ (7 : ℝ) := by
      have hlg4 : (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 ≤ 81 * L ^ 4 := by
        have := pow_le_pow_left₀ (Real.log_nonneg (by nlinarith only [hX_pos])) hlog4X2 4; linarith
      have hinvY : (X : ℝ) / Real.sqrt Y_sm ≤ (X : ℝ) / L ^ (100 : ℝ) :=
        div_le_div_of_nonneg_left hX_pos.le (Real.rpow_pos_of_pos hL_pos 100) hL100_le_sqY
      have h5a : (M₀ : ℝ) * (1 + Real.log (2 * (X : ℝ))) ≤ (X : ℝ) / L ^ (15 : ℝ) := by
        have h1 := mul_le_mul hM₀_le_real hlog2X_le (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (X : ℝ) by linarith)]) (by positivity)
        refine h1.trans ?_; rw [div_mul_eq_mul_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _)]
        have h2 : 3 * L * L ^ (15 : ℝ) ≤ L ^ (20 : ℝ) := by
          have h3 : 3 * L * L ^ (15 : ℝ) ≤ L ^ (17 : ℝ) := by
            rw [show (17 : ℝ) = (1 : ℝ) + (15 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_add hL_pos, Real.rpow_one]
            calc 3 * L * L ^ (15 : ℝ) = (L * L ^ (15 : ℝ)) * 3 := by ring
              _ ≤ (L * L ^ (15 : ℝ)) * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        calc (X : ℝ) * (3 * L) * L ^ (15 : ℝ) = (X : ℝ) * (3 * L * L ^ (15 : ℝ)) := by ring
          _ ≤ (X : ℝ) * L ^ (20 : ℝ) := mul_le_mul_of_nonneg_left h2 hX_pos.le
      have h5b : ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * (X : ℝ) + 2)) ^ 2 ≤ (X : ℝ) / L ^ (15 : ℝ) := by
        have hlg : Real.log (4 * (X : ℝ) + 2) ≤ 2 * L := (Real.log_le_log (by positivity) (by nlinarith only [hQ₀_ge1, hX_pos])).trans hlog8QX
        have hlg2 : (Real.log (4 * (X : ℝ) + 2)) ^ 2 ≤ 4 * L ^ 2 := by have := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlg 2; linarith
        refine (mul_le_mul hinvY hlg2 (by positivity) (by positivity)).trans ?_
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _)]
        have h2 : 4 * L ^ 2 * L ^ (15 : ℝ) ≤ L ^ (100 : ℝ) := by
          have h3 : 4 * L ^ 2 * L ^ (15 : ℝ) ≤ L ^ (18 : ℝ) := by
            rw [show (18 : ℝ) = (2 : ℝ) + (15 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_add hL_pos,
                Real.rpow_one, show L ^ (2 : ℝ) = L ^ 2 by exact_mod_cast Real.rpow_natCast L 2]
            calc 4 * L ^ 2 * L ^ (15 : ℝ) = (L ^ 2 * L ^ (15 : ℝ)) * 4 := by ring
              _ ≤ (L ^ 2 * L ^ (15 : ℝ)) * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        calc (X : ℝ) * (4 * L ^ 2) * L ^ (15 : ℝ) = (X : ℝ) * (4 * L ^ 2 * L ^ (15 : ℝ)) := by ring
          _ ≤ (X : ℝ) * L ^ (100 : ℝ) := mul_le_mul_of_nonneg_left h2 hX_pos.le
      have h5c : (X : ℝ) / (Y_sm - 2) ≤ (X : ℝ) / L ^ (15 : ℝ) := by
        have h1 : (X : ℝ) / (Y_sm - 2) ≤ 2 * ((X : ℝ) / Real.sqrt Y_sm) :=
          ((div_le_div_of_nonneg_left hX_pos.le (by linarith) (by linarith : Y_sm / 2 ≤ Y_sm - 2)).trans_eq (by ring)).trans
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hX_pos.le (Real.sqrt_pos.mpr (by linarith)) hYsm_ge_sq) (by norm_num))
        refine (h1.trans (mul_le_mul_of_nonneg_left hinvY (by norm_num))).trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _)]
        have h2 : 2 * L ^ (15 : ℝ) ≤ L ^ (100 : ℝ) := by
          have h3 : 2 * L ^ (15 : ℝ) ≤ L ^ (16 : ℝ) := by
            rw [show (16 : ℝ) = (15 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_one]
            calc 2 * L ^ (15 : ℝ) = L ^ (15 : ℝ) * 2 := by ring
              _ ≤ L ^ (15 : ℝ) * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        calc 2 * (X : ℝ) * L ^ (15 : ℝ) = (X : ℝ) * (2 * L ^ (15 : ℝ)) := by ring
          _ ≤ (X : ℝ) * L ^ (100 : ℝ) := mul_le_mul_of_nonneg_left h2 hX_pos.le
      have h5d : (N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm) ≤ (X : ℝ) / L ^ (15 : ℝ) := by
        have hω : (N.primeFactors.card : ℝ) ≤ 4 * L := (omega_le_two_log (by omega)).trans (by linarith)
        have h1 := mul_le_mul hω (div_le_div_of_nonneg_left hX_pos.le (Real.sqrt_pos.mpr (by linarith)) hYsm_ge_sq) (by positivity) (by positivity)
        refine (h1.trans (mul_le_mul_of_nonneg_left hinvY (by positivity))).trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _)]
        have h2 : 4 * L * L ^ (15 : ℝ) ≤ L ^ (100 : ℝ) := by
          have h3 : 4 * L * L ^ (15 : ℝ) ≤ L ^ (17 : ℝ) := by
            rw [show (17 : ℝ) = (1 : ℝ) + (15 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_add hL_pos, Real.rpow_one]
            calc 4 * L * L ^ (15 : ℝ) = (L * L ^ (15 : ℝ)) * 4 := by ring
              _ ≤ (L * L ^ (15 : ℝ)) * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        calc 4 * L * (X : ℝ) * L ^ (15 : ℝ) = (X : ℝ) * (4 * L * L ^ (15 : ℝ)) := by ring
          _ ≤ (X : ℝ) * L ^ (100 : ℝ) := mul_le_mul_of_nonneg_left h2 hX_pos.le
      have hinner : (M₀ : ℝ) * (1 + Real.log (2 * (X : ℝ))) +
            ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * (X : ℝ) + 2)) ^ 2 +
            (X : ℝ) / (Y_sm - 2) + (N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm) ≤
          4 * ((X : ℝ) / L ^ (15 : ℝ)) := by linarith only [h5a, h5b, h5c, h5d]
      have hY2_pos : 0 < Y_sm - 2 := by linarith
      have hY_pos : 0 < Y_sm := by linarith
      have hlog2X_nn : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith)
      calc _ ≤ (81 * L ^ 4) * (4 * ((X : ℝ) / L ^ (15 : ℝ))) := mul_le_mul hlg4 hinner (by positivity) (by positivity)
        _ = (X : ℝ) * (324 * L ^ 4 / L ^ (15 : ℝ)) := by ring
        _ ≤ (X : ℝ) * (1 / L ^ (7 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hX_pos.le
            rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _), one_mul]
            have h1 : 324 * L ^ 4 * L ^ (7 : ℝ) ≤ L ^ (12 : ℝ) := by
              rw [show (12 : ℝ) = (4 : ℝ) + (7 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_add hL_pos,
                  Real.rpow_one, show L ^ (4 : ℝ) = L ^ 4 by exact_mod_cast Real.rpow_natCast L 4]
              calc 324 * L ^ 4 * L ^ (7 : ℝ) = (L ^ 4 * L ^ (7 : ℝ)) * 324 := by ring
                _ ≤ (L ^ 4 * L ^ (7 : ℝ)) * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        _ = (X : ℝ) / L ^ (7 : ℝ) := by ring
    have hsum5 : ((R_tent + 1 : ℕ) : ℝ) * Q₀ ^ 3 * Q₁ ^ 2 * Real.sqrt (X : ℝ) * (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 +
        Q₀ ^ 3 * Q₁ ^ 2 * ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2 +
        ((R_tent + 1 : ℕ) : ℝ) * Q₀ * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁ +
        (X : ℝ) * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 *
          Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2))) +
        (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 *
          ((M₀ : ℝ) * (1 + Real.log (2 * (X : ℝ))) +
           ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * (X : ℝ) + 2)) ^ 2 +
           (X : ℝ) / (Y_sm - 2) +
           (N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm)) ≤ 5 * ((X : ℝ) / L ^ (7 : ℝ)) := by
      linarith only [hT1, hT2, hT3, hT4, hT5]
    calc C_maj * _ ≤ C_maj * (5 * ((X : ℝ) / L ^ (7 : ℝ))) := mul_le_mul_of_nonneg_left hsum5 hCmaj.le
      _ = (5 * C_maj) * ((X : ℝ) / L ^ (7 : ℝ)) := by ring
      _ ≤ L * ((X : ℝ) / L ^ (7 : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (X : ℝ) / L ^ (6 : ℝ) := by
          rw [show (7 : ℝ) = (6 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hL_pos 6).ne', hL_pos.ne']
      _ ≤ (X : ℝ) / L ^ (5 : ℝ) :=
          div_le_div_of_nonneg_left hX_pos.le (Real.rpow_pos_of_pos hL_pos 5)
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hMaj_full_bd : ∀ sqfree : Bool,
      ‖(∫ θ in (0 : ℝ)..1,
          if θ ∈ majorArcs X Q₀ Q₁ then S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ) else 0) -
        ((Sstar N * ∑ k ∈ (M_good X Y_sm j sqfree).filter (fun k => k < N), rfun N k : ℝ) : ℂ)‖ ≤
      (X : ℝ) / L ^ (5 : ℝ) := fun sqfree =>
    (hMaj_full X M₀ R_tent j N Y_sm Q₀ Q₁ sqfree hX1000 hM₀_ge500 hRcov hRmax (by omega) hXN hN2X h4M₀_le_X
      (by linarith) hYsm_le_X hQ₀_ge1 hQ₁_ge1 hdisj).trans
      ((mul_le_mul_of_nonneg_right (le_max_left C_maj_full C_maj_sub) (by
        have hY2_pos : 0 < Y_sm - 2 := by linarith
        have hY_pos : 0 < Y_sm := by linarith
        have hlog2X_nn : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith)
        have hlogY_nn : 0 ≤ Real.log (2 * (X : ℝ) / Y_sm + 2) := Real.log_nonneg (by linarith [show 0 ≤ 2 * (X : ℝ) / Y_sm by positivity])
        positivity)).trans hMaj_rhs_le)
  have hMaj_sub_bd : ∀ sqfree : Bool,
      ‖(∫ θ in (0 : ℝ)..1,
          if θ ∈ majorArcs X Q₀ Q₁ then S_total M₀ R_tent θ * S_j_sub X Y_sm j sqfree P_hit θ * ee (-(N : ℝ) * θ) else 0) -
        ((Sstar N * ∑ k ∈ (M_sub X Y_sm j sqfree P_hit).filter (fun k => k < N), rfun N k : ℝ) : ℂ)‖ ≤
      (X : ℝ) / L ^ (5 : ℝ) := fun sqfree =>
    (hMaj_sub X M₀ R_tent j N Y_sm Q₀ Q₁ sqfree P_hit hX1000 hM₀_ge500 hRcov hRmax (by omega) hXN hN2X h4M₀_le_X
      (by linarith) hYsm_le_X hQ₀_ge1 hQ₁_ge1 hdisj).trans
      ((mul_le_mul_of_nonneg_right (le_max_right C_maj_full C_maj_sub) (by
        have hY2_pos : 0 < Y_sm - 2 := by linarith
        have hY_pos : 0 < Y_sm := by linarith
        have hlog2X_nn : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith)
        have hlogY_nn : 0 ≤ Real.log (2 * (X : ℝ) / Y_sm + 2) := Real.log_nonneg (by linarith [show 0 ≤ 2 * (X : ℝ) / Y_sm by positivity])
        positivity)).trans hMaj_rhs_le)
  -- Shared transfer helpers for pi_vs_weighted_F_j and cnt_vs_weighted_F_j_sub
  have h2M₀_ge : (X : ℝ) / L ^ (20 : ℝ) ≤ ((2 * M₀ : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) / L ^ (20 : ℝ))
    have h500 : (500 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge500
    push_cast; dsimp [M₀] at h500 ⊢; linarith
  have hlog_half : Real.log (N : ℝ) / 2 ≤ Real.log ((2 * M₀ : ℕ) : ℝ) := by
    have h2 := Real.log_le_log (by positivity) (hX_div_L20.trans h2M₀_ge)
    rw [Real.log_rpow hX_pos] at h2
    have hlogN_le_L1 : Real.log (N : ℝ) ≤ L + 1 := by
      have := Real.log_le_log hN_pos (show (N : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast hN2X)
      rw [Real.log_mul (by norm_num) hX_pos.ne'] at this
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith
  have hsmooth_5 : ((smoothSet (2 * X) Y_sm).card : ℝ) ≤ (X : ℝ) / L ^ (5 : ℝ) :=
    hsmooth_bd.trans (div_le_div_of_nonneg_left hX_pos.le (Real.rpow_pos_of_pos hL_pos 5)
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
  have h4Y_5 : 4 * (X : ℝ) / Y_sm ≤ (X : ℝ) / L ^ (5 : ℝ) := by
    have h1 : 4 * (X : ℝ) / Y_sm ≤ 4 * ((X : ℝ) / L ^ (100 : ℝ)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hX_pos.le (Real.rpow_pos_of_pos hL_pos 100) (hL100_le_sqY.trans hYsm_ge_sq)) (by norm_num)
    refine h1.trans ?_; rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _)]
    have h2 : 4 * L ^ (5 : ℝ) ≤ L ^ (100 : ℝ) := by
      have h3 : 4 * L ^ (5 : ℝ) ≤ L ^ (6 : ℝ) := by
        rw [show (6 : ℝ) = (5 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_one]
        calc 4 * L ^ (5 : ℝ) = L ^ (5 : ℝ) * 4 := by ring
          _ ≤ L ^ (5 : ℝ) * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    calc 4 * (X : ℝ) * L ^ (5 : ℝ) = (X : ℝ) * (4 * L ^ (5 : ℝ)) := by ring
      _ ≤ (X : ℝ) * L ^ (100 : ℝ) := mul_le_mul_of_nonneg_left h2 hX_pos.le
  have hsqrt_5 : 3 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ) + 2) ≤ (X : ℝ) / L ^ (5 : ℝ) := by
    have hlg : Real.log (2 * (X : ℝ) + 2) ≤ 2 * L := by
      have h2 := Real.log_le_log (by positivity) (by nlinarith only [hX1000R] : 2 * (X : ℝ) + 2 ≤ (X : ℝ) ^ 2)
      rw [Real.log_pow] at h2; simpa [L] using h2
    have hsq2 : Real.sqrt (2 * (X : ℝ)) ≤ 2 * Real.sqrt (X : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      have h2s : Real.sqrt 2 ≤ 2 := by nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      nlinarith only [h2s, Real.sqrt_nonneg (X : ℝ)]
    have hL_le_sq : 12 * L * L ^ (5 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      have h1 : 12 * L * L ^ (5 : ℝ) ≤ L ^ (7 : ℝ) := by
        rw [show (7 : ℝ) = (1 : ℝ) + (5 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_add hL_pos, Real.rpow_one]
        calc 12 * L * L ^ (5 : ℝ) = (L * L ^ (5 : ℝ)) * 12 := by ring
          _ ≤ (L * L ^ (5 : ℝ)) * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact h1.trans (((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hL100_x14).trans hx14_le_sqrt)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL_pos 5)]
    calc 3 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ) + 2) * L ^ (5 : ℝ)
        ≤ 3 * (2 * Real.sqrt (X : ℝ)) * (2 * L) * L ^ (5 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hsq2 (by norm_num : (0 : ℝ) ≤ 3)) hlg (Real.log_nonneg (by linarith)) (by positivity)) (by positivity)
      _ = (12 * L * L ^ (5 : ℝ)) * Real.sqrt (X : ℝ) := by ring
      _ ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := mul_le_mul_of_nonneg_right hL_le_sq (Real.sqrt_nonneg _)
      _ = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
  have h2M₀_5 : 2 * (M₀ : ℝ) ≤ (X : ℝ) / L ^ (5 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hM₀_le_real (by norm_num : (0 : ℝ) ≤ 2)
    refine h1.trans ?_; rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _)]
    have h2 : 2 * L ^ (5 : ℝ) ≤ L ^ (20 : ℝ) := by
      have h3 : 2 * L ^ (5 : ℝ) ≤ L ^ (6 : ℝ) := by
        rw [show (6 : ℝ) = (5 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_one]
        calc 2 * L ^ (5 : ℝ) = L ^ (5 : ℝ) * 2 := by ring
          _ ≤ L ^ (5 : ℝ) * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    calc 2 * (X : ℝ) * L ^ (5 : ℝ) = (X : ℝ) * (2 * L ^ (5 : ℝ)) := by ring
      _ ≤ (X : ℝ) * L ^ (20 : ℝ) := mul_le_mul_of_nonneg_left h2 hX_pos.le
  have hrat_wt_le : 2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) * (1 + ε' / 2) ≤ ε' / 10 := by
    have hrat_le : 2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) ≤ 42 * L2 / L := by
      have h1 : (N : ℝ) / ((2 * M₀ : ℕ) : ℝ) ≤ 2 * L ^ (20 : ℝ) := by
        calc (N : ℝ) / ((2 * M₀ : ℕ) : ℝ) ≤ (2 * (X : ℝ)) / ((X : ℝ) / L ^ (20 : ℝ)) :=
              div_le_div₀ (by positivity) (by exact_mod_cast hN2X) (by positivity) h2M₀_ge
          _ = 2 * L ^ (20 : ℝ) := by field_simp [hX_pos.ne']
      have h2 : Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) ≤ 21 * L2 := by
        have hlog := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hL_pos 20).ne', Real.log_rpow hL_pos] at hlog
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num), hL2_ge_1000]
      have h3 := div_le_div₀ (by positivity) h2 hL_pos hlogN_ge
      linarith [show 2 * (21 * L2 / L) = 42 * L2 / L by ring]
    have h42 : 42 * L2 / L * (1 + ε' / 2) ≤ ε' / 10 := by
      have hL2_div : 42 * L2 / L ≤ 1 / (1000 * Real.sqrt L) := by
        rw [div_le_div_iff₀ hL_pos (by positivity)]
        have hL_eq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL_pos.le).symm
        nlinarith only [hL_eq, hL2_sq6, Real.sqrt_nonneg L]
      have hε_sq : 1000 / ε' ≤ Real.sqrt L :=
        Real.le_sqrt_of_sq_le (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ML)
      have hinv_sq : 1 / (1000 * Real.sqrt L) * (1 + ε' / 2) ≤ ε' / 10 := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : 1000 ≤ Real.sqrt L * ε' := (div_le_iff₀ hε'_pos).mp hε_sq
        nlinarith only [h1, hsqL_ge_1e4, hε'_pos]
      exact (mul_le_mul_of_nonneg_right hL2_div (by positivity)).trans hinv_sq
    exact (mul_le_mul_of_nonneg_right hrat_le (by positivity)).trans h42
  have hcov4 : 2 * X ≤ 4 * (2 ^ R_tent * M₀) := by
    have : 2 ^ (R_tent + 1) * M₀ = 2 * (2 ^ R_tent * M₀) := by rw [pow_succ]; ring
    omega
  have hSstar_miss_le : ∀ (sqfree : Bool),
      ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k =>
        ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k) ∧ k ∉ M_good X Y_sm j sqfree),
        Sstar N * rfun N k ≤ (X : ℝ) / L ^ (5 : ℝ) := by
    intro sqfree
    have hlog4X2 : Real.log (4 * (X : ℝ) ^ 2 + 2) ≤ 3 * L := by
      have h2 := Real.log_le_log (by positivity) (by nlinarith only [hX1000R] : 4 * (X : ℝ) ^ 2 + 2 ≤ (X : ℝ) ^ 3)
      rw [Real.log_pow] at h2; simpa [L] using h2
    have hterm_le : ∀ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k =>
        ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k) ∧ k ∉ M_good X Y_sm j sqfree),
        Sstar N * rfun N k ≤ L ^ (5 : ℝ) := by
      intro k hk
      have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      have h1 := Sstar_mul_rfun_le (N := N) (e := k) (by omega) hkI.1
      have h2 : ((N * k : ℕ) + 2 : ℝ) ≤ 4 * (X : ℝ) ^ 2 + 2 := by
        have hR : ((N * k : ℕ) : ℝ) ≤ ((2 * X * (2 * X) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hN2X (by omega)
        linarith [show ((2 * X * (2 * X) : ℕ) : ℝ) = 4 * (X : ℝ) ^ 2 by push_cast; ring]
      have h3 := (Real.log_le_log (by positivity) h2).trans hlog4X2
      have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (N * k)])) h3 4) (by norm_num : (0 : ℝ) ≤ 1800)
      have h5 : 1800 * (3 * L) ^ 4 ≤ L ^ (5 : ℝ) := by
        rw [show L ^ (5 : ℝ) = L ^ 5 by exact_mod_cast Real.rpow_natCast L 5]
        calc 1800 * (3 * L) ^ 4 = L ^ 4 * 145800 := by ring
          _ ≤ L ^ 4 * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = L ^ 5 := by ring
      exact h1.trans (h4.trans h5)
    have hcard_miss : (((Finset.Icc 1 (N - 1)).filter (fun k =>
        ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k) ∧ k ∉ M_good X Y_sm j sqfree)).card : ℝ) ≤
        2 * ((X : ℝ) / L ^ (20 : ℝ)) := by
      have hcm := card_missing_M_good_le (X := X) (N := N) (j := j) (Y_sm := Y_sm) (sqfree := sqfree) hN2X (by linarith)
      have h4Y : 4 * (X : ℝ) / Y_sm ≤ (X : ℝ) / L ^ (20 : ℝ) := by
        have h1 : 4 * (X : ℝ) / Y_sm ≤ 4 * ((X : ℝ) / L ^ (100 : ℝ)) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hX_pos.le (Real.rpow_pos_of_pos hL_pos 100) (hL100_le_sqY.trans hYsm_ge_sq)) (by norm_num)
        refine h1.trans ?_; rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _)]
        have h2 : 4 * L ^ (20 : ℝ) ≤ L ^ (100 : ℝ) := by
          have h3 : 4 * L ^ (20 : ℝ) ≤ L ^ (21 : ℝ) := by
            rw [show (21 : ℝ) = (20 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_one]
            calc 4 * L ^ (20 : ℝ) = L ^ (20 : ℝ) * 4 := by ring
              _ ≤ L ^ (20 : ℝ) * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        calc 4 * (X : ℝ) * L ^ (20 : ℝ) = (X : ℝ) * (4 * L ^ (20 : ℝ)) := by ring
          _ ≤ (X : ℝ) * L ^ (100 : ℝ) := mul_le_mul_of_nonneg_left h2 hX_pos.le
      linarith [hsmooth_bd]
    calc _ ≤ ∑ _k ∈ (Finset.Icc 1 (N - 1)).filter (fun k =>
            ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k) ∧ k ∉ M_good X Y_sm j sqfree), L ^ (5 : ℝ) :=
          Finset.sum_le_sum hterm_le
      _ = (((Finset.Icc 1 (N - 1)).filter (fun k =>
            ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k) ∧ k ∉ M_good X Y_sm j sqfree)).card : ℝ) * L ^ (5 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * ((X : ℝ) / L ^ (20 : ℝ))) * L ^ (5 : ℝ) := mul_le_mul_of_nonneg_right hcard_miss (by positivity)
      _ = (X : ℝ) * (2 * L ^ (5 : ℝ) / L ^ (20 : ℝ)) := by ring
      _ ≤ (X : ℝ) * (1 / L ^ (5 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hX_pos.le
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _), one_mul]
          have h1 : 2 * L ^ (5 : ℝ) * L ^ (5 : ℝ) ≤ L ^ (11 : ℝ) := by
            rw [show (11 : ℝ) = (5 : ℝ) + (5 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_add hL_pos, Real.rpow_one]
            calc 2 * L ^ (5 : ℝ) * L ^ (5 : ℝ) = (L ^ (5 : ℝ) * L ^ (5 : ℝ)) * 2 := by ring
              _ ≤ (L ^ (5 : ℝ) * L ^ (5 : ℝ)) * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      _ = (X : ℝ) / L ^ (5 : ℝ) := by ring
  -- PART 1: Full piJ / piJb asymptotic: |pi - H j N| ≤ ε' * H j N
  have hFull_asymp : (1 - ε') * H j N ≤ (piJb_ j N : ℝ) ∧ (piJ_ j N : ℝ) ≤ (1 + ε') * H j N := by
    have hsN_nn : 0 ≤ sN N := Finset.sum_nonneg fun _ _ => by positivity
    have hsN_le_c : sN N ≤ c_small * Real.log (Real.log (N : ℝ)) :=
      ((sN_le_mertens_log3 hX1000 (by linarith) (by omega) hN2X).trans hsN_csmall).trans
        (mul_le_mul_of_nonneg_left hL2N_ge hc_small_pos.le)
    let m : ℝ := Real.log (Real.log (N : ℝ)) - sN N
    let ξ : ℝ := (r' : ℝ) / m
    let pref : ℝ := Sstar N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 * m ^ r' / (Nat.factorial r' : ℝ)
    have hm_ge_half : Real.log (Real.log (N : ℝ)) / 2 ≤ m := by
      have hc14 : c_small ≤ 1 / 4 := min_le_left _ _; dsimp [m]; nlinarith only [hc14, hsN_le_c, hL2N_pos]
    have hm_pos : 0 < m := by linarith
    have hm_le : m ≤ Real.log (Real.log (N : ℝ)) := by dsimp [m]; linarith
    have hξ_nn : 0 ≤ ξ := div_nonneg (Nat.cast_nonneg _) hm_pos.le
    have hξ_le_ratio : ξ ≤ 2 * (r' : ℝ) / L2 := by
      dsimp [ξ]
      calc (r' : ℝ) / m ≤ (r' : ℝ) / (Real.log (Real.log (N : ℝ)) / 2) := div_le_div_of_nonneg_left hr'_R_pos.le (by positivity) hm_ge_half
        _ = 2 * (r' : ℝ) / Real.log (Real.log (N : ℝ)) := by ring
        _ ≤ 2 * (r' : ℝ) / L2 := div_le_div_of_nonneg_left (by positivity) hL2_pos hL2N_ge
    have hξ_lt_δΓ : ξ < δ_Γ := by
      have h1 : 4 * (r' : ℝ) / δ_Γ ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL2_ML2
      have h2 : 2 * (r' : ℝ) / L2 ≤ δ_Γ / 2 := by rw [div_le_iff₀ hL2_pos]; linarith [(div_le_iff₀ hδΓ_pos).mp h1]
      linarith
    have hξ_le_η : ξ ≤ η / 50 := by
      have h1 : 100 * ((r' : ℝ) + 1) / η ≤ L2 :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL2_ML2
      have h2 : 2 * (r' : ℝ) / L2 ≤ η / 50 := by rw [div_le_iff₀ hL2_pos]; nlinarith only [(div_le_iff₀ hη_pos).mp h1, hη_pos, hr'_R_pos]
      exact hξ_le_ratio.trans h2
    have hξ_le_14 : ξ ≤ 1 / 4 := by linarith
    have hpref_le_H : pref ≤ H j N := by
      dsimp [pref, H]; rw [hSstar_eq]
      rw [show Sstar N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 * m ^ r' / (Nat.factorial r' : ℝ) =
        Sstar N * (N : ℝ) * m ^ r' / (((Nat.factorial r' : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 2) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_pos.le hm_le r') (mul_nonneg (Sstar_pos N).le hN_pos.le)) (by positivity)
    have htransfer : ∀ (sqfree : Bool) (G_val : ℝ), |G_val - 1| ≤ η →
        let S_sd : ℝ := ∑ n ∈ Finset.Icc 1 N,
          if ArithmeticFunction.cardFactors n = j then
            (if sqfree = true then (if Squarefree n then 1 else 0) else 1) * rfun N n else 0
        |S_sd - ((N : ℝ) / Real.log (N : ℝ) * m ^ r' / (Nat.factorial r' : ℝ)) *
            (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ))| ≤
          C_sd * ((N : ℝ) / Real.log (N : ℝ) * m ^ r' / (Nat.factorial r' : ℝ)) * ((r' : ℝ) + 1) / m ^ 2 →
        |((if sqfree = true then piJb j N else piJ j N : ℕ) : ℝ) - H j N| ≤ ε' * H j N := by
      intro sqfree G_val hG_near S_sd hSD_bd
      let F_j : ℝ := ∑ k ∈ (M_good X Y_sm j sqfree).filter (fun k => k < N),
        phiTotal M₀ R_tent (N - k) * ArithmeticFunction.vonMangoldt (N - k)
      let M_sum : ℝ := Sstar N * ∑ k ∈ (M_good X Y_sm j sqfree).filter (fun k => k < N), rfun N k
      have hF_vs_M : |F_j - M_sum| ≤ 2 * ((X : ℝ) / L ^ (5 : ℝ)) := by
        have hF_eq : (F_j : ℂ) = ∫ θ in (0 : ℝ)..1, S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ) := by
          rw [fourier_coeff_S_total_mul_S_j (by omega) (by linarith) hN2X hcov4]; dsimp [F_j]; push_cast; rfl
        have hcF : Continuous (fun θ : ℝ => S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ)) :=
          ((continuous_S_total M₀ R_tent).mul (continuous_S_j X j Y_sm sqfree)).mul (continuous_ee_mul (-(N : ℝ)))
        have hsplit : (∫ θ in (0 : ℝ)..1, S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ)) =
            (∫ θ in (0 : ℝ)..1, if θ ∈ majorArcs X Q₀ Q₁ then
                S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ) else 0) + I_minor_full sqfree N := by
          have hint_maj : IntervalIntegrable (fun θ => if θ ∈ majorArcs X Q₀ Q₁ then
              S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ) else 0) volume 0 1 := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
            exact (((hcF.intervalIntegrable (μ := volume) 0 1).1).indicator (measurableSet_majorArcs X Q₀ Q₁)).congr
              (Filter.Eventually.of_forall fun θ => by simp only [Set.indicator])
          have hint_min : IntervalIntegrable (fun θ => if θ ∈ minorArcs X Q₀ Q₁ then
              S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ) else 0) volume 0 1 := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
            exact (((hcF.intervalIntegrable (μ := volume) 0 1).1).indicator (measurableSet_minorArcs X Q₀ Q₁)).congr
              (Filter.Eventually.of_forall fun θ => by simp only [Set.indicator])
          dsimp [I_minor_full]; rw [← intervalIntegral.integral_add hint_maj hint_min]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          by_cases hm : θ ∈ majorArcs X Q₀ Q₁
          · rw [if_pos hm, if_neg (fun h => h hm), add_zero]
          · rw [if_neg hm, if_pos (show θ ∈ minorArcs X Q₀ Q₁ from hm), zero_add]
        rw [show |F_j - M_sum| = ‖(F_j : ℂ) - (M_sum : ℂ)‖ by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs],
            hF_eq, hsplit, show _ + I_minor_full sqfree N - (M_sum : ℂ) = (_ - (M_sum : ℂ)) + I_minor_full sqfree N by ring]
        exact (norm_add_le _ _).trans (by linarith [hMaj_full_bd sqfree, hIminor_full_bd sqfree])
      have hM_vs_SD : |M_sum - Sstar N * S_sd| ≤ (X : ℝ) / L ^ (5 : ℝ) := by
        have hrfun_N : rfun N N = 0 := by
          unfold rfun; rw [if_neg]; intro ⟨hcop, _⟩; have := hcop.gcd_eq_one; rw [Nat.gcd_self] at this; omega
        have hsub : (M_good X Y_sm j sqfree).filter (fun k => k < N) ⊆
            (Finset.Icc 1 (N - 1)).filter (fun k => ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k)) := by
          intro k hk; rw [Finset.mem_filter, M_good, Finset.mem_filter, Finset.mem_Icc] at hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk.1.1.1, by omega⟩, hk.1.2.1, hk.1.2.2.1⟩
        have hSsd_eq : S_sd = ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k =>
            ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k)), rfun N k := by
          dsimp [S_sd]
          have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega),
              show (if ArithmeticFunction.cardFactors N = j then (if sqfree = true then (if Squarefree N then 1 else 0) else 1) * rfun N N else 0) = 0 by rw [hrfun_N, mul_zero, ite_self],
              zero_add, ← Finset.sum_filter]
          cases sqfree
          · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, false_implies, and_true]
          · simp only [↓reduceIte, true_implies]; rw [Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hcf : ArithmeticFunction.cardFactors k = j <;> by_cases hsf : Squarefree k <;> simp [hcf, hsf]
        have hdiff_eq : Sstar N * S_sd - M_sum = ∑ k ∈ ((Finset.Icc 1 (N - 1)).filter (fun k =>
            ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k))) \
              ((M_good X Y_sm j sqfree).filter (fun k => k < N)), Sstar N * rfun N k := by
          dsimp [M_sum]; rw [← Finset.sum_sdiff hsub] at hSsd_eq; rw [hSsd_eq, mul_add, Finset.mul_sum]; ring
        rw [abs_sub_comm, hdiff_eq, abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (Sstar_pos N).le (rfun_nonneg N k))]
        have hsdiff_sub : ((Finset.Icc 1 (N - 1)).filter (fun k =>
            ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k))) \
              ((M_good X Y_sm j sqfree).filter (fun k => k < N)) ⊆
            (Finset.Icc 1 (N - 1)).filter (fun k =>
              ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k) ∧ k ∉ M_good X Y_sm j sqfree) := by
          intro k hk; rw [Finset.mem_sdiff, Finset.mem_filter] at hk
          refine Finset.mem_filter.mpr ⟨hk.1.1, hk.1.2.1, hk.1.2.2, fun hM => hk.2 ?_⟩
          exact Finset.mem_filter.mpr ⟨hM, by have := (Finset.mem_Icc.mp hk.1.1).2; omega⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun k _ _ => mul_nonneg (Sstar_pos N).le (rfun_nonneg N k)).trans (hSstar_miss_le sqfree)
      have hmain_near : |pref * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)) - H j N| ≤ (ε' / 4) * H j N := by
        let P_fac : ℝ := (m / Real.log (Real.log (N : ℝ))) ^ r' * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ))
        have hfactor_eq : pref * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)) = H j N * P_fac := by
          dsimp [pref, H, P_fac, r']; rw [hSstar_eq, div_pow]
          field_simp [hlogN_pos.ne', (show ((Nat.factorial (j - 1) : ℕ) : ℝ) ≠ 0 by positivity), hL2N_pos.ne']
        have hsub_eq : H j N * P_fac - H j N = H j N * (P_fac - 1) := by ring
        rw [hfactor_eq, hsub_eq, abs_mul, abs_of_pos hH_pos]
        have hf1_hi : (m / Real.log (Real.log (N : ℝ))) ^ r' ≤ 1 := pow_le_one₀ (div_nonneg hm_pos.le hL2N_pos.le) ((div_le_one hL2N_pos).mpr hm_le)
        have hf1_lo : 1 - η ≤ (m / Real.log (Real.log (N : ℝ))) ^ r' := by
          rw [show m / Real.log (Real.log (N : ℝ)) = 1 - sN N / Real.log (Real.log (N : ℝ)) by dsimp [m]; field_simp [hL2N_pos.ne']]
          have ht_le : sN N / Real.log (Real.log (N : ℝ)) ≤ c_small := (div_le_iff₀ hL2N_pos).mpr hsN_le_c
          have hbern := one_sub_pow_ge (div_nonneg hsN_nn hL2N_pos.le) (ht_le.trans (le_trans (min_le_left _ _) (by norm_num))) r'
          have hrc : (r' : ℝ) * (sN N / Real.log (Real.log (N : ℝ))) ≤ η := by
            have h1 := mul_le_mul_of_nonneg_left (ht_le.trans (min_le_right _ _)) hr'_R_pos.le
            have h2 : (r' : ℝ) * (η / (100 * ((r' : ℝ) + 1))) ≤ η := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith only [hη_pos, hr'_R_pos]
            exact h1.trans h2
          linarith
        have hf2_lo : 1 ≤ Real.exp (sN N * ξ) := Real.one_le_exp (mul_nonneg hsN_nn hξ_nn)
        have hf2_hi : Real.exp (sN N * ξ) ≤ 1 + η := by
          have hsξ : sN N * ξ ≤ η / 2 := by
            have h1 := mul_le_mul hsN_le_c (div_le_div_of_nonneg_left hr'_R_pos.le (by positivity) hm_ge_half) hξ_nn (by positivity)
            rw [show (c_small * Real.log (Real.log (N : ℝ))) * ((r' : ℝ) / (Real.log (Real.log (N : ℝ)) / 2)) = 2 * c_small * (r' : ℝ) by field_simp [hL2N_pos.ne']] at h1
            have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right (1 / 4 : ℝ) (η / (100 * ((r' : ℝ) + 1)))) (by norm_num : (0 : ℝ) ≤ 2)) hr'_R_pos.le
            have h4 : 2 * (η / (100 * ((r' : ℝ) + 1))) * (r' : ℝ) ≤ η / 2 := by
              rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hη_pos, hr'_R_pos]
            exact h1.trans (h3.trans h4)
          have habs := Real.abs_exp_sub_one_le (x := sN N * ξ) (by rw [abs_of_nonneg (mul_nonneg hsN_nn hξ_nn)]; linarith)
          rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp (sN N * ξ) - 1), abs_of_nonneg (mul_nonneg hsN_nn hξ_nn)] at habs; linarith
        have hf3_lo : 1 - η ≤ G_val := by linarith [(abs_le.mp hG_near).1]
        have hf3_hi : G_val ≤ 1 + η := by linarith [(abs_le.mp hG_near).2]
        have hGam_near : |Real.Gamma (1 + ξ) - 1| < η := by apply hδΓ; rw [Real.dist_eq, sub_zero, abs_of_nonneg hξ_nn]; exact hξ_lt_δΓ
        have hf4_lo : 1 - η ≤ Real.Gamma (1 + ξ) := by linarith [(abs_lt.mp hGam_near).1]
        have hf4_hi : Real.Gamma (1 + ξ) ≤ 1 + η := by linarith [(abs_lt.mp hGam_near).2]
        have hf4_pos : 0 < Real.Gamma (1 + ξ) := by linarith
        have hq_hi : (m / Real.log (Real.log (N : ℝ))) ^ r' * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)) ≤ 1 + 8 * η := by
          have hdiv : Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ) ≤ (1 + η) ^ 2 / (1 - η) := by
            rw [sq]; exact div_le_div₀ (by positivity) (mul_le_mul hf2_hi hf3_hi (by linarith) (by linarith)) (by linarith) hf4_lo
          have h1 : (1 + η) ^ 2 / (1 - η) ≤ 1 + 8 * η := by rw [div_le_iff₀ (by linarith)]; nlinarith only [hη_pos, hη_le10]
          exact ((mul_le_of_le_one_left (div_nonneg (mul_nonneg (by linarith) (by linarith)) hf4_pos.le) hf1_hi).trans hdiv).trans h1
        have hq_lo : 1 - 8 * η ≤ (m / Real.log (Real.log (N : ℝ))) ^ r' * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)) := by
          have hdiv : (1 - η) / (1 + η) ≤ Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ) :=
            div_le_div₀ (mul_nonneg (by linarith only [hf2_lo]) (by linarith only [hf3_lo, hη_le10]))
              (by nlinarith only [hf2_lo, hf3_lo, hη_le10]) hf4_pos hf4_hi
          have h1 : 1 - 8 * η ≤ (1 - η) * ((1 - η) / (1 + η)) := by rw [mul_div_assoc', le_div_iff₀ (by linarith only [hη_pos])]; nlinarith only [hη_pos, hη_le10]
          exact h1.trans (mul_le_mul hf1_lo hdiv (div_nonneg (by linarith only [hη_le10]) (by linarith only [hη_pos])) (by linarith only [hf1_lo, hη_le10]))
        have habs : |P_fac - 1| ≤ ε' / 4 := by
          dsimp [P_fac]; rw [abs_le]; constructor <;> linarith only [hq_hi, hq_lo, hη_leε, hε'_pos]
        calc H j N * |P_fac - 1| ≤ H j N * (ε' / 4) := mul_le_mul_of_nonneg_left habs hH_pos.le
          _ = (ε' / 4) * H j N := by ring
      have hSD_scaled : |Sstar N * S_sd / Real.log (N : ℝ) - pref * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ))| ≤ (ε' / 20) * H j N := by
        have hpref_eq : Sstar N * ((N : ℝ) / Real.log (N : ℝ) * m ^ r' / (Nat.factorial r' : ℝ)) / Real.log (N : ℝ) = pref := by dsimp [pref]; ring
        have hfactor : Sstar N * S_sd / Real.log (N : ℝ) - pref * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)) =
            (Sstar N / Real.log (N : ℝ)) * (S_sd - ((N : ℝ) / Real.log (N : ℝ) * m ^ r' / (Nat.factorial r' : ℝ)) *
              (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ))) := by rw [← hpref_eq]; ring
        rw [hfactor, abs_mul, abs_of_nonneg (div_nonneg (Sstar_pos N).le hlogN_pos.le)]
        have h1 := mul_le_mul_of_nonneg_left hSD_bd (div_nonneg (Sstar_pos N).le hlogN_pos.le)
        rw [show Sstar N / Real.log (N : ℝ) * (C_sd * ((N : ℝ) / Real.log (N : ℝ) * m ^ r' / (Nat.factorial r' : ℝ)) * ((r' : ℝ) + 1) / m ^ 2) =
          C_sd * pref * ((r' : ℝ) + 1) / m ^ 2 by rw [← hpref_eq]; ring] at h1
        have hm2 : L2 ^ 2 / 4 ≤ m ^ 2 := by have := pow_le_pow_left₀ (by positivity) (by linarith : L2 / 2 ≤ m) 2; linarith
        have h2 : C_sd * pref * ((r' : ℝ) + 1) / m ^ 2 ≤ (4 * C_sd * ((r' : ℝ) + 1) / L2 ^ 2) * H j N := by
          calc _ ≤ C_sd * H j N * ((r' : ℝ) + 1) / (L2 ^ 2 / 4) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpref_le_H hCsd.le) (by positivity)) (by positivity) hm2
            _ = (4 * C_sd * ((r' : ℝ) + 1) / L2 ^ 2) * H j N := by ring
        have h3 : 4 * C_sd * ((r' : ℝ) + 1) / L2 ^ 2 ≤ ε' / 20 := by
          have hML2_sd : 100 * (4 * C_sd + 100) * ((r' : ℝ) + 1) / ε' ≤ L2 :=
            le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL2_ML2
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [(div_le_iff₀ hε'_pos).mp (hML2_sd.trans (by nlinarith only [hL2_ge_1000] : L2 ≤ L2 ^ 2)), hCsd, hr'_R_pos]
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right h3 hH_pos.le)
      have hFj_vs_H : |F_j / Real.log (N : ℝ) - H j N| ≤ (ε' / 2) * H j N := by
        have h1 : |F_j / Real.log (N : ℝ) - Sstar N * S_sd / Real.log (N : ℝ)| ≤ 3 * ((X : ℝ) / L ^ (5 : ℝ)) := by
          rw [← sub_div, abs_div, abs_of_pos hlogN_pos]
          have htri := abs_sub_le F_j M_sum (Sstar N * S_sd)
          exact (div_le_self (abs_nonneg _) (by linarith)).trans (by linarith)
        have htri1 := abs_sub_le (F_j / Real.log (N : ℝ)) (Sstar N * S_sd / Real.log (N : ℝ))
          (pref * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)))
        have htri2 := abs_sub_le (F_j / Real.log (N : ℝ))
          (pref * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ))) (H j N)
        nlinarith only [h1, hSD_scaled, hmain_near, htri1, htri2, hX_L5_le_H, hε'_pos, hH_pos]
      have hpi := pi_vs_weighted_F_j (X := X) (M₀ := M₀) (R_tent := R_tent) (j := j) (N := N) (Y_sm := Y_sm) (sqfree := sqfree)
        hX1000 hM₀_ge500 hRcov hXN hN2X h4M₀_le_X (by linarith) hlog_half
      dsimp only at hpi
      have hweight : 2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) * (F_j / Real.log (N : ℝ)) ≤ (ε' / 10) * H j N := by
        have hrat_nn : 0 ≤ 2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) := by
          refine mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg ?_) hlogN_pos.le)
          rw [one_le_div (by positivity)]; exact_mod_cast (show 2 * M₀ ≤ N by omega)
        have hFj_hi : F_j / Real.log (N : ℝ) ≤ (1 + ε' / 2) * H j N := by linarith [(abs_le.mp hFj_vs_H).2]
        calc _ ≤ 2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) * ((1 + ε' / 2) * H j N) :=
              mul_le_mul_of_nonneg_left hFj_hi hrat_nn
          _ = (2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) * (1 + ε' / 2)) * H j N := by ring
          _ ≤ (ε' / 10) * H j N := mul_le_mul_of_nonneg_right hrat_wt_le hH_pos.le
      have htri := abs_sub_le ((if sqfree = true then piJb j N else piJ j N : ℕ) : ℝ) (F_j / Real.log (N : ℝ)) (H j N)
      linarith
    have hb_le : (Int.natAbs (N : ℤ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      rw [Int.natAbs_natCast]; nlinarith only [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (show 1 ≤ N by omega)]
    obtain ⟨hSD_J, hSD_Jb⟩ := hSD_1 (N : ℝ) (hXsd.trans (by exact_mod_cast hXN)) (N : ℤ) (by exact_mod_cast (show N ≠ 0 by omega)) hb_le
    have hEvZ : Even (N : ℤ) := by rcases hEvN with ⟨k, hk⟩; exact ⟨(k : ℤ), by exact_mod_cast hk⟩
    have hj_eq_r' : r' + 1 + (if Even (N : ℤ) then 0 else 1) = j := by rw [if_pos hEvZ]; dsimp [r']; omega
    have heuler_small : 2 * (13 + 2 * sN N) * ξ ≤ η := by
      have hsN_ξ : sN N * ξ ≤ η / 10 := by
        have h1 := mul_le_mul hsN_le_c (div_le_div_of_nonneg_left hr'_R_pos.le (by positivity) hm_ge_half) hξ_nn (by positivity)
        rw [show (c_small * Real.log (Real.log (N : ℝ))) * ((r' : ℝ) / (Real.log (Real.log (N : ℝ)) / 2)) = 2 * c_small * (r' : ℝ) by field_simp [hL2N_pos.ne']] at h1
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right (1 / 4 : ℝ) (η / (100 * ((r' : ℝ) + 1)))) (by norm_num : (0 : ℝ) ≤ 2)) hr'_R_pos.le
        have h4 : 2 * (η / (100 * ((r' : ℝ) + 1))) * (r' : ℝ) ≤ η / 10 := by
          rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hη_pos, hr'_R_pos]
        exact h1.trans (h3.trans h4)
      linarith
    have hsN_eq : ∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ) = sN N := by unfold sN; rw [Int.natAbs_natCast]
    have hflN : Nat.floor (N : ℝ) = N := Nat.floor_natCast N
    have hr_le_R1f : (r' : ℝ) ≤ ((1 : ℝ) + ((1 : ℝ) + 1)) / 2 * m := by
      have h1 : (r' : ℝ) ≤ L2 / 2 := by
        have hfact : (r' : ℝ) ≤ ((Nat.factorial r' : ℕ) : ℝ) := by exact_mod_cast Nat.self_le_factorial r'
        have h16 : 16 * ((Nat.factorial r' : ℕ) : ℝ) ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2_ML2
        linarith
      linarith
    have hr_le_R1g : (r' : ℝ) ≤ R1g * m := by
      have h1 : (r' : ℝ) ≤ m := by
        have hfact : (r' : ℝ) ≤ ((Nat.factorial r' : ℕ) : ℝ) := by exact_mod_cast Nat.self_le_factorial r'
        have h16 : 16 * ((Nat.factorial r' : ℕ) : ℝ) ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2_ML2
        linarith only [hfact, h16, hL2N_ge, hm_ge_half, hr'_R_pos]
      nlinarith only [h1_lt_R1g, h1, hm_pos]
    obtain ⟨Gb_val, hGb_tend, hGb_bd⟩ := hSD_Jb r' (by rw [hsN_eq]; exact hr_le_R1f)
    have hGb_near : |Gb_val - 1| ≤ η := by
      have hclosed : ∀ y : ℕ, Gb N ξ y ∈ Set.Icc (1 - η) (1 + η) := fun y => by
        have h := (euler_Gb_G_near_one hEvN (by omega) hξ_nn hξ_le_14 (by linarith) y).1
        rw [Set.mem_Icc]; constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
      have hmatch : (fun y : ℕ => ∏ p ∈ (Finset.range y).filter Nat.Prime,
          Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) *
          (if 2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ)) then 1 + ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * (p : ℝ))
            else if p = 2 then (if Even (N : ℤ) then 1 else 1 / 2) else 1)) = Gb N ξ := by
        funext y; unfold Gb Phib
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        congr 1
        by_cases h1 : 2 < p ∧ ¬ (p ∣ N)
        · have h1z : 2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ)) := ⟨h1.1, fun hd => h1.2 (Int.ofNat_dvd.mp hd)⟩
          have h1p : p.Prime ∧ 2 < p ∧ ¬ (p ∣ N) := ⟨hpp, h1.1, h1.2⟩
          simp [h1z, h1p]
        · have h1z : ¬ (2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ))) := fun h => h1 ⟨h.1, fun hd => h.2 (Int.ofNat_dvd.mpr hd)⟩
          have h1p : ¬ (p.Prime ∧ 2 < p ∧ ¬ (p ∣ N)) := fun h => h1 ⟨h.2.1, h.2.2⟩
          simp [h1z, h1p, hEvZ, hEvN]
      have hGb_tend' : Filter.Tendsto (Gb N ξ) Filter.atTop (nhds Gb_val) := by
        dsimp only [m, ξ] at hmatch
        rw [← hmatch]
        rw [hsN_eq] at hGb_tend
        exact hGb_tend
      have hmem := isClosed_Icc.mem_of_tendsto hGb_tend' (Filter.Eventually.of_forall hclosed)
      rw [abs_le]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hJb_bd := htransfer true Gb_val hGb_near (by
      dsimp only [m, ξ]
      rw [hsN_eq] at hGb_bd
      have hrf_eq : ∀ d : ℕ, (if Nat.Coprime d (Int.natAbs (N : ℤ)) ∧ Even ((N : ℤ) * (d : ℤ)) then
            ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) else 0) = rfun N d := fun d => by
        unfold rfun rho
        have hEvNd : Even (N * d) := hEvN.mul_right d
        have hEvNdZ : Even ((N : ℤ) * (d : ℤ)) := hEvZ.mul_right (d : ℤ)
        simp only [Int.natAbs_natCast, hEvNd, hEvNdZ, and_true]
      simpa only [↓reduceIte, hflN, hj_eq_r', hrf_eq] using hGb_bd)
    obtain ⟨G_val, hG_tend, hG_bd⟩ := hSD_J r' (by rw [hsN_eq]; exact hr_le_R1g) (fun p hp hle => by
      have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith only [h2p, hle])
    have hG_near : |G_val - 1| ≤ η := by
      have hclosed : ∀ y : ℕ, G N ξ y ∈ Set.Icc (1 - η) (1 + η) := fun y => by
        have h := (euler_Gb_G_near_one hEvN (by omega) hξ_nn hξ_le_14 (by linarith) y).2
        rw [Set.mem_Icc]; constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
      have hmatch : (fun y : ℕ => ∏ p ∈ (Finset.range y).filter Nat.Prime,
          Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) *
          (if 2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ)) then 1 + ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * ((p : ℝ) - ξ))
            else if p = 2 then (if Even (N : ℤ) then 1 else 1 / (2 - ξ)) else 1)) = G N ξ := by
        funext y; unfold G Phi
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        congr 1
        by_cases h1 : 2 < p ∧ ¬ (p ∣ N)
        · have h1z : 2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ)) := ⟨h1.1, fun hd => h1.2 (Int.ofNat_dvd.mp hd)⟩
          have h1p : p.Prime ∧ 2 < p ∧ ¬ (p ∣ N) := ⟨hpp, h1.1, h1.2⟩
          simp [h1z, h1p]
        · have h1z : ¬ (2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ))) := fun h => h1 ⟨h.1, fun hd => h.2 (Int.ofNat_dvd.mpr hd)⟩
          have h1p : ¬ (p.Prime ∧ 2 < p ∧ ¬ (p ∣ N)) := fun h => h1 ⟨h.2.1, h.2.2⟩
          simp [h1z, h1p, hEvZ, hEvN]
      have hG_tend' : Filter.Tendsto (G N ξ) Filter.atTop (nhds G_val) := by
        dsimp only [m, ξ] at hmatch
        rw [← hmatch]
        rw [hsN_eq] at hG_tend
        exact hG_tend
      have hmem := isClosed_Icc.mem_of_tendsto hG_tend' (Filter.Eventually.of_forall hclosed)
      rw [abs_le]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hJ_bd := htransfer false G_val hG_near (by
      dsimp only [m, ξ]
      rw [hsN_eq] at hG_bd
      have hrf_eq : ∀ d : ℕ, (if Nat.Coprime d (Int.natAbs (N : ℤ)) ∧ Even ((N : ℤ) * (d : ℤ)) then
            ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) else 0) = rfun N d := fun d => by
        unfold rfun rho
        have hEvNd : Even (N * d) := hEvN.mul_right d
        have hEvNdZ : Even ((N : ℤ) * (d : ℤ)) := hEvZ.mul_right (d : ℤ)
        simp only [Int.natAbs_natCast, hEvNd, hEvNdZ, and_true]
      simpa only [Bool.false_eq_true, ↓reduceIte, one_mul, hflN, hj_eq_r', hrf_eq] using hG_bd)
    simp only [↓reduceIte] at hJb_bd
    simp only [Bool.false_eq_true, ↓reduceIte] at hJ_bd
    change (1 - ε') * H j N ≤ (piJb j N : ℝ) ∧ (piJ j N : ℝ) ≤ (1 + ε') * H j N
    exact ⟨by linarith [(abs_le.mp hJb_bd).1], by linarith [(abs_le.mp hJ_bd).2]⟩
  -- PART 2: Filtered cntHit asymptotic at Z' = min Z Y_sm: |cntHit sqfree (L^B) Z' j N - betaZ' * H j N| ≤ ε' * betaZ' * H j N
  have hSub_asymp : ∀ sqfree : Bool,
      |(cntHit sqfree (L ^ B) Z' j N : ℝ) - betaZ' * H j N| ≤ ε' * (betaZ' * H j N) := by
    intro sqfree
    let F_j : ℝ := ∑ k ∈ (M_sub X Y_sm j sqfree P_hit).filter (fun k => k < N),
      phiTotal M₀ R_tent (N - k) * ArithmeticFunction.vonMangoldt (N - k)
    let M_sum : ℝ := Sstar N * ∑ k ∈ (M_sub X Y_sm j sqfree P_hit).filter (fun k => k < N), rfun N k
    let S_hit : ℝ := ∑ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m =>
      ArithmeticFunction.cardFactors m = j ∧ (sqfree = true → Squarefree m) ∧ P_hit m), rfun N m
    -- Step A: |F_j - M_sum| ≤ 2 * (X / L^5)
    have hF_vs_M : |F_j - M_sum| ≤ 2 * ((X : ℝ) / L ^ (5 : ℝ)) := by
      have hF_eq : (F_j : ℂ) = ∫ θ in (0 : ℝ)..1,
          S_total M₀ R_tent θ * S_j_sub X Y_sm j sqfree P_hit θ * ee (-(N : ℝ) * θ) := by
        rw [fourier_coeff_S_total_mul_S_j_sub (by omega) (by linarith) hN2X hcov4]; dsimp [F_j]; push_cast; rfl
      have hcF : Continuous (fun θ : ℝ => S_total M₀ R_tent θ * S_j_sub X Y_sm j sqfree P_hit θ * ee (-(N : ℝ) * θ)) :=
        ((continuous_S_total M₀ R_tent).mul (continuous_S_j_sub X j Y_sm sqfree P_hit)).mul (continuous_ee_mul (-(N : ℝ)))
      have hsplit : (∫ θ in (0 : ℝ)..1, S_total M₀ R_tent θ * S_j_sub X Y_sm j sqfree P_hit θ * ee (-(N : ℝ) * θ)) =
          (∫ θ in (0 : ℝ)..1, if θ ∈ majorArcs X Q₀ Q₁ then
              S_total M₀ R_tent θ * S_j_sub X Y_sm j sqfree P_hit θ * ee (-(N : ℝ) * θ) else 0) + I_minor_sub sqfree N := by
        have hint_maj : IntervalIntegrable (fun θ => if θ ∈ majorArcs X Q₀ Q₁ then
            S_total M₀ R_tent θ * S_j_sub X Y_sm j sqfree P_hit θ * ee (-(N : ℝ) * θ) else 0) volume 0 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
          exact (((hcF.intervalIntegrable (μ := volume) 0 1).1).indicator (measurableSet_majorArcs X Q₀ Q₁)).congr
            (Filter.Eventually.of_forall fun θ => by simp only [Set.indicator])
        have hint_min : IntervalIntegrable (fun θ => if θ ∈ minorArcs X Q₀ Q₁ then
            S_total M₀ R_tent θ * S_j_sub X Y_sm j sqfree P_hit θ * ee (-(N : ℝ) * θ) else 0) volume 0 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
          exact (((hcF.intervalIntegrable (μ := volume) 0 1).1).indicator (measurableSet_minorArcs X Q₀ Q₁)).congr
            (Filter.Eventually.of_forall fun θ => by simp only [Set.indicator])
        dsimp [I_minor_sub]; rw [← intervalIntegral.integral_add hint_maj hint_min]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        by_cases hm : θ ∈ majorArcs X Q₀ Q₁
        · rw [if_pos hm, if_neg (fun h => h hm), add_zero]
        · rw [if_neg hm, if_pos (show θ ∈ minorArcs X Q₀ Q₁ from hm), zero_add]
      rw [show |F_j - M_sum| = ‖(F_j : ℂ) - (M_sum : ℂ)‖ by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs],
          hF_eq, hsplit, show _ + I_minor_sub sqfree N - (M_sum : ℂ) = (_ - (M_sum : ℂ)) + I_minor_sub sqfree N by ring]
      exact (norm_add_le _ _).trans (by linarith [hMaj_sub_bd sqfree, hIminor_sub_bd sqfree])
    -- Step B: |M_sum - Sstar N * S_hit| ≤ X / L^5
    have hM_vs_Hit : |M_sum - Sstar N * S_hit| ≤ (X : ℝ) / L ^ (5 : ℝ) := by
      have hMsub_eq : M_sub X Y_sm j sqfree P_hit = (M_good X Y_sm j sqfree).filter P_hit :=
        M_sub_eq_filter_hit (by linarith) hZ'_le_Y
      have hsub : (M_sub X Y_sm j sqfree P_hit).filter (fun k => k < N) ⊆
          (Finset.Icc 1 (N - 1)).filter (fun m => ArithmeticFunction.cardFactors m = j ∧ (sqfree = true → Squarefree m) ∧ P_hit m) := by
        intro k hk
        rw [hMsub_eq, Finset.mem_filter, Finset.mem_filter, M_good, Finset.mem_filter, Finset.mem_Icc] at hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk.1.1.1.1, by omega⟩, hk.1.1.2.1, hk.1.1.2.2.1, hk.1.2⟩
      have hdiff_eq : Sstar N * S_hit - M_sum = ∑ k ∈ ((Finset.Icc 1 (N - 1)).filter (fun m =>
          ArithmeticFunction.cardFactors m = j ∧ (sqfree = true → Squarefree m) ∧ P_hit m)) \
            ((M_sub X Y_sm j sqfree P_hit).filter (fun k => k < N)), Sstar N * rfun N k := by
        dsimp [M_sum, S_hit]
        rw [← Finset.sum_sdiff hsub, mul_add, Finset.mul_sum]; ring
      rw [abs_sub_comm, hdiff_eq, abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (Sstar_pos N).le (rfun_nonneg N k))]
      have hsdiff_sub : ((Finset.Icc 1 (N - 1)).filter (fun m =>
          ArithmeticFunction.cardFactors m = j ∧ (sqfree = true → Squarefree m) ∧ P_hit m)) \
            ((M_sub X Y_sm j sqfree P_hit).filter (fun k => k < N)) ⊆
          (Finset.Icc 1 (N - 1)).filter (fun k =>
            ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k) ∧ k ∉ M_good X Y_sm j sqfree) := by
        intro k hk; rw [Finset.mem_sdiff, Finset.mem_filter] at hk
        refine Finset.mem_filter.mpr ⟨hk.1.1, hk.1.2.1, hk.1.2.2.1, fun hM => hk.2 ?_⟩
        rw [hMsub_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hM, hk.1.2.2.2⟩, by have := (Finset.mem_Icc.mp hk.1.1).2; omega⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun k _ _ => mul_nonneg (Sstar_pos N).le (rfun_nonneg N k)).trans (hSstar_miss_le sqfree)
    -- Step C: |Sstar N * S_hit / log N - betaZ' * H j N| ≤ (ε' / 10) * (betaZ' * H j N)
    have hHit_main : |Sstar N * S_hit / Real.log (N : ℝ) - betaZ' * H j N| ≤ (ε' / 10) * (betaZ' * H j N) := by
      have hMH := hMainHit X hX_ge_main N hEvN hXN hN2X Z' hZ'_lo hZ'_le_Y sqfree
      dsimp only at hMH
      let main_hit : ℝ := betaZ' * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (j - 1) /
        (((Nat.factorial (j - 1)) : ℝ) * Real.log (N : ℝ))
      have hscale : Sstar N * main_hit / Real.log (N : ℝ) = betaZ' * H j N := by
        dsimp [main_hit, H]; rw [hSstar_eq]; field_simp [hlogN_pos.ne', (show ((Nat.factorial (j - 1) : ℕ) : ℝ) ≠ 0 by positivity)]
      rw [← hscale, show Sstar N * S_hit / Real.log (N : ℝ) - Sstar N * main_hit / Real.log (N : ℝ) =
          (Sstar N / Real.log (N : ℝ)) * (S_hit - main_hit) by ring,
          abs_mul, abs_of_nonneg (div_nonneg (Sstar_pos N).le hlogN_pos.le)]
      have h1 := mul_le_mul_of_nonneg_left hMH (div_nonneg (Sstar_pos N).le hlogN_pos.le)
      exact h1.trans (le_of_eq (by ring))
    -- Step D: |F_j / log N - betaZ' * H j N| ≤ (ε' / 2) * (betaZ' * H j N)
    have hFj_vs_betaH : |F_j / Real.log (N : ℝ) - betaZ' * H j N| ≤ (ε' / 2) * (betaZ' * H j N) := by
      have h1 : |F_j / Real.log (N : ℝ) - Sstar N * S_hit / Real.log (N : ℝ)| ≤ 3 * ((X : ℝ) / L ^ (5 : ℝ)) := by
        rw [← sub_div, abs_div, abs_of_pos hlogN_pos]
        exact (div_le_self (abs_nonneg _) (by linarith)).trans (by linarith [abs_sub_le F_j M_sum (Sstar N * S_hit)])
      have htri := abs_sub_le (F_j / Real.log (N : ℝ)) (Sstar N * S_hit / Real.log (N : ℝ)) (betaZ' * H j N)
      have hnn : 0 ≤ ε' * (betaZ' * H j N) := mul_nonneg hε'_pos.le (mul_nonneg hbetaZ'_pos.le hH_pos.le)
      linarith only [h1, hHit_main, htri, hX_L5_le_betaH, hnn]
    -- Step E: Apply cnt_vs_weighted_F_j_sub
    have hcnt := cnt_vs_weighted_F_j_sub (X := X) (M₀ := M₀) (R_tent := R_tent) (j := j) (N := N)
      (Y_sm := Y_sm) (LB := L ^ B) (Z := Z') (sqfree := sqfree)
      hX1000 hM₀_ge500 hRcov hXN hN2X h4M₀_le_X (by linarith) hZ'_le_Y hlog_half
    dsimp only at hcnt
    have hweight : 2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) * (F_j / Real.log (N : ℝ)) ≤
        (ε' / 10) * (betaZ' * H j N) := by
      have hrat_nn : 0 ≤ 2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) := by
        refine mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg ?_) hlogN_pos.le)
        rw [one_le_div (by positivity)]; exact_mod_cast (show 2 * M₀ ≤ N by omega)
      have hFj_hi : F_j / Real.log (N : ℝ) ≤ (1 + ε' / 2) * (betaZ' * H j N) := by linarith [(abs_le.mp hFj_vs_betaH).2]
      calc _ ≤ 2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) * ((1 + ε' / 2) * (betaZ' * H j N)) :=
            mul_le_mul_of_nonneg_left hFj_hi hrat_nn
        _ = (2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) * (1 + ε' / 2)) * (betaZ' * H j N) := by ring
        _ ≤ (ε' / 10) * (betaZ' * H j N) := mul_le_mul_of_nonneg_right hrat_wt_le (mul_nonneg hbetaZ'_pos.le hH_pos.le)
    have htri := abs_sub_le (cntHit sqfree (L ^ B) Z' j N : ℝ) (F_j / Real.log (N : ℝ)) (betaZ' * H j N)
    linarith
  -- PART 3: Final clamping from Z' = min Z Y_sm to Z, and all 7 conjuncts!
  have hcnt_eq : cnt = cntHit false (L ^ B) Z j N := by
    dsimp [cnt]; unfold cntHit hasHitPrime
    congr 1; ext p; simp only [Finset.mem_filter, Bool.false_eq_true, false_implies, true_and]
  have hcntb_eq : cntb = cntHit true (L ^ B) Z j N := by
    dsimp [cntb]; unfold cntHit hasHitPrime
    congr 1; ext p; simp only [Finset.mem_filter, true_implies]
  have hcnt_bds : ∀ (sqfree : Bool),
      (1 - ε) * betaZ * H j N ≤ (cntHit sqfree (L ^ B) Z j N : ℝ) ∧
      (cntHit sqfree (L ^ B) Z j N : ℝ) ≤ (1 + ε) * betaZ * H j N := by
    intro sqfree
    have hS := hSub_asymp sqfree
    by_cases hZY : Z ≤ Y_sm
    · have hZ'eq : Z' = Z := min_eq_left hZY
      have hbeq : betaZ' = betaZ := by dsimp [betaZ']; rw [hZ'eq]; rfl
      rw [hZ'eq, hbeq] at hS
      constructor
      · have h1 := (abs_le.mp hS).1
        have h2 : (1 - ε) * betaZ * H j N ≤ (1 - ε') * betaZ * H j N := by
          have hnn : 0 ≤ betaZ * H j N := mul_nonneg hbetaZ_pos.le hH_pos.le
          have hle : 1 - ε ≤ 1 - ε' := by linarith only [hε'_le4, hε]
          rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hle hnn
        linarith only [h1, h2]
      · have h1 := (abs_le.mp hS).2
        have h2 : (1 + ε') * betaZ * H j N ≤ (1 + ε) * betaZ * H j N := by
          have hnn : 0 ≤ betaZ * H j N := mul_nonneg hbetaZ_pos.le hH_pos.le
          have hle : 1 + ε' ≤ 1 + ε := by linarith only [hε'_le4, hε]
          rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hle hnn
        linarith only [h1, h2]
    · push Not at hZY
      have hZ'eq : Z' = Y_sm := min_eq_right hZY.le
      have hbetaZ'_ge : 1 - ε' / 10 ≤ betaZ' := by dsimp [betaZ']; rw [hZ'eq]; exact hY_beta
      have hbetaZ'_le_betaZ : betaZ' ≤ betaZ := by
        dsimp [betaZ']; rw [hbeta_eq_def]; unfold betaZDef
        exact beta_mono (div_nonneg (bsumDef_nonneg L B Z') hL2_pos.le)
          (div_le_div_of_nonneg_right (bsumDef_mono hZ'_le_Z) hL2_pos.le) ((div_le_one hL2_pos).mpr hbsumZ_le)
      have hcnt_ge : (cntHit sqfree (L ^ B) Z' j N : ℝ) ≤ (cntHit sqfree (L ^ B) Z j N : ℝ) :=
        Nat.cast_le.mpr (cntHit_mono hZ'_le_Z)
      have hcnt_le_full : (cntHit sqfree (L ^ B) Z j N : ℝ) ≤ (1 + ε') * H j N := by
        cases sqfree
        · exact (Nat.cast_le.mpr cntHit_false_le_piJ).trans hFull_asymp.2
        · exact ((Nat.cast_le.mpr cntHit_true_le_piJb).trans (Nat.cast_le.mpr (piJb_le_piJ j N))).trans hFull_asymp.2
      constructor
      · have hlo1 : (1 - ε') * betaZ' * H j N ≤ (cntHit sqfree (L ^ B) Z' j N : ℝ) := by
          linarith [(abs_le.mp hS).1]
        have hlo2 : (1 - 2 * ε') * H j N ≤ (1 - ε') * betaZ' * H j N := by
          have : 1 - 2 * ε' ≤ (1 - ε') * betaZ' := by nlinarith only [hbetaZ'_ge, hε'_pos, hε'_le10]
          nlinarith only [this, hH_pos]
        have hlo3 : (1 - ε) * betaZ * H j N ≤ (1 - 2 * ε') * H j N := by
          by_cases h1ε : 0 ≤ 1 - ε
          · have hle1 : (1 - ε) * betaZ ≤ 1 - ε := mul_le_of_le_one_right h1ε hbetaZ_hi
            have hle2 : (1 - ε) * betaZ ≤ 1 - 2 * ε' := by linarith only [hle1, hε'_le4, hε]
            exact mul_le_mul_of_nonneg_right hle2 hH_pos.le
          · push Not at h1ε
            have hneg : (1 - ε) * betaZ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1ε.le hbetaZ_pos.le
            have hpos : 0 ≤ 1 - 2 * ε' := by linarith only [hε'_le10]
            exact mul_le_mul_of_nonneg_right (hneg.trans hpos) hH_pos.le
        linarith
      · have hhi : 1 + ε' ≤ (1 + ε) * betaZ := by
          have h1 : 1 - ε' / 10 ≤ betaZ := hbetaZ'_ge.trans hbetaZ'_le_betaZ
          nlinarith only [h1, hε'_pos, hε'_le10, hε'_le4]
        have hhi2 : (1 + ε') * H j N ≤ (1 + ε) * betaZ * H j N := by nlinarith only [hhi, hH_pos]
        exact hcnt_le_full.trans hhi2
  have hc1 := hcnt_bds false
  have hc2 := hcnt_bds true
  rw [hcnt_eq, hcntb_eq]
  refine ⟨hc1.1, hc1.2, hc2.1, hc2.2, ?_, ?_, ?_⟩
  · have h1 : betaZ - ε ≤ 1 - ε' := by linarith [hbetaZ_hi, hε'_le4]
    exact (mul_le_mul_of_nonneg_right h1 hH_pos.le).trans hFull_asymp.1
  · exact_mod_cast piJb_le_piJ j N
  · have h1 : 1 + ε' ≤ 4 - 3 * betaZ + ε := by linarith [hbetaZ_hi, hε'_le4]
    exact hFull_asymp.2.trans (mul_le_mul_of_nonneg_right h1 hH_pos.le)

end
end KcOmegaVeryShortV2.Assembly

