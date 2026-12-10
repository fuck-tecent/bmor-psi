import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.Basic
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.ShortParseval
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MinorArcsChar
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MinorArcs
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MajorArcsPrep
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MajorArcsTools
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MajorArcs
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.AssemblyHelpers
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.AssemblyPrep

/-!
# Final Assembly for `KcOmegaVeryShortAsymptotic`

Combines:
- `short_interval_parseval` (`ShortParseval.lean`),
- `minor_arc_short_interval_L2` (`MinorArcs.lean`),
- `major_arc_main_eval` (`MajorArcs.lean`, using `SingularTail.lean`),
- `pi_vs_weighted_F_j` (`AssemblyHelpers.lean`),
- `hGRH` (`SingleN2sSelberg.GRHProp`) and `hSD` (`SDProp`)
to prove the exact statement of `Conjectures.Goldbach.KcOmegaVeryShortAsymptotic`.
-/

namespace KcOmegaVeryShortAsymptotic.Assembly

open Finset Real Complex MeasureTheory Set Filter Topology
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval
open KcOmegaVeryShortAsymptotic.MinorArcs KcOmegaVeryShortAsymptotic.MajorArcs
open scoped BigOperators Classical

noncomputable section

/-! ### Main Theorem Assembly -/

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
/-- Core theorem of `KcOmegaVeryShortAsymptotic` parameterized by `hGRH` and `hSD`. -/
theorem kcOmegaVeryShortAsymptotic_core (hGRH : SingleN2sSelberg.GRHProp) (hSD : SDProp) :
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let S : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let H : ℕ → ℕ → ℝ := fun j N => S N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (j - 1) / (((Nat.factorial (j - 1)) : ℝ) * (Real.log (N : ℝ)) ^ 2)
    let piJ_ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card
    let piJb_ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card
    let _pi : ℕ → ℕ := fun N => ((Finset.range (N + 1)).filter Nat.Prime).card
    ∀ j : ℕ, 2 ≤ j → ∀ A : ℝ, 0 < A → ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
      let B : ℝ := 600000 * (112 * A + 426)
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ a len : ℕ, X ≤ a → a + len ≤ 2 * X → (Real.log (X : ℝ)) ^ (8 * B) ≤ (len : ℝ) →
        |Real.log (Real.log (len : ℝ)) - Real.log (Real.log (X : ℝ))| ≤ δ * Real.log (Real.log (X : ℝ)) →
        ∃ E : Finset ℕ, E ⊆ (Finset.Icc a (a + len)).filter Even ∧ (E.card : ℝ) ≤ (len : ℝ) / (Real.log (X : ℝ)) ^ A ∧
          ∀ N ∈ Finset.Icc a (a + len), Even N → N ∉ E →
            (1 - ε) * H j N ≤ (piJb_ j N : ℝ) ∧ (piJb_ j N : ℝ) ≤ (piJ_ j N : ℝ) ∧ (piJ_ j N : ℝ) ≤ (1 + ε) * H j N := by
  intro C₂ S H piJ_ piJb_ _pi j hj A hA _δ _hδ ε hε B
  -- Gather GRH minor/major arc bounds and Selberg-Delange at R = 1
  obtain ⟨C_M, hCM, hMin⟩ := minor_arc_short_interval_L2 hGRH
  obtain ⟨C_maj, hCmaj, hMaj⟩ := major_arc_main_eval hGRH
  obtain ⟨C_sd, hCsd, X0_sd, hSD_1⟩ := hSD (1 : ℝ) zero_lt_one
  -- Properties of pR, R1g, R1f at R = 1
  let pR : ℕ := sInf {p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)}
  have hpR_ne : {p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)}.Nonempty := ⟨2, Nat.prime_two, by norm_num⟩
  have hpR_mem : pR.Prime ∧ (1 : ℝ) < (pR : ℝ) := Nat.sInf_mem hpR_ne
  let Rp : ℝ := ((1 : ℝ) + (pR : ℝ)) / 2
  let R1g : ℝ := ((1 : ℝ) + Rp) / 2
  let R1f : ℝ := ((1 : ℝ) + ((1 : ℝ) + 1)) / 2
  have h1_lt_R1g : (1 : ℝ) < R1g := by dsimp [R1g, Rp]; linarith [hpR_mem.2]
  have h1_lt_R1f : (1 : ℝ) < R1f := by dsimp [R1f]; norm_num
  -- Continuity of Gamma(1 + x) at x = 0
  let η : ℝ := min (1 / 10 : ℝ) (ε / 40)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_le10 : η ≤ 1 / 10 := min_le_left _ _
  have hη_leε : η ≤ ε / 40 := min_le_right _ _
  have hGam_cont : ContinuousAt (fun x : ℝ => Real.Gamma (1 + x)) 0 := by
    have hne : ∀ m : ℕ, (1 : ℝ) + 0 ≠ -(m : ℝ) := fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hca : ContinuousAt Real.Gamma (1 + 0) := (Real.differentiableAt_Gamma hne).continuousAt
    exact hca.comp (continuousAt_const.add continuousAt_id)
  have hGam_nhds : ∀ᶠ x : ℝ in nhds (0 : ℝ), |Real.Gamma (1 + x) - 1| < η := by
    have h1 := hGam_cont.tendsto.eventually (Metric.ball_mem_nhds (Real.Gamma (1 + 0)) hη_pos)
    filter_upwards [h1] with x hx
    simpa [Metric.mem_ball, Real.dist_eq] using hx
  obtain ⟨δ_Γ, hδΓ_pos, hδΓ⟩ := Metric.eventually_nhds_iff.mp hGam_nhds
  -- Asymptotic thresholds for X using Filter.Eventually
  let r' : ℕ := j - 1
  have hr'_pos : 1 ≤ r' := by dsimp [r']; omega
  have hr'_R_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast hr'_pos
  have hL_atTop : Filter.Tendsto (fun x : ℝ => Real.log x) Filter.atTop Filter.atTop := Real.tendsto_log_atTop
  have hL2_atTop : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_atTop : Filter.Tendsto (fun x : ℝ => Real.log (Real.log (Real.log x))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hL2_atTop
  -- Helper limit 1: log t / √t → 0, hence for any K > 0, eventually K * log(log x) ≤ √(log x)
  have hlog_vs_sqrt : ∀ K : ℝ, 0 < K →
      ∀ᶠ x : ℝ in Filter.atTop, K * Real.log (Real.log x) ≤ Real.sqrt (Real.log x) := by
    intro K hK
    have h0 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
    filter_upwards [(h0.comp hL_atTop).eventually (Iio_mem_nhds (show 0 < 1 / K by positivity)),
      hL_atTop.eventually_ge_atTop (3 : ℝ)] with x hx hL3
    simp only [Function.comp_apply, Set.mem_Iio, Real.rpow_one] at hx
    rw [← Real.sqrt_eq_rpow] at hx
    have hsq_pos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr (by linarith)
    rw [div_lt_div_iff₀ hsq_pos hK] at hx
    linarith
  -- Helper limit 2: (log x)^P ≤ x^(1/4) for any P > 0
  have hpoly_vs_x14 : ∀ P : ℝ,
      ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ P ≤ x ^ (1 / 4 : ℝ) := by
    intro P
    have h0 := (isLittleO_log_rpow_rpow_atTop P (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero
    filter_upwards [h0.eventually (Iio_mem_nhds zero_lt_one), Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
    exact ((div_lt_one (Real.rpow_pos_of_pos (by linarith) (1 / 4))).mp hx).le
  -- Helper limit 3: (12 * L₃ + 34) / L₂ → 0, so eventually (12 * L₃ + 34) ≤ c * L₂ for any c > 0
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
      have := (le_trans (le_max_right _ _) hL2)
      have := (div_le_iff₀ hc).mp this; linarith
    linarith
  -- Concrete small target ratio c_small for sN / L₂
  let c_small : ℝ := min (1 / 4 : ℝ) (η / (100 * ((r' : ℝ) + 1)))
  have hc_small_pos : 0 < c_small := lt_min (by norm_num) (by positivity)
  -- Concrete lower threshold M_L2 on L₂
  let M_L2 : ℝ := max 1000 (max (4 * ((Nat.factorial r' : ℕ) : ℝ))
    (max (4 * (r' : ℝ) / δ_Γ) (max (100 * ((r' : ℝ) + 1) / η)
      (100 * (4 * C_sd + 100) * ((r' : ℝ) + 1) / ε))))
  -- Concrete lower threshold M_L on L
  let M_L : ℝ := max (100000000 : ℝ) (max (1000 * (C_M + C_maj + C_sd + 100) * (1 + Real.exp 130))
    (max ((1000 / ε) ^ 2) (1000 * (A + 100))))
  -- Combine all eventually-true conditions on x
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
  refine ⟨max 100000 (⌈X_thresh⌉₊ + 1), ?_⟩
  intro X hX a len ha hlen_hi hlen_lo _hloglog
  have hX_ge_thresh : X_thresh ≤ (X : ℝ) := by
    have h1 : (⌈X_thresh⌉₊ : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show ⌈X_thresh⌉₊ ≤ X by omega)
    exact (Nat.le_ceil X_thresh).trans h1
  obtain ⟨hX1000R, hXsd, hL_ML, hL2_ML2, hL2_sq10, hL2_sq6, hL100_x14, hsN_csmall⟩ :=
    hX_thresh (X : ℝ) hX_ge_thresh
  have hX1000 : 1000 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  let L : ℝ := Real.log (X : ℝ)
  let L₂ : ℝ := Real.log (Real.log (X : ℝ))
  have hL_ge_1e8 : (100000000 : ℝ) ≤ L := le_trans (le_max_left _ _) hL_ML
  have hL_pos : 0 < L := by linarith
  have hL2_ge_1000 : (1000 : ℝ) ≤ L₂ := le_trans (le_max_left _ _) hL2_ML2
  have hL2_pos : 0 < L₂ := by linarith
  have hsqL_ge_1e4 : (10000 : ℝ) ≤ Real.sqrt L := by
    have h1 : (10000 : ℝ) ^ 2 ≤ L := by norm_num; linarith
    exact Real.le_sqrt_of_sq_le h1
  have hsqL_le_L : 10000 * Real.sqrt L ≤ L := by
    have h1 : (10000 : ℝ) * Real.sqrt L ≤ Real.sqrt L * Real.sqrt L :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg L)
    rwa [Real.mul_self_sqrt hL_pos.le] at h1
  have hL2_le_L : L₂ ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
  -- Concrete parameters at scale X
  let Q₀ : ℝ := Real.exp (100 * Real.sqrt L)
  let Q₁ : ℝ := Real.exp (400 * Real.sqrt L)
  let Y_sm : ℝ := (X : ℝ) ^ (1 / (200 * L₂))
  let M₀ : ℕ := ⌊(X : ℝ) / L ^ (20 : ℝ)⌋₊
  let R_tent : ℕ := Nat.log 2 (2 * X / M₀)
  let Q_max : ℕ := ⌊(len : ℝ) / L ^ (A + 50)⌋₊
  -- Basic parameter inequalities
  have hQ₀_ge1 : 1 ≤ Q₀ := Real.one_le_exp (by positivity)
  have hQ₁_ge1 : 1 ≤ Q₁ := Real.one_le_exp (by positivity)
  have hLA120_le_exp10 : L ^ (A + 120) ≤ Real.exp (10 * Real.sqrt L) := by
    rw [Real.rpow_def_of_pos hL_pos, mul_comm]
    exact Real.exp_le_exp.mpr hL2_sq10
  have hLA120_le_Q₀ : L ^ (A + 120) ≤ Q₀ :=
    hLA120_le_exp10.trans (Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg L]))
  have hQ03Q12_eq : Q₀ ^ 3 * Q₁ ^ 2 = Real.exp (1100 * Real.sqrt L) := by
    dsimp [Q₀, Q₁]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have hQ03Q12_le_x14 : Q₀ ^ 3 * Q₁ ^ 2 ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hQ03Q12_eq, Real.rpow_def_of_pos hX_pos]
    exact Real.exp_le_exp.mpr (by change 1100 * Real.sqrt L ≤ L * (1 / 4); linarith)
  have hQ₀_le_x14 : Q₀ ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Q₀ ≤ Q₀ ^ 3 * Q₁ ^ 2 := by
      have hQ03 : Q₀ ≤ Q₀ ^ 3 := by
        calc Q₀ = Q₀ * 1 * 1 := by ring
          _ ≤ Q₀ * Q₀ * Q₀ := mul_le_mul (mul_le_mul_of_nonneg_left hQ₀_ge1 (by linarith)) hQ₀_ge1 zero_le_one (by positivity)
          _ = Q₀ ^ 3 := by ring
      have hQ12 : 1 ≤ Q₁ ^ 2 := one_le_pow₀ hQ₁_ge1
      nlinarith only [hQ₀_ge1, hQ03, hQ12]
    exact h1.trans hQ03Q12_le_x14
  have hdisj : 2 * Q₀ ^ 2 * Q₁ < (X : ℝ) := by
    have hprod : 2 * Q₀ ^ 2 * Q₁ ≤ Q₀ ^ 3 * Q₁ ^ 2 := by
      have h2 : (2 : ℝ) ≤ Q₀ := by
        have : L ≤ L ^ (A + 120) := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : (1 : ℝ) ≤ A + 120)
        linarith
      have hQ02 : 0 ≤ Q₀ ^ 2 := sq_nonneg Q₀
      have hQ12 : Q₁ ≤ Q₁ ^ 2 := by nlinarith only [hQ₁_ge1]
      have hstep1 : 2 * Q₀ ^ 2 ≤ Q₀ ^ 3 := by
        have := mul_le_mul_of_nonneg_right h2 hQ02
        linarith [show Q₀ * Q₀ ^ 2 = Q₀ ^ 3 by ring]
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
    have h1 : (X : ℝ) ^ (3 / 4 : ℝ) * L ^ (20 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hL20_le_x14 (by positivity)
    rw [← Real.rpow_add hX_pos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have hM₀_ge500 : 500 ≤ M₀ := by
    refine Nat.le_floor ?_
    have h500 : (500 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : (500 : ℝ) ^ (4 : ℝ) ≤ (X : ℝ) ^ (3 : ℝ) := by
        have : (500 : ℝ) ^ 4 ≤ (100000 : ℝ) ^ 3 := by norm_num
        have h3 : (100000 : ℝ) ^ 3 ≤ (X : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hX1000R 3
        simpa [Real.rpow_natCast] using this.trans h3
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hX_pos.le] at h2
      norm_num at h2; exact h2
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
      have hdm := Nat.div_add_mod (2 * X) M₀
      have hml := Nat.mod_lt (2 * X) (by omega : 0 < M₀)
      nlinarith only [hdm, hml]
    have h3 : (2 * X / M₀ + 1) * M₀ ≤ 2 ^ (R_tent + 1) * M₀ := Nat.mul_le_mul_right M₀ (by omega)
    omega
  have hRmax : 4 * (2 ^ R_tent * M₀) ≤ 8 * X := by
    have hKpos : 2 * X / M₀ ≠ 0 := (Nat.div_pos (by omega) (by omega)).ne'
    have h1 : 2 ^ R_tent ≤ 2 * X / M₀ := Nat.pow_log_le_self 2 hKpos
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
      have hsplit : L ^ (A + 50) = L ^ (20 : ℝ) * L ^ (A + 30) := by
        rw [← Real.rpow_add hL_pos]; congr 1; ring
      have hL30 : (4 : ℝ) ≤ L ^ (A + 30) := by
        have : L ≤ L ^ (A + 30) := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by linarith : (1 : ℝ) ≤ A + 30)
        linarith
      have hhalf : (X : ℝ) / L ^ (A + 50) ≤ ((X : ℝ) / L ^ (20 : ℝ)) / 4 := by
        rw [hsplit, div_div]
        exact div_le_div_of_nonneg_left hX_pos.le (by positivity) (mul_le_mul_of_nonneg_left hL30 (by positivity))
      have hM500R : (500 : ℝ) ≤ (X : ℝ) / L ^ (20 : ℝ) := by
        have : (500 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge500
        exact this.trans hM₀_le_real
      linarith
    have h4 : (X : ℝ) / L ^ (20 : ℝ) - 1 ≤ (M₀ : ℝ) := by linarith [Nat.lt_floor_add_one ((X : ℝ) / L ^ (20 : ℝ))]
    exact_mod_cast (show (Q_max : ℝ) ≤ 2 * (M₀ : ℝ) by linarith)
  -- Y_sm properties: √Y_sm = exp(L / (400 * L₂)) ≥ Q₀^3 * Q₁^2 * L^100
  have hsqrt_Ysm : Real.sqrt Y_sm = Real.exp (L / (400 * L₂)) := by
    dsimp [Y_sm]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le, Real.rpow_def_of_pos hX_pos]
    congr 1; ring
  have hQ3Q2L_le_sqY : Q₀ ^ 3 * Q₁ ^ 2 * L ^ (100 : ℝ) ≤ Real.sqrt Y_sm := by
    rw [hQ03Q12_eq, hsqrt_Ysm, Real.rpow_def_of_pos hL_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [le_div_iff₀ (by positivity)]
    have h1 : Real.sqrt L * L₂ ≤ L / 1000000 := by
      have := mul_le_mul_of_nonneg_left hL2_sq6 (Real.sqrt_nonneg L)
      rw [← mul_assoc, mul_comm (Real.sqrt L) (1000000 : ℝ), mul_assoc, Real.mul_self_sqrt hL_pos.le] at this
      linarith
    have h2 : L₂ ≤ Real.sqrt L := by linarith
    have h3 : L₂ * L₂ ≤ L / 1000000 := (mul_le_mul_of_nonneg_right h2 hL2_pos.le).trans h1
    change (1100 * Real.sqrt L + L₂ * 100) * (400 * L₂) ≤ L
    nlinarith only [h1, h3, hL_pos]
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
    rw [Real.sq_sqrt (by dsimp [Y_sm]; positivity)] at hsq
    linarith
  have hYsm_le_X : Y_sm ≤ (X : ℝ) := by
    dsimp [Y_sm]
    have hexp : 1 / (200 * L₂) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (X : ℝ)) hexp
  have hYsm_ge_sq : Real.sqrt Y_sm ≤ Y_sm := by
    have h1 : (1 : ℝ) ≤ Real.sqrt Y_sm := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ Y_sm by linarith); rwa [Real.sqrt_one] at this
    nlinarith only [h1, Real.sq_sqrt (show 0 ≤ Y_sm by linarith)]
  -- Minor-arc integral & exceptional set E (purely from Parseval + Markov, ZERO E_ω!)
  let I_minor : Bool → ℕ → ℂ := fun sqfree N =>
    ∫ β in (0 : ℝ)..1,
      if β ∈ minorArcs X Q₀ Q₁ then
        S_total M₀ R_tent β * S_j X Y_sm j sqfree β * ee (-(N : ℝ) * β)
      else 0
  let E_pair : Bool → Finset ℕ := fun sqfree =>
    (Finset.Icc a (a + len)).filter (fun N => (X : ℝ) / L ^ (5 : ℝ) < ‖I_minor sqfree N‖)
  -- Uniform MF bound from minor_arc_short_interval_L2: ≤ X / L ^ (A + 25)
  have hMF_bd : ∀ θ : ℝ,
      ∫ β in (θ - 1 / (4 * (len : ℝ)))..(θ + 1 / (4 * (len : ℝ))),
        (if β ∈ minorArcs X Q₀ Q₁ then ‖S_total M₀ R_tent β‖ ^ 2 else 0) ≤
      (X : ℝ) / L ^ (A + 25) := by
    intro θ
    have hQ₁half : Q₁ / (X : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hX_pos]
      have hQ02 : 1 ≤ Q₀ ^ 2 := one_le_pow₀ hQ₀_ge1
      nlinarith only [hQ02, hQ₁_ge1, hdisj]
    have hM := hMin X M₀ R_tent len Q_max Q₀ Q₁ (by omega) hM₀_ge500 hRmax hlen_ge4 hQmax4 hQmax_le_2M₀
      hQ₀_ge1 hQ₁_ge1 hQ₁half θ
    refine hM.trans ?_
    have hlog16 : Real.log (16 * (X : ℝ) + 2) ≤ 2 * L := by
      have h1 : 16 * (X : ℝ) + 2 ≤ (X : ℝ) ^ 2 := by nlinarith only [hX1000R]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2; push_cast at h2; exact h2
    have hlog16_nn : 0 ≤ Real.log (16 * (X : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hT1 : (X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 4 / Q₀ ^ 2 ≤ (X : ℝ) / L ^ (A + 40) := by
      have h1 : (Real.log (16 * (X : ℝ) + 2)) ^ 4 ≤ 16 * L ^ (4 : ℝ) := by
        have hp := pow_le_pow_left₀ hlog16_nn hlog16 4
        have h4 : (2 * L) ^ 4 = 16 * L ^ (4 : ℝ) := by
          rw [show L ^ (4 : ℝ) = L ^ 4 by exact_mod_cast Real.rpow_natCast L 4]; ring
        exact hp.trans_eq h4
      have hQ02 : L ^ (A + 120) ≤ Q₀ ^ 2 := hLA120_le_Q₀.trans (by nlinarith only [hQ₀_ge1])
      have h2 : 16 * L ^ (4 : ℝ) / Q₀ ^ 2 ≤ 1 / L ^ (A + 40) := by
        refine (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL_pos _) hQ02).trans ?_
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _), one_mul]
        have h3 : 16 * L ^ (4 : ℝ) * L ^ (A + 40) ≤ L ^ (A + 45) := by
          have hpow_eq : L ^ (A + 45) = (L ^ (4 : ℝ) * L ^ (A + 40)) * L := by
            rw [show A + 45 = (4 : ℝ) + (A + 40) + 1 by ring, Real.rpow_add hL_pos, Real.rpow_add hL_pos, Real.rpow_one]
          rw [hpow_eq]
          have h16 : (16 : ℝ) ≤ L := by linarith
          calc 16 * L ^ (4 : ℝ) * L ^ (A + 40) = (L ^ (4 : ℝ) * L ^ (A + 40)) * 16 := by ring
            _ ≤ (L ^ (4 : ℝ) * L ^ (A + 40)) * L := mul_le_mul_of_nonneg_left h16 (by positivity)
        exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      calc (X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 4 / Q₀ ^ 2
          ≤ (X : ℝ) * (16 * L ^ (4 : ℝ)) / Q₀ ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hX_pos.le) (by positivity)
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
        have h6 : (2 * L) ^ 6 = 64 * L ^ (6 : ℝ) := by
          rw [show L ^ (6 : ℝ) = L ^ 6 by exact_mod_cast Real.rpow_natCast L 6]; ring
        exact hp.trans_eq h6
      have hQmax_div_len : (Q_max : ℝ) / (len : ℝ) ≤ 1 / L ^ (A + 50) := by
        rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < len by omega)) (Real.rpow_pos_of_pos hL_pos _), one_mul]
        have := Nat.floor_le (show 0 ≤ (len : ℝ) / L ^ (A + 50) by positivity)
        have h := (le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _)).mp this
        dsimp [Q_max]; linarith
      have hinv_Qmax : 1 / (Q_max : ℝ) ≤ 2 / L ^ (A + 50) := by
        have h1 : (len : ℝ) / L ^ (A + 50) / 2 ≤ (Q_max : ℝ) := by
          have hlt := Nat.lt_floor_add_one ((len : ℝ) / L ^ (A + 50))
          have h4 : (4 : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast hQmax4
          dsimp [Q_max] at h4 ⊢; linarith
        have h2 : L ^ (A + 50) ≤ (len : ℝ) / L ^ (A + 50) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hlen_div_ge
        rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < Q_max by omega)) (Real.rpow_pos_of_pos hL_pos _)]
        linarith
      have hQmax_le_X : (Q_max : ℝ) ≤ (X : ℝ) / L ^ (A + 50) :=
        (Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_right (by exact_mod_cast hlen_le_X) (by positivity))
      have hL6_A50 : 192 * L ^ (6 : ℝ) / L ^ (A + 50) ≤ 2 / L ^ (A + 40) := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _)]
        have h1 : 192 * L ^ (6 : ℝ) * L ^ (A + 40) ≤ L ^ (A + 47) := by
          have hpow_eq : L ^ (A + 47) = (L ^ (6 : ℝ) * L ^ (A + 40)) * L := by
            rw [show A + 47 = (6 : ℝ) + (A + 40) + 1 by ring, Real.rpow_add hL_pos, Real.rpow_add hL_pos, Real.rpow_one]
          rw [hpow_eq]
          have h192 : (192 : ℝ) ≤ L := by linarith
          calc 192 * L ^ (6 : ℝ) * L ^ (A + 40) = (L ^ (6 : ℝ) * L ^ (A + 40)) * 192 := by ring
            _ ≤ (L ^ (6 : ℝ) * L ^ (A + 40)) * L := mul_le_mul_of_nonneg_left h192 (by positivity)
        have h2 := h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : A + 47 ≤ A + 50))
        linarith [Real.rpow_pos_of_pos hL_pos (A + 50)]
      have hpartA : ((Q_max : ℝ) / (len : ℝ) + 1 / (Q_max : ℝ)) * (X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 6 ≤
          2 * ((X : ℝ) / L ^ (A + 40)) := by
        have h1 : ((Q_max : ℝ) / (len : ℝ) + 1 / (Q_max : ℝ)) * (X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 6 ≤
            (3 / L ^ (A + 50)) * (X : ℝ) * (64 * L ^ (6 : ℝ)) := by
          have hsum : (Q_max : ℝ) / (len : ℝ) + 1 / (Q_max : ℝ) ≤ 3 / L ^ (A + 50) := by
            have : 1 / L ^ (A + 50) + 2 / L ^ (A + 50) = 3 / L ^ (A + 50) := by ring
            linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_right hsum hX_pos.le) hlog6 (by positivity) (by positivity)
        have hrew : (3 / L ^ (A + 50)) * (X : ℝ) * (64 * L ^ (6 : ℝ)) =
            (X : ℝ) * (192 * L ^ (6 : ℝ) / L ^ (A + 50)) := by ring
        rw [hrew] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left hL6_A50 hX_pos.le).trans (le_of_eq (by ring)))
      have hpartB : (Q_max : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 6 ≤ (X : ℝ) / L ^ (A + 40) := by
        have h1 := mul_le_mul hQmax_le_X hlog6 (by positivity) (by positivity)
        have hrew : (X : ℝ) / L ^ (A + 50) * (64 * L ^ (6 : ℝ)) =
            (X : ℝ) * (64 * L ^ (6 : ℝ) / L ^ (A + 50)) := by ring
        rw [hrew] at h1
        have h2 : 64 * L ^ (6 : ℝ) / L ^ (A + 50) ≤ 1 / L ^ (A + 40) := by
          have hdiv3 : 64 * L ^ (6 : ℝ) / L ^ (A + 50) = (192 * L ^ (6 : ℝ) / L ^ (A + 50)) / 3 := by ring
          have hpos40 : 0 < 1 / L ^ (A + 40) := by positivity
          have h23 : 2 / L ^ (A + 40) = 2 * (1 / L ^ (A + 40)) := by ring
          linarith
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 hX_pos.le).trans (le_of_eq (by ring)))
      linarith
    have hR2 : ((R_tent + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * L ^ (2 : ℝ) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hRtent_le 2
      rw [show L ^ (2 : ℝ) = L ^ 2 by exact_mod_cast Real.rpow_natCast L 2]
      rw [mul_pow] at this; linarith
    have hCM_le : 45 * C_M ≤ L := by
      have h1 : 45 * C_M ≤ 1000 * (C_M + C_maj + C_sd + 100) * (1 + Real.exp 130) := by
        nlinarith only [hCM, hCmaj, hCsd, Real.exp_pos 130]
      exact h1.trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ML)
    have hCM_L : C_M * (9 * L ^ (2 : ℝ)) * 5 ≤ L ^ (15 : ℝ) := by
      have h2 : 45 * C_M * L ^ (2 : ℝ) ≤ L ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.rpow_add hL_pos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right hCM_le (by positivity)
      have h3 : L ^ (3 : ℝ) ≤ L ^ (15 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    have hsum4 : (X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 4 / Q₀ ^ 2 + (X : ℝ) / Q₁ +
        ((Q_max : ℝ) / (len : ℝ) + 1 / (Q_max : ℝ)) * (X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 6 +
        (Q_max : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 6 ≤ 5 * ((X : ℝ) / L ^ (A + 40)) := by
      linarith [hT1, hT2, hT34]
    have htot := mul_le_mul (mul_le_mul_of_nonneg_left hR2 hCM.le) hsum4 (by positivity) (by positivity)
    have htot2 : C_M * (9 * L ^ (2 : ℝ)) * (5 * ((X : ℝ) / L ^ (A + 40))) =
        (C_M * (9 * L ^ (2 : ℝ)) * 5) * ((X : ℝ) / L ^ (A + 40)) := by ring
    rw [htot2] at htot
    have htot3 := htot.trans (mul_le_mul_of_nonneg_right hCM_L (by positivity))
    have hfin : L ^ (15 : ℝ) * ((X : ℝ) / L ^ (A + 40)) = (X : ℝ) / L ^ (A + 25) := by
      have hdiv : L ^ (A + 40) = L ^ (15 : ℝ) * L ^ (A + 25) := by
        rw [← Real.rpow_add hL_pos]; congr 1; ring
      rw [hdiv]; field_simp [(Real.rpow_pos_of_pos hL_pos _).ne']
    linarith
  -- Markov bound on E_pair sqfree
  have hEpair_card : ∀ sqfree : Bool,
      ((E_pair sqfree).card : ℝ) ≤ 10 * (len : ℝ) / L ^ (A + 15) := by
    intro sqfree
    have hPars := short_interval_parseval (measurableSet_minorArcs X Q₀ Q₁) (minorArcs_periodic X Q₀ Q₁)
      (continuous_S_total M₀ R_tent) (periodic_S_total M₀ R_tent)
      (continuous_S_j X j Y_sm sqfree) (periodic_S_j X j Y_sm sqfree)
      a len (by omega) (by positivity) hMF_bd
    have hL2 := L2_norm_S_j (X := X) (j := j) (Y_sm := Y_sm) (sqfree := sqfree) (by omega) (by linarith)
    have hsum_le : ∑ N ∈ Finset.Icc a (a + len), ‖I_minor sqfree N‖ ^ 2 ≤
        10 * (len : ℝ) * (X : ℝ) ^ 2 / L ^ (A + 25) := by
      have hpi : Real.pi ^ 2 / 2 * 2 ≤ 10 := by
        have hplt := Real.pi_lt_d2; nlinarith only [hplt, Real.pi_pos]
      have h1 := mul_le_mul_of_nonneg_left hL2 (show 0 ≤ (Real.pi ^ 2 / 2) * (len : ℝ) * ((X : ℝ) / L ^ (A + 25)) by positivity)
      have h2 : (Real.pi ^ 2 / 2) * (len : ℝ) * ((X : ℝ) / L ^ (A + 25)) * (2 * (X : ℝ)) =
          (Real.pi ^ 2 / 2 * 2) * ((len : ℝ) * (X : ℝ) ^ 2 / L ^ (A + 25)) := by ring
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_right hpi (show 0 ≤ (len : ℝ) * (X : ℝ) ^ 2 / L ^ (A + 25) by positivity)
      exact (hPars.trans h1).trans (h3.trans (le_of_eq (by ring)))
    have hmarkov : ((E_pair sqfree).card : ℝ) * ((X : ℝ) / L ^ (5 : ℝ)) ^ 2 ≤
        ∑ N ∈ Finset.Icc a (a + len), ‖I_minor sqfree N‖ ^ 2 := by
      calc ((E_pair sqfree).card : ℝ) * ((X : ℝ) / L ^ (5 : ℝ)) ^ 2
          = ∑ _N ∈ E_pair sqfree, ((X : ℝ) / L ^ (5 : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ N ∈ E_pair sqfree, ‖I_minor sqfree N‖ ^ 2 :=
            Finset.sum_le_sum fun N hN => pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hN).2.le 2
        _ ≤ ∑ N ∈ Finset.Icc a (a + len), ‖I_minor sqfree N‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hthresh_pos : 0 < ((X : ℝ) / L ^ (5 : ℝ)) ^ 2 := by positivity
    rw [← le_div_iff₀ hthresh_pos] at hmarkov
    have h1 := hmarkov.trans (div_le_div_of_nonneg_right hsum_le hthresh_pos.le)
    have hsimp : 10 * (len : ℝ) * (X : ℝ) ^ 2 / L ^ (A + 25) / ((X : ℝ) / L ^ (5 : ℝ)) ^ 2 =
        10 * (len : ℝ) / L ^ (A + 15) := by
      have hpow : L ^ (A + 25) = L ^ (A + 15) * (L ^ (5 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast (L ^ (5 : ℝ)) 2, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]
        congr 1; push_cast; ring
      rw [hpow, div_pow]
      field_simp [hX_pos.ne', (Real.rpow_pos_of_pos hL_pos _).ne']
    rwa [hsimp] at h1
  -- Final exceptional set E ⊆ (Icc a (a + len)).filter Even
  let E : Finset ℕ := (E_pair false ∪ E_pair true).filter Even
  have hE_sub : E ⊆ (Finset.Icc a (a + len)).filter Even := by
    intro N hN
    rw [Finset.mem_filter, Finset.mem_union] at hN
    refine Finset.mem_filter.mpr ⟨?_, hN.2⟩
    rcases hN.1 with h | h <;> exact (Finset.mem_filter.mp h).1
  have hE_card : (E.card : ℝ) ≤ (len : ℝ) / L ^ A := by
    have h1 : E.card ≤ (E_pair false).card + (E_pair true).card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_union_le _ _)
    have h2 : (E.card : ℝ) ≤ 20 * (len : ℝ) / L ^ (A + 15) := by
      have hR : (E.card : ℝ) ≤ ((E_pair false).card : ℝ) + ((E_pair true).card : ℝ) := by exact_mod_cast h1
      have h10 : 10 * (len : ℝ) / L ^ (A + 15) + 10 * (len : ℝ) / L ^ (A + 15) = 20 * (len : ℝ) / L ^ (A + 15) := by ring
      linarith [hEpair_card false, hEpair_card true]
    refine h2.trans ?_
    have hpow : L ^ (A + 15) = L ^ A * L ^ (15 : ℝ) := Real.rpow_add hL_pos A 15
    have h20 : (20 : ℝ) ≤ L ^ (15 : ℝ) := by
      have : L ≤ L ^ (15 : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num : (1 : ℝ) ≤ 15)
      linarith
    rw [hpow, show 20 * (len : ℝ) / (L ^ A * L ^ (15 : ℝ)) = ((len : ℝ) / L ^ A) * (20 / L ^ (15 : ℝ)) by ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (Real.rpow_pos_of_pos hL_pos 15)).mpr h20)
  -- Shared smoothSet bound: ((smoothSet (2 * X) Y_sm).card : ℝ) ≤ X / L^20
  have hsmooth_bd : ((smoothSet (2 * X) Y_sm).card : ℝ) ≤ (X : ℝ) / L ^ (20 : ℝ) := by
    have hq := card_smoothSet_quant (2 * X) (by omega) hYsm_ge16
    dsimp only at hq
    have hlogY : Real.log Y_sm = L / (200 * L₂) := by
      dsimp [Y_sm]; rw [Real.log_rpow hX_pos]; ring
    have hlogY_pos : 0 < Real.log Y_sm := by rw [hlogY]; positivity
    have hlogY_le : Real.log Y_sm ≤ L := by
      rw [hlogY]; exact div_le_self hL_pos.le (by linarith)
    have hu_ge : 200 * L₂ ≤ Real.log ((2 * X : ℕ) : ℝ) / Real.log Y_sm := by
      rw [hlogY, le_div_iff₀ (by positivity)]
      have h1 : L ≤ Real.log ((2 * X : ℕ) : ℝ) :=
        Real.log_le_log hX_pos (by exact_mod_cast (show X ≤ 2 * X by omega))
      have h2 : 200 * L₂ * (L / (200 * L₂)) = L := by field_simp [(show 200 * L₂ ≠ 0 by positivity)]
      linarith
    have hexp_u : Real.exp (-(Real.log ((2 * X : ℕ) : ℝ) / Real.log Y_sm) / 2) ≤ L ^ (-(100 : ℝ)) := by
      have h1 : -(Real.log ((2 * X : ℕ) : ℝ) / Real.log Y_sm) / 2 ≤ -(100 : ℝ) * L₂ := by linarith
      have h2 := Real.exp_le_exp.mpr h1
      have h3 : Real.exp (-(100 : ℝ) * L₂) = L ^ (-(100 : ℝ)) := by
        rw [Real.rpow_def_of_pos hL_pos]; congr 1; dsimp [L₂]; ring
      rwa [h3] at h2
    have hlogY48 : (Real.log Y_sm) ^ 48 ≤ L ^ (48 : ℝ) := by
      rw [show L ^ (48 : ℝ) = L ^ 48 by exact_mod_cast Real.rpow_natCast L 48]
      exact pow_le_pow_left₀ hlogY_pos.le hlogY_le 48
    have hexp130_le : 2 * Real.exp 130 ≤ L := by
      have h1 : 2 * Real.exp 130 ≤ 1000 * (C_M + C_maj + C_sd + 100) * (1 + Real.exp 130) := by
        nlinarith only [hCM, hCmaj, hCsd, Real.exp_pos 130]
      exact h1.trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ML)
    refine hq.trans ?_
    have h1 : Real.exp 130 * ((2 * X : ℕ) : ℝ) * Real.exp (-(Real.log ((2 * X : ℕ) : ℝ) / Real.log Y_sm) / 2) *
          (Real.log Y_sm) ^ 48 ≤ (2 * Real.exp 130) * (X : ℝ) * L ^ (-(100 : ℝ)) * L ^ (48 : ℝ) := by
      have ha' : Real.exp 130 * ((2 * X : ℕ) : ℝ) = (2 * Real.exp 130) * (X : ℝ) := by push_cast; ring
      rw [ha']
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_u (by positivity)) hlogY48 (by positivity) (by positivity)
    have h2 : (2 * Real.exp 130) * (X : ℝ) * L ^ (-(100 : ℝ)) * L ^ (48 : ℝ) ≤ (X : ℝ) * L ^ (-(51 : ℝ)) := by
      have h3 : (2 * Real.exp 130) * L ^ (-(100 : ℝ)) * L ^ (48 : ℝ) ≤ L ^ (1 : ℝ) * L ^ (-(100 : ℝ)) * L ^ (48 : ℝ) := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp130_le (by positivity)) (by positivity)
      have h4 : L ^ (1 : ℝ) * L ^ (-(100 : ℝ)) * L ^ (48 : ℝ) = L ^ (-(51 : ℝ)) := by
        rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 1; ring
      rw [h4] at h3
      calc (2 * Real.exp 130) * (X : ℝ) * L ^ (-(100 : ℝ)) * L ^ (48 : ℝ)
          = (X : ℝ) * ((2 * Real.exp 130) * L ^ (-(100 : ℝ)) * L ^ (48 : ℝ)) := by ring
        _ ≤ (X : ℝ) * L ^ (-(51 : ℝ)) := mul_le_mul_of_nonneg_left h3 hX_pos.le
    have h3 : (X : ℝ) * L ^ (-(51 : ℝ)) ≤ (X : ℝ) / L ^ (20 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hL_pos.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) hX_pos.le
    exact h1.trans (h2.trans h3)
  refine ⟨E, hE_sub, hE_card, ?_⟩
  intro N hN_mem hEvN hN_notE
  have hXN : X ≤ N := le_trans ha (Finset.mem_Icc.mp hN_mem).1
  have hN2X : N ≤ 2 * X := le_trans (Finset.mem_Icc.mp hN_mem).2 hlen_hi
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_ge : L ≤ Real.log (N : ℝ) := Real.log_le_log hX_pos (by exact_mod_cast hXN)
  have hlogN_le_2L : Real.log (N : ℝ) ≤ 2 * L := by
    have h1 : Real.log (N : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log hN_pos (by exact_mod_cast hN2X)
    rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hL2N_ge : L₂ ≤ Real.log (Real.log (N : ℝ)) := Real.log_le_log hL_pos hlogN_ge
  have hL2N_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hIminor_bd : ∀ sqfree : Bool, ‖I_minor sqfree N‖ ≤ (X : ℝ) / L ^ (5 : ℝ) := by
    intro sqfree
    by_contra hgt; push Not at hgt
    have hmem_pair : N ∈ E_pair sqfree := Finset.mem_filter.mpr ⟨hN_mem, hgt⟩
    have hmem_u : N ∈ E_pair false ∪ E_pair true := by
      cases sqfree
      · exact Finset.mem_union_left _ hmem_pair
      · exact Finset.mem_union_right _ hmem_pair
    exact hN_notE (Finset.mem_filter.mpr ⟨hmem_u, hEvN⟩)
  -- Uniform sN, m, ξ, H j N bounds (NO E_ω!)
  have hsN_nn : 0 ≤ sN N := Finset.sum_nonneg fun _ _ => by positivity
  have hsN_le_c : sN N ≤ c_small * Real.log (Real.log (N : ℝ)) := by
    have h1 := sN_le_mertens_log3 hX1000 (by linarith) (by omega) hN2X
    have h2 : sN N ≤ c_small * L₂ := h1.trans hsN_csmall
    exact h2.trans (mul_le_mul_of_nonneg_left hL2N_ge hc_small_pos.le)
  let m : ℝ := Real.log (Real.log (N : ℝ)) - sN N
  let ξ : ℝ := (r' : ℝ) / m
  let pref : ℝ := Sstar N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 * m ^ r' / (Nat.factorial r' : ℝ)
  have hm_ge_half : Real.log (Real.log (N : ℝ)) / 2 ≤ m := by
    have hc14 : c_small ≤ 1 / 4 := min_le_left _ _
    dsimp [m]; nlinarith only [hc14, hsN_le_c, hL2N_pos]
  have hm_pos : 0 < m := by linarith
  have hm_le : m ≤ Real.log (Real.log (N : ℝ)) := by dsimp [m]; linarith
  have hξ_nn : 0 ≤ ξ := div_nonneg (Nat.cast_nonneg _) hm_pos.le
  have hξ_le_ratio : ξ ≤ 2 * (r' : ℝ) / L₂ := by
    dsimp [ξ]
    calc (r' : ℝ) / m ≤ (r' : ℝ) / (Real.log (Real.log (N : ℝ)) / 2) :=
          div_le_div_of_nonneg_left hr'_R_pos.le (by positivity) hm_ge_half
      _ = 2 * (r' : ℝ) / Real.log (Real.log (N : ℝ)) := by ring
      _ ≤ 2 * (r' : ℝ) / L₂ := div_le_div_of_nonneg_left (by positivity) hL2_pos hL2N_ge
  have hξ_lt_δΓ : ξ < δ_Γ := by
    have h1 : 4 * (r' : ℝ) / δ_Γ ≤ L₂ :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL2_ML2
    have h2 : 2 * (r' : ℝ) / L₂ ≤ δ_Γ / 2 := by
      rw [div_le_iff₀ hL2_pos]
      have := (div_le_iff₀ hδΓ_pos).mp h1
      linarith
    linarith
  have hξ_le_η : ξ ≤ η / 50 := by
    have h1 : 100 * ((r' : ℝ) + 1) / η ≤ L₂ :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL2_ML2
    have h2 : 2 * (r' : ℝ) / L₂ ≤ η / 50 := by
      rw [div_le_iff₀ hL2_pos]
      have h1' := (div_le_iff₀ hη_pos).mp h1
      nlinarith only [h1', hη_pos, hr'_R_pos]
    exact hξ_le_ratio.trans h2
  have hξ_le_14 : ξ ≤ 1 / 4 := by linarith
  have hSstar_eq : S N = Sstar N := rfl
  have hH_ge : (X : ℝ) / L ^ (2 : ℝ) ≤ H j N := by
    have hfact_le : 4 * ((Nat.factorial r' : ℕ) : ℝ) ≤ L₂ :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2_ML2
    have hpow_ge : 4 * ((Nat.factorial r' : ℕ) : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ r' := by
      have h1 : Real.log (Real.log (N : ℝ)) ≤ (Real.log (Real.log (N : ℝ))) ^ r' := by
        simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log (Real.log (N : ℝ))) hr'_pos
      linarith
    have hS1 : (1 : ℝ) ≤ Sstar N := Sstar_ge_one N
    have hlogN2 : (Real.log (N : ℝ)) ^ 2 ≤ 4 * L ^ (2 : ℝ) := by
      rw [show L ^ (2 : ℝ) = L ^ 2 by exact_mod_cast Real.rpow_natCast L 2]
      nlinarith only [hlogN_pos, hlogN_le_2L]
    dsimp [H]; rw [hSstar_eq]
    have hnum : (X : ℝ) * (4 * ((Nat.factorial r' : ℕ) : ℝ)) ≤
        Sstar N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r' := by
      have hXN_R : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXN
      have hSN_ge : (X : ℝ) ≤ Sstar N * (N : ℝ) := by nlinarith only [hS1, hXN_R, hX_pos]
      exact mul_le_mul hSN_ge hpow_ge (by positivity) (by positivity)
    have hden : ((Nat.factorial r' : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
        (4 * ((Nat.factorial r' : ℕ) : ℝ)) * L ^ (2 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogN2 (show (0 : ℝ) ≤ ((Nat.factorial r' : ℕ) : ℝ) by positivity)
      linarith
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
    have hcancel : (X : ℝ) * (4 * ((Nat.factorial r' : ℕ) : ℝ)) /
        ((4 * ((Nat.factorial r' : ℕ) : ℝ)) * L ^ (2 : ℝ)) = (X : ℝ) / L ^ (2 : ℝ) := by
      field_simp [(show ((Nat.factorial r' : ℕ) : ℝ) ≠ 0 by positivity), (Real.rpow_pos_of_pos hL_pos 2).ne']
    rwa [hcancel] at hdiv
  have hH_pos : 0 < H j N := lt_of_lt_of_le (by positivity) hH_ge
  have hpref_le_H : pref ≤ H j N := by
    dsimp [pref, H]; rw [hSstar_eq]
    have hpow : m ^ r' ≤ (Real.log (Real.log (N : ℝ))) ^ r' := pow_le_pow_left₀ hm_pos.le hm_le r'
    have hrew1 : Sstar N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 * m ^ r' / (Nat.factorial r' : ℝ) =
        Sstar N * (N : ℝ) * m ^ r' / (((Nat.factorial r' : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 2) := by ring
    rw [hrew1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (mul_nonneg (Sstar_pos N).le hN_pos.le)) (by positivity)
  have hX_L5_le_H : (X : ℝ) / L ^ (5 : ℝ) ≤ (ε / 100) * H j N := by
    have h1 : 100 / ε ≤ L ^ (3 : ℝ) := by
      have hεL : (1000 / ε) ^ 2 ≤ L :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ML
      have hε_sq : 1000 / ε ≤ Real.sqrt L := Real.le_sqrt_of_sq_le hεL
      have hsq_le : Real.sqrt L ≤ L := by linarith
      have hL3 : L ≤ L ^ (3 : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num : (1 : ℝ) ≤ 3)
      have h100 : 100 / ε ≤ 1000 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
      linarith
    have h2 : (X : ℝ) / L ^ (5 : ℝ) = ((X : ℝ) / L ^ (2 : ℝ)) / L ^ (3 : ℝ) := by
      rw [div_div, ← Real.rpow_add hL_pos]; norm_num
    rw [h2]
    calc ((X : ℝ) / L ^ (2 : ℝ)) / L ^ (3 : ℝ) ≤ H j N / L ^ (3 : ℝ) :=
          div_le_div_of_nonneg_right hH_ge (by positivity)
      _ ≤ H j N / (100 / ε) := div_le_div_of_nonneg_left hH_pos.le (by positivity) h1
      _ = (ε / 100) * H j N := by field_simp [hε.ne']
  -- Pointwise major-arc error bound ≤ X / L^5 (ZERO E_ω!)
  have hMaj_bd : ∀ sqfree : Bool,
      ‖(∫ θ in (0 : ℝ)..1,
          if θ ∈ majorArcs X Q₀ Q₁ then
            S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ)
          else 0) -
        ((Sstar N * ∑ k ∈ (M_good X Y_sm j sqfree).filter (fun k => k < N), rfun N k : ℝ) : ℂ)‖ ≤
      (X : ℝ) / L ^ (5 : ℝ) := by
    intro sqfree
    have hM := hMaj X M₀ R_tent j N Y_sm Q₀ Q₁ sqfree hX1000 hM₀_ge500 hRcov hRmax (by omega) hXN hN2X h4M₀_le_X
      (by linarith) hYsm_le_X hQ₀_ge1 hQ₁_ge1 hdisj
    refine hM.trans ?_
    have hCmaj_le : 10 * C_maj ≤ L := by
      have h1 : 10 * C_maj ≤ 1000 * (C_M + C_maj + C_sd + 100) * (1 + Real.exp 130) := by
        nlinarith only [hCM, hCmaj, hCsd, Real.exp_pos 130]
      exact h1.trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ML)
    have hlog8QX : Real.log (8 * Q₀ * (X : ℝ) + 2) ≤ 2 * L := by
      have hle : 8 * Q₀ * (X : ℝ) + 2 ≤ (X : ℝ) ^ 2 := by
        have h1 : 10 * Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
          have h100 : (100 : ℝ) ≤ (X : ℝ) := by linarith
          nlinarith only [h100, Real.sq_sqrt hX_pos.le, Real.sqrt_nonneg (X : ℝ)]
        have h2 : Q₀ ≤ Real.sqrt (X : ℝ) := hQ₀_le_x14.trans hx14_le_sqrt
        nlinarith only [h1, h2, hX1000R, Real.sqrt_nonneg (X : ℝ)]
      have h2 := Real.log_le_log (by positivity) hle
      rw [Real.log_pow] at h2; push_cast at h2; exact h2
    have hlog4QX : Real.log (4 * Q₀ * (X : ℝ) + 2) ≤ 2 * L :=
      (Real.log_le_log (by positivity) (by nlinarith only [hQ₀_ge1, hX_pos])).trans hlog8QX
    have hlog4X2 : Real.log (4 * (X : ℝ) ^ 2 + 2) ≤ 3 * L := by
      have h1 : 4 * (X : ℝ) ^ 2 + 2 ≤ (X : ℝ) ^ 3 := by nlinarith only [hX1000R]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2; push_cast at h2; exact h2
    have hlog2X_le : 1 + Real.log (2 * (X : ℝ)) ≤ 3 * L := by
      have h1 : Real.log (2 * (X : ℝ)) ≤ L + 1 := by
        rw [Real.log_mul (by norm_num) hX_pos.ne']
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith
    -- Term 1: (R_tent + 1) * Q₀^3 * Q₁^2 * √X * (log(8 Q₀ X + 2))^2 ≤ X / L^7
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
      have hprod1 : ((R_tent + 1 : ℕ) : ℝ) * (Q₀ ^ 3 * Q₁ ^ 2) * Real.sqrt (X : ℝ) *
            (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 ≤
          (3 * L) * (X : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (X : ℝ) * (4 * L ^ 2) := by
        have ha1 := mul_le_mul hRtent_le hQ03Q12_le_x14 (by positivity) (by positivity)
        have ha2 := mul_le_mul_of_nonneg_right ha1 (Real.sqrt_nonneg (X : ℝ))
        exact mul_le_mul ha2 hlg2 (by positivity) (by positivity)
      have hX_eq : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        norm_num
      calc ((R_tent + 1 : ℕ) : ℝ) * Q₀ ^ 3 * Q₁ ^ 2 * Real.sqrt (X : ℝ) *
              (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 * L ^ (7 : ℝ)
          = (((R_tent + 1 : ℕ) : ℝ) * (Q₀ ^ 3 * Q₁ ^ 2) * Real.sqrt (X : ℝ) *
              (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2) * L ^ (7 : ℝ) := by ring
        _ ≤ ((3 * L) * (X : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (X : ℝ) * (4 * L ^ 2)) * L ^ (7 : ℝ) :=
            mul_le_mul_of_nonneg_right hprod1 (by positivity)
        _ = (12 * L ^ 3 * L ^ (7 : ℝ)) * (X : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (X : ℝ) := by ring
        _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (X : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12L (by positivity)) (Real.sqrt_nonneg _)
        _ = (X : ℝ) := hX_eq
    -- Term 2: Q₀^3 * Q₁^2 * (X / √Y_sm) * (log(4 Q₀ X + 2))^2 ≤ X / L^7
    have hT2 : Q₀ ^ 3 * Q₁ ^ 2 * ((X : ℝ) / Real.sqrt Y_sm) *
          (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2 ≤ (X : ℝ) / L ^ (7 : ℝ) := by
      have hlg2 : (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2 ≤ 4 * L ^ (2 : ℝ) := by
        have hp := pow_le_pow_left₀ (Real.log_nonneg (by nlinarith only [hQ₀_ge1, hX_pos])) hlog4QX 2
        rw [show L ^ (2 : ℝ) = L ^ 2 by exact_mod_cast Real.rpow_natCast L 2]; linarith
      have hrat : Q₀ ^ 3 * Q₁ ^ 2 / Real.sqrt Y_sm ≤ 1 / L ^ (100 : ℝ) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (Real.rpow_pos_of_pos hL_pos 100), one_mul]
        exact hQ3Q2L_le_sqY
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
        _ ≤ (X : ℝ) * (1 / L ^ (100 : ℝ)) * (4 * L ^ (2 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrat hX_pos.le) hlg2 (by positivity) (by positivity)
        _ = (X : ℝ) * (4 * L ^ (2 : ℝ) / L ^ (100 : ℝ)) := by ring
        _ ≤ (X : ℝ) * (1 / L ^ (7 : ℝ)) := mul_le_mul_of_nonneg_left h4L hX_pos.le
        _ = (X : ℝ) / L ^ (7 : ℝ) := by ring
    -- Term 3: (R_tent + 1) * Q₀ * X * (1 + log(2 X))^2 / √Q₁ ≤ X / L^7
    have hT3 : ((R_tent + 1 : ℕ) : ℝ) * Q₀ * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁ ≤
          (X : ℝ) / L ^ (7 : ℝ) := by
      have hsqQ1 : Real.sqrt Q₁ = Q₀ ^ 2 := by
        dsimp [Q₀, Q₁]
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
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
        have := pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (X : ℝ) by linarith)]) hlog2X_le 2
        linarith
      calc ((R_tent + 1 : ℕ) : ℝ) * Q₀ * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁
          = (X : ℝ) * (Q₀ / Real.sqrt Q₁) * (((R_tent + 1 : ℕ) : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2) := by ring
        _ ≤ (X : ℝ) * (1 / L ^ (100 : ℝ)) * ((3 * L) * (9 * L ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hinvQ0 hX_pos.le)
              (mul_le_mul hRtent_le hlg2 (by positivity) (by positivity)) (by positivity) (by positivity)
        _ = (X : ℝ) * (27 * L ^ (3 : ℝ) / L ^ (100 : ℝ)) := by
            rw [show L ^ (3 : ℝ) = L ^ 3 by exact_mod_cast Real.rpow_natCast L 3]; ring
        _ ≤ (X : ℝ) * (1 / L ^ (7 : ℝ)) := mul_le_mul_of_nonneg_left h27 hX_pos.le
        _ = (X : ℝ) / L ^ (7 : ℝ) := by ring
    -- Term 4 (SingularTail!): X * Q₀^(-1/2) * (log(2 X / Y_sm + 2))^100 * exp(24 √(log(N + 2))) ≤ X / L^7
    have hT4 : (X : ℝ) * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 *
          Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2))) ≤ (X : ℝ) / L ^ (7 : ℝ) := by
      have hQ0_half : Q₀ ^ (-(1 / 2 : ℝ)) = Real.exp (-50 * Real.sqrt L) := by
        dsimp [Q₀]; rw [← Real.exp_mul]; congr 1; ring
      have hlogN2 : Real.log ((N : ℝ) + 2) ≤ 2 * L := by
        have h1 : (N : ℝ) + 2 ≤ (X : ℝ) ^ 2 := by
          have hN2X' : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN2X
          nlinarith only [hN2X', hX1000R]
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2; push_cast at h2; exact h2
      have hsq24 : 24 * Real.sqrt (Real.log ((N : ℝ) + 2)) ≤ 35 * Real.sqrt L := by
        have h1 : Real.sqrt (Real.log ((N : ℝ) + 2)) ≤ Real.sqrt (2 * L) := Real.sqrt_le_sqrt hlogN2
        rw [Real.sqrt_mul (by norm_num)] at h1
        have hsq2 : 24 * Real.sqrt 2 ≤ 35 := by
          have hsq : (24 * Real.sqrt 2) ^ 2 ≤ 35 ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith only [hsq, Real.sqrt_nonneg 2]
        nlinarith only [h1, hsq2, Real.sqrt_nonneg L]
      have hexp_comb : Q₀ ^ (-(1 / 2 : ℝ)) * Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2))) ≤
          1 / L ^ (120 : ℝ) := by
        rw [hQ0_half, ← Real.exp_add]
        have h1 : -50 * Real.sqrt L + 24 * Real.sqrt (Real.log ((N : ℝ) + 2)) ≤ -10 * Real.sqrt L := by linarith
        have h2 : Real.exp (-10 * Real.sqrt L) = 1 / Real.exp (10 * Real.sqrt L) := by
          rw [show -10 * Real.sqrt L = -(10 * Real.sqrt L) by ring, Real.exp_neg, one_div]
        have h3 : L ^ (120 : ℝ) ≤ Real.exp (10 * Real.sqrt L) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : (120 : ℝ) ≤ A + 120)).trans hLA120_le_exp10
        exact (Real.exp_le_exp.mpr h1).trans (h2 ▸ one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL_pos 120) h3)
      have hlog100 : (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 ≤ L ^ (105 : ℝ) := by
        have h1 : 2 * (X : ℝ) / Y_sm + 2 ≤ (X : ℝ) ^ 2 := by
          have hleY : 2 * (X : ℝ) / Y_sm ≤ 2 * (X : ℝ) := div_le_self (by positivity) (by linarith)
          nlinarith only [hleY, hX1000R]
        have h2 : Real.log (2 * (X : ℝ) / Y_sm + 2) ≤ 2 * L := by
          have := Real.log_le_log (by positivity) h1
          rw [Real.log_pow] at this; push_cast at this; exact this
        have h3 : (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 ≤ (2 * L) ^ 100 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith [show 0 ≤ 2 * (X : ℝ) / Y_sm by positivity])) h2 100
        have h2100 : (2 : ℝ) ^ 100 ≤ L ^ 5 := by
          have h1' : (2 : ℝ) ^ 100 ≤ (100000000 : ℝ) ^ 5 := by norm_num
          exact h1'.trans (pow_le_pow_left₀ (by norm_num) hL_ge_1e8 5)
        rw [mul_pow] at h3
        rw [show L ^ (105 : ℝ) = L ^ 5 * L ^ 100 by
          rw [show (105 : ℝ) = (5 : ℝ) + (100 : ℝ) by norm_num, Real.rpow_add hL_pos]
          simp [Real.rpow_natCast]]
        exact h3.trans (mul_le_mul_of_nonneg_right h2100 (by positivity))
      have hdiv : L ^ (105 : ℝ) / L ^ (120 : ℝ) ≤ 1 / L ^ (7 : ℝ) := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _), one_mul,
            ← Real.rpow_add hL_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc (X : ℝ) * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 *
              Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2)))
          = (X : ℝ) * (Q₀ ^ (-(1 / 2 : ℝ)) * Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2)))) *
              (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 := by ring
        _ ≤ (X : ℝ) * (1 / L ^ (120 : ℝ)) * L ^ (105 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_comb hX_pos.le) hlog100 (by positivity) (by positivity)
        _ = (X : ℝ) * (L ^ (105 : ℝ) / L ^ (120 : ℝ)) := by ring
        _ ≤ (X : ℝ) * (1 / L ^ (7 : ℝ)) := mul_le_mul_of_nonneg_left hdiv hX_pos.le
        _ = (X : ℝ) / L ^ (7 : ℝ) := by ring
    -- Term 5: (log(4 X^2 + 2))^4 * (...) ≤ X / L^7
    have hT5 : (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 *
          ((M₀ : ℝ) * (1 + Real.log (2 * (X : ℝ))) +
           ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * (X : ℝ) + 2)) ^ 2 +
           (X : ℝ) / (Y_sm - 2) +
           (N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm)) ≤ (X : ℝ) / L ^ (7 : ℝ) := by
      have hlg4 : (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 ≤ 81 * L ^ 4 := by
        have := pow_le_pow_left₀ (Real.log_nonneg (by nlinarith only [hX_pos])) hlog4X2 4; linarith
      have hinvY : (X : ℝ) / Real.sqrt Y_sm ≤ (X : ℝ) / L ^ (100 : ℝ) :=
        div_le_div_of_nonneg_left hX_pos.le (Real.rpow_pos_of_pos hL_pos 100) hL100_le_sqY
      have h5a : (M₀ : ℝ) * (1 + Real.log (2 * (X : ℝ))) ≤ (X : ℝ) / L ^ (15 : ℝ) := by
        have h1 := mul_le_mul hM₀_le_real hlog2X_le
          (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (X : ℝ) by linarith)]) (by positivity)
        refine h1.trans ?_
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _)]
        have h2 : 3 * L * L ^ (15 : ℝ) ≤ L ^ (20 : ℝ) := by
          have h3 : 3 * L * L ^ (15 : ℝ) ≤ L ^ (17 : ℝ) := by
            rw [show (17 : ℝ) = (1 : ℝ) + (15 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_add hL_pos, Real.rpow_one]
            have h3L : (3 : ℝ) ≤ L := by linarith
            calc 3 * L * L ^ (15 : ℝ) = (L * L ^ (15 : ℝ)) * 3 := by ring
              _ ≤ (L * L ^ (15 : ℝ)) * L := mul_le_mul_of_nonneg_left h3L (by positivity)
          exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        calc (X : ℝ) * (3 * L) * L ^ (15 : ℝ) = (X : ℝ) * (3 * L * L ^ (15 : ℝ)) := by ring
          _ ≤ (X : ℝ) * L ^ (20 : ℝ) := mul_le_mul_of_nonneg_left h2 hX_pos.le
      have h5b : ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * (X : ℝ) + 2)) ^ 2 ≤ (X : ℝ) / L ^ (15 : ℝ) := by
        have hlg : Real.log (4 * (X : ℝ) + 2) ≤ 2 * L :=
          (Real.log_le_log (by positivity) (by nlinarith only [hQ₀_ge1, hX_pos])).trans hlog8QX
        have hlg2 : (Real.log (4 * (X : ℝ) + 2)) ^ 2 ≤ 4 * L ^ 2 := by
          have := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlg 2; linarith
        refine (mul_le_mul hinvY hlg2 (by positivity) (by positivity)).trans ?_
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _)]
        have h2 : 4 * L ^ 2 * L ^ (15 : ℝ) ≤ L ^ (100 : ℝ) := by
          have h3 : 4 * L ^ 2 * L ^ (15 : ℝ) ≤ L ^ (18 : ℝ) := by
            rw [show (18 : ℝ) = (2 : ℝ) + (15 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_add hL_pos,
                Real.rpow_one, show L ^ (2 : ℝ) = L ^ 2 by exact_mod_cast Real.rpow_natCast L 2]
            have h4L : (4 : ℝ) ≤ L := by linarith
            calc 4 * L ^ 2 * L ^ (15 : ℝ) = (L ^ 2 * L ^ (15 : ℝ)) * 4 := by ring
              _ ≤ (L ^ 2 * L ^ (15 : ℝ)) * L := mul_le_mul_of_nonneg_left h4L (by positivity)
          exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        calc (X : ℝ) * (4 * L ^ 2) * L ^ (15 : ℝ) = (X : ℝ) * (4 * L ^ 2 * L ^ (15 : ℝ)) := by ring
          _ ≤ (X : ℝ) * L ^ (100 : ℝ) := mul_le_mul_of_nonneg_left h2 hX_pos.le
      have h5c : (X : ℝ) / (Y_sm - 2) ≤ (X : ℝ) / L ^ (15 : ℝ) := by
        have h1 : (X : ℝ) / (Y_sm - 2) ≤ 2 * ((X : ℝ) / Real.sqrt Y_sm) := by
          calc (X : ℝ) / (Y_sm - 2) ≤ (X : ℝ) / (Y_sm / 2) := div_le_div_of_nonneg_left hX_pos.le (by linarith) (by linarith)
            _ = 2 * ((X : ℝ) / Y_sm) := by ring
            _ ≤ 2 * ((X : ℝ) / Real.sqrt Y_sm) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hX_pos.le (Real.sqrt_pos.mpr (by linarith)) hYsm_ge_sq) (by norm_num)
        refine (h1.trans (mul_le_mul_of_nonneg_left hinvY (by norm_num))).trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _)]
        have h2 : 2 * L ^ (15 : ℝ) ≤ L ^ (100 : ℝ) := by
          have h3 : 2 * L ^ (15 : ℝ) ≤ L ^ (16 : ℝ) := by
            rw [show (16 : ℝ) = (15 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_one]
            have h2L : (2 : ℝ) ≤ L := by linarith
            calc 2 * L ^ (15 : ℝ) = L ^ (15 : ℝ) * 2 := by ring
              _ ≤ L ^ (15 : ℝ) * L := mul_le_mul_of_nonneg_left h2L (by positivity)
          exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        calc 2 * (X : ℝ) * L ^ (15 : ℝ) = (X : ℝ) * (2 * L ^ (15 : ℝ)) := by ring
          _ ≤ (X : ℝ) * L ^ (100 : ℝ) := mul_le_mul_of_nonneg_left h2 hX_pos.le
      have h5d : (N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm) ≤ (X : ℝ) / L ^ (15 : ℝ) := by
        have hω : (N.primeFactors.card : ℝ) ≤ 4 * L := (omega_le_two_log (by omega)).trans (by linarith)
        have h1 : (N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm) ≤ (4 * L) * ((X : ℝ) / Real.sqrt Y_sm) :=
          mul_le_mul hω (div_le_div_of_nonneg_left hX_pos.le (Real.sqrt_pos.mpr (by linarith)) hYsm_ge_sq) (by positivity) (by positivity)
        refine (h1.trans (mul_le_mul_of_nonneg_left hinvY (by positivity))).trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _)]
        have h2 : 4 * L * L ^ (15 : ℝ) ≤ L ^ (100 : ℝ) := by
          have h3 : 4 * L * L ^ (15 : ℝ) ≤ L ^ (17 : ℝ) := by
            rw [show (17 : ℝ) = (1 : ℝ) + (15 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_add hL_pos, Real.rpow_one]
            have h4L : (4 : ℝ) ≤ L := by linarith
            calc 4 * L * L ^ (15 : ℝ) = (L * L ^ (15 : ℝ)) * 4 := by ring
              _ ≤ (L * L ^ (15 : ℝ)) * L := mul_le_mul_of_nonneg_left h4L (by positivity)
          exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        calc 4 * L * (X : ℝ) * L ^ (15 : ℝ) = (X : ℝ) * (4 * L * L ^ (15 : ℝ)) := by ring
          _ ≤ (X : ℝ) * L ^ (100 : ℝ) := mul_le_mul_of_nonneg_left h2 hX_pos.le
      have hinner : (M₀ : ℝ) * (1 + Real.log (2 * (X : ℝ))) +
            (X : ℝ) / Real.sqrt Y_sm * (Real.log (4 * (X : ℝ) + 2)) ^ 2 +
            (X : ℝ) / (Y_sm - 2) +
            ((N.primeFactors.card : ℕ) : ℝ) * ((X : ℝ) / Y_sm) ≤ 4 * ((X : ℝ) / L ^ (15 : ℝ)) := by
        linarith only [h5a, h5b, h5c, h5d]
      have hY2_pos : 0 < Y_sm - 2 := by linarith
      have hY_pos : 0 < Y_sm := by linarith
      have hlog2X_nn : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith)
      calc _ ≤ (81 * L ^ 4) * (4 * ((X : ℝ) / L ^ (15 : ℝ))) :=
            mul_le_mul hlg4 hinner (by positivity) (by positivity)
        _ = (X : ℝ) * (324 * L ^ 4 / L ^ (15 : ℝ)) := by ring
        _ ≤ (X : ℝ) * (1 / L ^ (7 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hX_pos.le
            rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _), one_mul]
            have h1 : 324 * L ^ 4 * L ^ (7 : ℝ) ≤ L ^ (12 : ℝ) := by
              rw [show (12 : ℝ) = (4 : ℝ) + (7 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_add hL_pos,
                  Real.rpow_one, show L ^ (4 : ℝ) = L ^ 4 by exact_mod_cast Real.rpow_natCast L 4]
              have h324 : (324 : ℝ) ≤ L := by linarith
              calc 324 * L ^ 4 * L ^ (7 : ℝ) = (L ^ 4 * L ^ (7 : ℝ)) * 324 := by ring
                _ ≤ (L ^ 4 * L ^ (7 : ℝ)) * L := mul_le_mul_of_nonneg_left h324 (by positivity)
            exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        _ = (X : ℝ) / L ^ (7 : ℝ) := by ring
    have hsum5 : ((R_tent + 1 : ℕ) : ℝ) * Q₀ ^ 3 * Q₁ ^ 2 * Real.sqrt (X : ℝ) * (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 +
          Q₀ ^ 3 * Q₁ ^ 2 * ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2 +
          ((R_tent + 1 : ℕ) : ℝ) * Q₀ * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁ +
          (X : ℝ) * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 *
            Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2))) +
          (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 *
            ((M₀ : ℝ) * (1 + Real.log (2 * (X : ℝ))) + (X : ℝ) / Real.sqrt Y_sm * (Real.log (4 * (X : ℝ) + 2)) ^ 2 +
              (X : ℝ) / (Y_sm - 2) + ((N.primeFactors.card : ℕ) : ℝ) * ((X : ℝ) / Y_sm)) ≤
        5 * ((X : ℝ) / L ^ (7 : ℝ)) := by linarith only [hT1, hT2, hT3, hT4, hT5]
    calc C_maj * _ ≤ C_maj * (5 * ((X : ℝ) / L ^ (7 : ℝ))) := mul_le_mul_of_nonneg_left hsum5 hCmaj.le
      _ = (5 * C_maj) * ((X : ℝ) / L ^ (7 : ℝ)) := by ring
      _ ≤ L * ((X : ℝ) / L ^ (7 : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (X : ℝ) / L ^ (6 : ℝ) := by
          rw [show (7 : ℝ) = (6 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hL_pos 6).ne', hL_pos.ne']
      _ ≤ (X : ℝ) / L ^ (5 : ℝ) :=
          div_le_div_of_nonneg_left hX_pos.le (Real.rpow_pos_of_pos hL_pos 5)
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  -- Shared transfer: given G_val close to 1 and SD asymptotic, prove |pi_target - H j N| ≤ ε * H j N
  have htransfer : ∀ (sqfree : Bool) (G_val : ℝ),
      |G_val - 1| ≤ η →
      let S_sd : ℝ := ∑ n ∈ Finset.Icc 1 N,
        if ArithmeticFunction.cardFactors n = j then
          (if sqfree = true then (if Squarefree n then 1 else 0) else 1) * rfun N n
        else 0
      |S_sd - ((N : ℝ) / Real.log (N : ℝ) * m ^ r' / (Nat.factorial r' : ℝ)) *
          (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ))| ≤
        C_sd * ((N : ℝ) / Real.log (N : ℝ) * m ^ r' / (Nat.factorial r' : ℝ)) * ((r' : ℝ) + 1) / m ^ 2 →
      |((if sqfree = true then piJb j N else piJ j N : ℕ) : ℝ) - H j N| ≤ ε * H j N := by
    intro sqfree G_val hG_near S_sd hSD_bd
    let F_j : ℝ := ∑ k ∈ (M_good X Y_sm j sqfree).filter (fun k => k < N),
      phiTotal M₀ R_tent (N - k) * ArithmeticFunction.vonMangoldt (N - k)
    let M_sum : ℝ := Sstar N * ∑ k ∈ (M_good X Y_sm j sqfree).filter (fun k => k < N), rfun N k
    -- Step A: |F_j - M_sum| ≤ 2 * (X / L^5)
    have hF_vs_M : |F_j - M_sum| ≤ 2 * ((X : ℝ) / L ^ (5 : ℝ)) := by
      have hcov4 : 2 * X ≤ 4 * (2 ^ R_tent * M₀) := by
        have h1 : 2 ^ (R_tent + 1) * M₀ = 2 * (2 ^ R_tent * M₀) := by rw [pow_succ]; ring
        omega
      have hF_eq : (F_j : ℂ) = ∫ θ in (0 : ℝ)..1,
          S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ) := by
        rw [fourier_coeff_S_total_mul_S_j (by omega) (by linarith) hN2X hcov4]
        dsimp [F_j]; push_cast; rfl
      have hcF : Continuous (fun θ : ℝ => S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ)) :=
        ((continuous_S_total M₀ R_tent).mul (continuous_S_j X j Y_sm sqfree)).mul (continuous_ee_mul (-(N : ℝ)))
      have hsplit : (∫ θ in (0 : ℝ)..1, S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ)) =
          (∫ θ in (0 : ℝ)..1, if θ ∈ majorArcs X Q₀ Q₁ then
              S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ) else 0) +
          I_minor sqfree N := by
        have hint_maj : IntervalIntegrable (fun θ => if θ ∈ majorArcs X Q₀ Q₁ then
            S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ) else 0) volume 0 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
          have h1 := ((hcF.intervalIntegrable (μ := volume) 0 1).1).indicator (measurableSet_majorArcs X Q₀ Q₁)
          exact h1.congr (Filter.Eventually.of_forall fun θ => by simp [Set.indicator])
        have hint_min : IntervalIntegrable (fun θ => if θ ∈ minorArcs X Q₀ Q₁ then
            S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ) else 0) volume 0 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
          have h1 := ((hcF.intervalIntegrable (μ := volume) 0 1).1).indicator (measurableSet_minorArcs X Q₀ Q₁)
          exact h1.congr (Filter.Eventually.of_forall fun θ => by simp [Set.indicator])
        dsimp [I_minor]
        rw [← intervalIntegral.integral_add hint_maj hint_min]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        by_cases hm : θ ∈ majorArcs X Q₀ Q₁
        · have hnm : θ ∉ minorArcs X Q₀ Q₁ := fun h => h hm
          rw [if_pos hm, if_neg hnm, add_zero]
        · have hmin : θ ∈ minorArcs X Q₀ Q₁ := hm
          rw [if_neg hm, if_pos hmin, zero_add]
      have hnorm : |(F_j : ℝ) - M_sum| = ‖(F_j : ℂ) - (M_sum : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm, hF_eq, hsplit]
      have hrew : (∫ θ in (0 : ℝ)..1, if θ ∈ majorArcs X Q₀ Q₁ then
            S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ) else 0) +
            I_minor sqfree N - (M_sum : ℂ) =
          ((∫ θ in (0 : ℝ)..1, if θ ∈ majorArcs X Q₀ Q₁ then
            S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ) else 0) - (M_sum : ℂ)) +
            I_minor sqfree N := by ring
      rw [hrew]
      exact (norm_add_le _ _).trans (by linarith [hMaj_bd sqfree, hIminor_bd sqfree])
    -- Step B: |M_sum - Sstar N * S_sd| ≤ X / L^5
    have hM_vs_SD : |M_sum - Sstar N * S_sd| ≤ (X : ℝ) / L ^ (5 : ℝ) := by
      have hrfun_N : rfun N N = 0 := by
        unfold rfun; rw [if_neg]; intro ⟨hcop, _⟩
        have hgcd := hcop.gcd_eq_one; rw [Nat.gcd_self] at hgcd; omega
      have hsub : (M_good X Y_sm j sqfree).filter (fun k => k < N) ⊆
          (Finset.Icc 1 (N - 1)).filter (fun k => ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k)) := by
        intro k hk; rw [Finset.mem_filter, M_good, Finset.mem_filter, Finset.mem_Icc] at hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk.1.1.1, by omega⟩, hk.1.2.1, hk.1.2.2.1⟩
      have hSsd_eq : S_sd = ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k =>
          ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k)), rfun N k := by
        dsimp [S_sd]
        have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega)]
        have hN0 : (if ArithmeticFunction.cardFactors N = j then
            (if sqfree = true then (if Squarefree N then 1 else 0) else 1) * rfun N N else 0) = 0 := by
          rw [hrfun_N, mul_zero, ite_self]
        rw [hN0, zero_add, ← Finset.sum_filter]
        cases sqfree
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, false_implies, and_true]
        · simp only [↓reduceIte, true_implies]
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hcf : ArithmeticFunction.cardFactors k = j <;> by_cases hsf : Squarefree k <;> simp [hcf, hsf]
      have hdiff_eq : Sstar N * S_sd - M_sum = ∑ k ∈ ((Finset.Icc 1 (N - 1)).filter (fun k =>
          ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k))) \
            ((M_good X Y_sm j sqfree).filter (fun k => k < N)), Sstar N * rfun N k := by
        dsimp [M_sum]
        rw [← Finset.sum_sdiff hsub] at hSsd_eq
        rw [hSsd_eq, mul_add, Finset.mul_sum]; ring
      have hrfun_nn : ∀ k, 0 ≤ rfun N k := by
        intro k; unfold rfun; split_ifs
        · exact le_trans zero_le_one (rho_ge_one k)
        · exact le_rfl
      rw [abs_sub_comm, hdiff_eq, abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (Sstar_pos N).le (hrfun_nn k))]
      have hsdiff_sub : ((Finset.Icc 1 (N - 1)).filter (fun k =>
          ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k))) \
            ((M_good X Y_sm j sqfree).filter (fun k => k < N)) ⊆
          (Finset.Icc 1 (N - 1)).filter (fun k =>
            ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k) ∧ k ∉ M_good X Y_sm j sqfree) := by
        intro k hk; rw [Finset.mem_sdiff, Finset.mem_filter] at hk
        refine Finset.mem_filter.mpr ⟨hk.1.1, hk.1.2.1, hk.1.2.2, fun hM => hk.2 ?_⟩
        exact Finset.mem_filter.mpr ⟨hM, by have := (Finset.mem_Icc.mp hk.1.1).2; omega⟩
      have hlog4X2 : Real.log (4 * (X : ℝ) ^ 2 + 2) ≤ 3 * L := by
        have h1 : 4 * (X : ℝ) ^ 2 + 2 ≤ (X : ℝ) ^ 3 := by nlinarith only [hX1000R]
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2; push_cast at h2; exact h2
      have hterm_le : ∀ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k =>
          ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k) ∧ k ∉ M_good X Y_sm j sqfree),
          Sstar N * rfun N k ≤ L ^ (5 : ℝ) := by
        intro k hk
        have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
        have h1 := Sstar_mul_rfun_le (N := N) (e := k) (by omega) hkI.1
        have h2 : ((N * k : ℕ) + 2 : ℝ) ≤ 4 * (X : ℝ) ^ 2 + 2 := by
          have : N * k ≤ 2 * X * (2 * X) := Nat.mul_le_mul hN2X (by omega)
          have hR : ((N * k : ℕ) : ℝ) ≤ ((2 * X * (2 * X) : ℕ) : ℝ) := by exact_mod_cast this
          have hsq : ((2 * X * (2 * X) : ℕ) : ℝ) = 4 * (X : ℝ) ^ 2 := by push_cast; ring
          linarith
        have h3 : Real.log ((N * k : ℕ) + 2 : ℝ) ≤ 3 * L :=
          (Real.log_le_log (by positivity) h2).trans hlog4X2
        have h4 : 1800 * (Real.log ((N * k : ℕ) + 2 : ℝ)) ^ 4 ≤ 1800 * (3 * L) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (N * k)])) h3 4) (by norm_num)
        have h5 : 1800 * (3 * L) ^ 4 ≤ L ^ (5 : ℝ) := by
          rw [show L ^ (5 : ℝ) = L ^ 5 by exact_mod_cast Real.rpow_natCast L 5]
          have h145800 : (145800 : ℝ) ≤ L := by linarith
          calc 1800 * (3 * L) ^ 4 = L ^ 4 * 145800 := by ring
            _ ≤ L ^ 4 * L := mul_le_mul_of_nonneg_left h145800 (by positivity)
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
          refine h1.trans ?_
          rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _)]
          have h2 : 4 * L ^ (20 : ℝ) ≤ L ^ (100 : ℝ) := by
            have h3 : 4 * L ^ (20 : ℝ) ≤ L ^ (21 : ℝ) := by
              rw [show (21 : ℝ) = (20 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_one]
              have h4L : (4 : ℝ) ≤ L := by linarith
              calc 4 * L ^ (20 : ℝ) = L ^ (20 : ℝ) * 4 := by ring
                _ ≤ L ^ (20 : ℝ) * L := mul_le_mul_of_nonneg_left h4L (by positivity)
            exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
          calc 4 * (X : ℝ) * L ^ (20 : ℝ) = (X : ℝ) * (4 * L ^ (20 : ℝ)) := by ring
            _ ≤ (X : ℝ) * L ^ (100 : ℝ) := mul_le_mul_of_nonneg_left h2 hX_pos.le
        linarith [hsmooth_bd]
      calc _ ≤ ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k =>
              ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k) ∧ k ∉ M_good X Y_sm j sqfree),
              Sstar N * rfun N k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun k _ _ => mul_nonneg (Sstar_pos N).le (hrfun_nn k)
        _ ≤ ∑ _k ∈ (Finset.Icc 1 (N - 1)).filter (fun k =>
              ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k) ∧ k ∉ M_good X Y_sm j sqfree),
              L ^ (5 : ℝ) := Finset.sum_le_sum hterm_le
        _ = (((Finset.Icc 1 (N - 1)).filter (fun k =>
              ArithmeticFunction.cardFactors k = j ∧ (sqfree = true → Squarefree k) ∧ k ∉ M_good X Y_sm j sqfree)).card : ℝ) *
              L ^ (5 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * ((X : ℝ) / L ^ (20 : ℝ))) * L ^ (5 : ℝ) := mul_le_mul_of_nonneg_right hcard_miss (by positivity)
        _ = (X : ℝ) * (2 * L ^ (5 : ℝ) / L ^ (20 : ℝ)) := by ring
        _ ≤ (X : ℝ) * (1 / L ^ (5 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hX_pos.le
            rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _), one_mul]
            have h1 : 2 * L ^ (5 : ℝ) * L ^ (5 : ℝ) ≤ L ^ (11 : ℝ) := by
              rw [show (11 : ℝ) = (5 : ℝ) + (5 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_add hL_pos, Real.rpow_one]
              have h2L : (2 : ℝ) ≤ L := by linarith
              calc 2 * L ^ (5 : ℝ) * L ^ (5 : ℝ) = (L ^ (5 : ℝ) * L ^ (5 : ℝ)) * 2 := by ring
                _ ≤ (L ^ (5 : ℝ) * L ^ (5 : ℝ)) * L := mul_le_mul_of_nonneg_left h2L (by positivity)
            exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        _ = (X : ℝ) / L ^ (5 : ℝ) := by ring
    -- Step C: Compare pref * (exp(sN * ξ) * G_val / Gamma(1 + ξ)) with H j N
    have hmain_near : |pref * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)) - H j N| ≤ (ε / 4) * H j N := by
      have hfactor_eq : pref * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)) =
          H j N * ((m / Real.log (Real.log (N : ℝ))) ^ r' * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ))) := by
        dsimp [pref, H]; rw [hSstar_eq, div_pow]
        change Sstar N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 * m ^ r' / ((Nat.factorial r' : ℕ) : ℝ) *
            (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)) =
          Sstar N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r' /
            (((Nat.factorial r' : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 2) *
            (m ^ r' / (Real.log (Real.log (N : ℝ))) ^ r' * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)))
        field_simp [hlogN_pos.ne', (show ((Nat.factorial r' : ℕ) : ℝ) ≠ 0 by positivity), hL2N_pos.ne']
      rw [hfactor_eq, show H j N * ((m / Real.log (Real.log (N : ℝ))) ^ r' * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ))) - H j N =
          H j N * ((m / Real.log (Real.log (N : ℝ))) ^ r' * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)) - 1) by ring,
          abs_mul, abs_of_pos hH_pos]
      -- Factor 1: (m / L₂(N))^r' ∈ [1 - η, 1]
      have hf1_hi : (m / Real.log (Real.log (N : ℝ))) ^ r' ≤ 1 :=
        pow_le_one₀ (div_nonneg hm_pos.le hL2N_pos.le) ((div_le_one hL2N_pos).mpr hm_le)
      have hf1_lo : 1 - η ≤ (m / Real.log (Real.log (N : ℝ))) ^ r' := by
        have hrew : m / Real.log (Real.log (N : ℝ)) = 1 - sN N / Real.log (Real.log (N : ℝ)) := by
          dsimp [m]; field_simp [hL2N_pos.ne']
        rw [hrew]
        have ht0 : 0 ≤ sN N / Real.log (Real.log (N : ℝ)) := div_nonneg hsN_nn hL2N_pos.le
        have ht_le : sN N / Real.log (Real.log (N : ℝ)) ≤ c_small := (div_le_iff₀ hL2N_pos).mpr hsN_le_c
        have ht1 : sN N / Real.log (Real.log (N : ℝ)) ≤ 1 := ht_le.trans (le_trans (min_le_left _ _) (by norm_num))
        have hbern := one_sub_pow_ge ht0 ht1 r'
        have hrc : (r' : ℝ) * (sN N / Real.log (Real.log (N : ℝ))) ≤ η := by
          have hc_η : c_small ≤ η / (100 * ((r' : ℝ) + 1)) := min_le_right _ _
          have h1 : (r' : ℝ) * (sN N / Real.log (Real.log (N : ℝ))) ≤ (r' : ℝ) * (η / (100 * ((r' : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (ht_le.trans hc_η) hr'_R_pos.le
          have h2 : (r' : ℝ) * (η / (100 * ((r' : ℝ) + 1))) ≤ η := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith only [hη_pos, hr'_R_pos]
          exact h1.trans h2
        linarith
      -- Factor 2: exp(sN * ξ) ∈ [1, 1 + η]
      have hf2_lo : 1 ≤ Real.exp (sN N * ξ) := Real.one_le_exp (mul_nonneg hsN_nn hξ_nn)
      have hf2_hi : Real.exp (sN N * ξ) ≤ 1 + η := by
        have hsξ : sN N * ξ ≤ η / 2 := by
          have h1 : sN N * ξ ≤ (c_small * Real.log (Real.log (N : ℝ))) * ((r' : ℝ) / (Real.log (Real.log (N : ℝ)) / 2)) :=
            mul_le_mul hsN_le_c (div_le_div_of_nonneg_left hr'_R_pos.le (by positivity) hm_ge_half) hξ_nn (by positivity)
          have h2 : (c_small * Real.log (Real.log (N : ℝ))) * ((r' : ℝ) / (Real.log (Real.log (N : ℝ)) / 2)) =
              2 * c_small * (r' : ℝ) := by field_simp [hL2N_pos.ne']
          rw [h2] at h1
          have hc_η : c_small ≤ η / (100 * ((r' : ℝ) + 1)) := min_le_right _ _
          have h3 : 2 * c_small * (r' : ℝ) ≤ η / 2 := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_η (by norm_num : (0 : ℝ) ≤ 2)) hr'_R_pos.le
            have h4 : 2 * (η / (100 * ((r' : ℝ) + 1))) * (r' : ℝ) ≤ η / 2 := by
              rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith only [hη_pos, hr'_R_pos]
            exact this.trans h4
          exact h1.trans h3
        have habs := abs_exp_sub_one_le (x := sN N * ξ) (by rw [abs_of_nonneg (mul_nonneg hsN_nn hξ_nn)]; linarith)
        rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp (sN N * ξ) - 1), abs_of_nonneg (mul_nonneg hsN_nn hξ_nn)] at habs
        linarith
      -- Factor 3: G_val ∈ [1 - η, 1 + η]
      have hf3_lo : 1 - η ≤ G_val := by linarith [(abs_le.mp hG_near).1]
      have hf3_hi : G_val ≤ 1 + η := by linarith [(abs_le.mp hG_near).2]
      -- Factor 4: Gamma(1 + ξ) ∈ [1 - η, 1 + η]
      have hGam_near : |Real.Gamma (1 + ξ) - 1| < η := by
        apply hδΓ
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hξ_nn]
        exact hξ_lt_δΓ
      have hf4_lo : 1 - η ≤ Real.Gamma (1 + ξ) := by linarith [(abs_lt.mp hGam_near).1]
      have hf4_hi : Real.Gamma (1 + ξ) ≤ 1 + η := by linarith [(abs_lt.mp hGam_near).2]
      have hf4_pos : 0 < Real.Gamma (1 + ξ) := by linarith
      -- Combine all 4 factors into |q - 1| ≤ 8 * η ≤ ε / 4
      have hq_hi : (m / Real.log (Real.log (N : ℝ))) ^ r' * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)) ≤
          1 + 8 * η := by
        have hnum : Real.exp (sN N * ξ) * G_val ≤ (1 + η) * (1 + η) :=
          mul_le_mul hf2_hi hf3_hi (by linarith) (by linarith)
        have hdiv : Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ) ≤ (1 + η) ^ 2 / (1 - η) := by
          rw [sq]; exact div_le_div₀ (by positivity) hnum (by linarith) hf4_lo
        have hprod : (m / Real.log (Real.log (N : ℝ))) ^ r' * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)) ≤
            (1 + η) ^ 2 / (1 - η) :=
          (mul_le_of_le_one_left (div_nonneg (mul_nonneg (by linarith) (by linarith)) hf4_pos.le) hf1_hi).trans hdiv
        have h1 : (1 + η) ^ 2 / (1 - η) ≤ 1 + 8 * η := by
          rw [div_le_iff₀ (by linarith)]; nlinarith only [hη_pos, hη_le10]
        exact hprod.trans h1
      have hq_lo : 1 - 8 * η ≤ (m / Real.log (Real.log (N : ℝ))) ^ r' * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)) := by
        have hnum : 1 - η ≤ Real.exp (sN N * ξ) * G_val := by nlinarith only [hf2_lo, hf3_lo, hη_le10]
        have hdiv : (1 - η) / (1 + η) ≤ Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ) :=
          div_le_div₀ (by linarith) hnum hf4_pos hf4_hi
        have hprod : (1 - η) * ((1 - η) / (1 + η)) ≤
            (m / Real.log (Real.log (N : ℝ))) ^ r' * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)) :=
          mul_le_mul hf1_lo hdiv (div_nonneg (by linarith) (by linarith)) (by linarith)
        have h1 : 1 - 8 * η ≤ (1 - η) * ((1 - η) / (1 + η)) := by
          rw [mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith only [hη_pos, hη_le10]
        exact h1.trans hprod
      have habs : |(m / Real.log (Real.log (N : ℝ))) ^ r' * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)) - 1| ≤
          ε / 4 := by
        rw [abs_le]; constructor <;> linarith
      calc H j N * _ ≤ H j N * (ε / 4) := mul_le_mul_of_nonneg_left habs hH_pos.le
        _ = (ε / 4) * H j N := by ring
    -- Step D: |F_j / log N - H j N| ≤ (ε / 2) * H j N
    have hpref_eq : Sstar N * ((N : ℝ) / Real.log (N : ℝ) * m ^ r' / (Nat.factorial r' : ℝ)) / Real.log (N : ℝ) = pref := by
      dsimp [pref]; ring
    have hSD_scaled : |Sstar N * S_sd / Real.log (N : ℝ) - pref * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ))| ≤
        (ε / 20) * H j N := by
      have hfactor : Sstar N * S_sd / Real.log (N : ℝ) - pref * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)) =
          (Sstar N / Real.log (N : ℝ)) *
            (S_sd - ((N : ℝ) / Real.log (N : ℝ) * m ^ r' / (Nat.factorial r' : ℝ)) *
              (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ))) := by
        rw [← hpref_eq]; ring
      rw [hfactor, abs_mul, abs_of_nonneg (div_nonneg (Sstar_pos N).le hlogN_pos.le)]
      have h1 := mul_le_mul_of_nonneg_left hSD_bd (div_nonneg (Sstar_pos N).le hlogN_pos.le)
      have hrew : Sstar N / Real.log (N : ℝ) *
            (C_sd * ((N : ℝ) / Real.log (N : ℝ) * m ^ r' / (Nat.factorial r' : ℝ)) * ((r' : ℝ) + 1) / m ^ 2) =
          C_sd * pref * ((r' : ℝ) + 1) / m ^ 2 := by
        rw [← hpref_eq]; ring
      rw [hrew] at h1
      have hm2 : L₂ ^ 2 / 4 ≤ m ^ 2 := by
        have : L₂ / 2 ≤ m := by linarith
        have := pow_le_pow_left₀ (by positivity) this 2; linarith
      have h2 : C_sd * pref * ((r' : ℝ) + 1) / m ^ 2 ≤ 4 * C_sd * H j N * ((r' : ℝ) + 1) / L₂ ^ 2 := by
        calc C_sd * pref * ((r' : ℝ) + 1) / m ^ 2
            ≤ C_sd * H j N * ((r' : ℝ) + 1) / (L₂ ^ 2 / 4) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpref_le_H hCsd.le) (by positivity))
                (by positivity) hm2
          _ = 4 * C_sd * H j N * ((r' : ℝ) + 1) / L₂ ^ 2 := by ring
      have h3 : 4 * C_sd * ((r' : ℝ) + 1) / L₂ ^ 2 ≤ ε / 20 := by
        have hML2_sd : 100 * (4 * C_sd + 100) * ((r' : ℝ) + 1) / ε ≤ L₂ :=
          le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL2_ML2
        have hL2_sq : L₂ ≤ L₂ ^ 2 := by nlinarith only [hL2_ge_1000]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hdiv := (div_le_iff₀ hε).mp (hML2_sd.trans hL2_sq)
        nlinarith only [hdiv, hCsd, hr'_R_pos]
      calc _ ≤ 4 * C_sd * H j N * ((r' : ℝ) + 1) / L₂ ^ 2 := h1.trans h2
        _ = (4 * C_sd * ((r' : ℝ) + 1) / L₂ ^ 2) * H j N := by ring
        _ ≤ (ε / 20) * H j N := mul_le_mul_of_nonneg_right h3 hH_pos.le
    have hFj_vs_H : |F_j / Real.log (N : ℝ) - H j N| ≤ (ε / 2) * H j N := by
      have h1 : |F_j / Real.log (N : ℝ) - Sstar N * S_sd / Real.log (N : ℝ)| ≤ 3 * ((X : ℝ) / L ^ (5 : ℝ)) := by
        rw [← sub_div, abs_div, abs_of_pos hlogN_pos]
        have htri := abs_sub_le F_j M_sum (Sstar N * S_sd)
        have hdiv1 : |F_j - Sstar N * S_sd| / Real.log (N : ℝ) ≤ |F_j - Sstar N * S_sd| :=
          div_le_self (abs_nonneg _) (by linarith)
        linarith
      have htri1 := abs_sub_le (F_j / Real.log (N : ℝ)) (Sstar N * S_sd / Real.log (N : ℝ))
        (pref * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ)))
      have htri2 := abs_sub_le (F_j / Real.log (N : ℝ))
        (pref * (Real.exp (sN N * ξ) * G_val / Real.Gamma (1 + ξ))) (H j N)
      have h3X : 3 * ((X : ℝ) / L ^ (5 : ℝ)) ≤ 3 * ((ε / 100) * H j N) := by linarith [hX_L5_le_H]
      have hcomb : 3 * ((ε / 100) * H j N) + (ε / 20) * H j N + (ε / 4) * H j N ≤ (ε / 2) * H j N := by
        nlinarith only [hε, hH_pos]
      linarith
    -- Step E: Apply pi_vs_weighted_F_j
    have h2M₀_ge : (X : ℝ) / L ^ (20 : ℝ) ≤ ((2 * M₀ : ℕ) : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((X : ℝ) / L ^ (20 : ℝ))
      have h500 : (500 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge500
      push_cast; dsimp [M₀] at h500 ⊢; linarith
    have hlog_half : Real.log (N : ℝ) / 2 ≤ Real.log ((2 * M₀ : ℕ) : ℝ) := by
      have h1 : (X : ℝ) ^ (3 / 4 : ℝ) ≤ ((2 * M₀ : ℕ) : ℝ) := hX_div_L20.trans h2M₀_ge
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_rpow hX_pos] at h2
      have hlogN_le_L1 : Real.log (N : ℝ) ≤ L + 1 := by
        have := Real.log_le_log hN_pos (show (N : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast hN2X)
        rw [Real.log_mul (by norm_num) hX_pos.ne'] at this
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith
    have hpi := pi_vs_weighted_F_j (X := X) (M₀ := M₀) (R_tent := R_tent) (j := j) (N := N) (Y_sm := Y_sm) (sqfree := sqfree)
      hX1000 hM₀_ge500 hRcov hXN hN2X h4M₀_le_X (by linarith) hlog_half
    dsimp only at hpi
    -- Bound the 5 terms of hpi
    have hsmooth_5 : ((smoothSet (2 * X) Y_sm).card : ℝ) ≤ (X : ℝ) / L ^ (5 : ℝ) :=
      hsmooth_bd.trans (div_le_div_of_nonneg_left hX_pos.le (Real.rpow_pos_of_pos hL_pos 5)
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
    have h4Y_5 : 4 * (X : ℝ) / Y_sm ≤ (X : ℝ) / L ^ (5 : ℝ) := by
      have h1 : 4 * (X : ℝ) / Y_sm ≤ 4 * ((X : ℝ) / L ^ (100 : ℝ)) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hX_pos.le (Real.rpow_pos_of_pos hL_pos 100) (hL100_le_sqY.trans hYsm_ge_sq)) (by norm_num)
      refine h1.trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _)]
      have h2 : 4 * L ^ (5 : ℝ) ≤ L ^ (100 : ℝ) := by
        have h3 : 4 * L ^ (5 : ℝ) ≤ L ^ (6 : ℝ) := by
          rw [show (6 : ℝ) = (5 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_one]
          have h4L : (4 : ℝ) ≤ L := by linarith
          calc 4 * L ^ (5 : ℝ) = L ^ (5 : ℝ) * 4 := by ring
            _ ≤ L ^ (5 : ℝ) * L := mul_le_mul_of_nonneg_left h4L (by positivity)
        exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      calc 4 * (X : ℝ) * L ^ (5 : ℝ) = (X : ℝ) * (4 * L ^ (5 : ℝ)) := by ring
        _ ≤ (X : ℝ) * L ^ (100 : ℝ) := mul_le_mul_of_nonneg_left h2 hX_pos.le
    have hsqrt_5 : 3 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ) + 2) ≤ (X : ℝ) / L ^ (5 : ℝ) := by
      have hlg : Real.log (2 * (X : ℝ) + 2) ≤ 2 * L := by
        have h1 : 2 * (X : ℝ) + 2 ≤ (X : ℝ) ^ 2 := by nlinarith only [hX1000R]
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2; push_cast at h2; exact h2
      have hsq2 : Real.sqrt (2 * (X : ℝ)) ≤ 2 * Real.sqrt (X : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        have h2s : Real.sqrt 2 ≤ 2 := by nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
        nlinarith only [h2s, Real.sqrt_nonneg (X : ℝ)]
      have hL_le_sq : 12 * L * L ^ (5 : ℝ) ≤ Real.sqrt (X : ℝ) := by
        have h1 : 12 * L * L ^ (5 : ℝ) ≤ L ^ (7 : ℝ) := by
          rw [show (7 : ℝ) = (1 : ℝ) + (5 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_add hL_pos, Real.rpow_one]
          have h12L : (12 : ℝ) ≤ L := by linarith
          calc 12 * L * L ^ (5 : ℝ) = (L * L ^ (5 : ℝ)) * 12 := by ring
            _ ≤ (L * L ^ (5 : ℝ)) * L := mul_le_mul_of_nonneg_left h12L (by positivity)
        exact h1.trans (((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hL100_x14).trans hx14_le_sqrt)
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hL_pos 5)]
      calc 3 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ) + 2) * L ^ (5 : ℝ)
          ≤ 3 * (2 * Real.sqrt (X : ℝ)) * (2 * L) * L ^ (5 : ℝ) := by
            have hlg_nn : 0 ≤ Real.log (2 * (X : ℝ) + 2) := Real.log_nonneg (by linarith)
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hsq2 (by norm_num : (0 : ℝ) ≤ 3)) hlg hlg_nn (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (12 * L * L ^ (5 : ℝ)) * Real.sqrt (X : ℝ) := by ring
        _ ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := mul_le_mul_of_nonneg_right hL_le_sq (Real.sqrt_nonneg _)
        _ = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
    have h2M₀_5 : 2 * (M₀ : ℝ) ≤ (X : ℝ) / L ^ (5 : ℝ) := by
      have h1 : 2 * (M₀ : ℝ) ≤ 2 * ((X : ℝ) / L ^ (20 : ℝ)) := mul_le_mul_of_nonneg_left hM₀_le_real (by norm_num)
      refine h1.trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _)]
      have h2 : 2 * L ^ (5 : ℝ) ≤ L ^ (20 : ℝ) := by
        have h3 : 2 * L ^ (5 : ℝ) ≤ L ^ (6 : ℝ) := by
          rw [show (6 : ℝ) = (5 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_one]
          have h2L : (2 : ℝ) ≤ L := by linarith
          calc 2 * L ^ (5 : ℝ) = L ^ (5 : ℝ) * 2 := by ring
            _ ≤ L ^ (5 : ℝ) * L := mul_le_mul_of_nonneg_left h2L (by positivity)
        exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      calc 2 * (X : ℝ) * L ^ (5 : ℝ) = (X : ℝ) * (2 * L ^ (5 : ℝ)) := by ring
        _ ≤ (X : ℝ) * L ^ (20 : ℝ) := mul_le_mul_of_nonneg_left h2 hX_pos.le
    have hweight : 2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) * (F_j / Real.log (N : ℝ)) ≤
        (ε / 10) * H j N := by
      have hrat_le : 2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) ≤ 42 * L₂ / L := by
        have h1 : (N : ℝ) / ((2 * M₀ : ℕ) : ℝ) ≤ 2 * L ^ (20 : ℝ) := by
          calc (N : ℝ) / ((2 * M₀ : ℕ) : ℝ) ≤ (2 * (X : ℝ)) / ((X : ℝ) / L ^ (20 : ℝ)) :=
                div_le_div₀ (by positivity) (by exact_mod_cast hN2X) (by positivity) h2M₀_ge
            _ = 2 * L ^ (20 : ℝ) := by field_simp [hX_pos.ne']
        have h2 : Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) ≤ 21 * L₂ := by
          have hlog := Real.log_le_log (by positivity) h1
          rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hL_pos 20).ne', Real.log_rpow hL_pos] at hlog
          have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
          dsimp [L₂]; linarith [hL2_ge_1000]
        have h3 := div_le_div₀ (by positivity) h2 hL_pos hlogN_ge
        have h4 : 2 * (21 * L₂ / L) = 42 * L₂ / L := by ring
        linarith
      have hFj_hi : F_j / Real.log (N : ℝ) ≤ (1 + ε / 2) * H j N := by
        linarith [(abs_le.mp hFj_vs_H).2]
      have hF_nn : 0 ≤ F_j / Real.log (N : ℝ) := div_nonneg (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (phiTotal_nonneg _ _ _) ArithmeticFunction.vonMangoldt_nonneg) hlogN_pos.le
      have hrat_nn : 0 ≤ 2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) := by
        refine mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg ?_) hlogN_pos.le)
        rw [one_le_div (by positivity)]; exact_mod_cast (show 2 * M₀ ≤ N by omega)
      have h42 : 42 * L₂ / L * (1 + ε / 2) ≤ ε / 10 := by
        have hL2_div : 42 * L₂ / L ≤ 1 / (1000 * Real.sqrt L) := by
          rw [div_le_div_iff₀ hL_pos (by positivity)]
          have hL_eq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL_pos.le).symm
          have h1 : (1000000 : ℝ) * L₂ ≤ Real.sqrt L := hL2_sq6
          nlinarith only [hL_eq, h1, Real.sqrt_nonneg L]
        have hε_sq : 1000 / ε ≤ Real.sqrt L :=
          Real.le_sqrt_of_sq_le (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ML)
        have hinv_sq : 1 / (1000 * Real.sqrt L) * (1 + ε / 2) ≤ ε / 10 := by
          rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have h1 : 1000 ≤ Real.sqrt L * ε := (div_le_iff₀ hε).mp hε_sq
          have h2 : 10000 ≤ Real.sqrt L := by linarith
          nlinarith only [h1, h2, hε]
        exact (mul_le_mul_of_nonneg_right hL2_div (by positivity)).trans hinv_sq
      calc _ ≤ (42 * L₂ / L) * ((1 + ε / 2) * H j N) := mul_le_mul hrat_le hFj_hi hF_nn (by positivity)
        _ = (42 * L₂ / L * (1 + ε / 2)) * H j N := by ring
        _ ≤ (ε / 10) * H j N := mul_le_mul_of_nonneg_right h42 hH_pos.le
    have htri := abs_sub_le ((if sqfree = true then piJb j N else piJ j N : ℕ) : ℝ)
      (F_j / Real.log (N : ℝ)) (H j N)
    linarith
  -- Invoke hSD_1 at scale (N : ℝ) and shift b = (N : ℤ)
  have hN_ge_sd : X0_sd ≤ (N : ℝ) := hXsd.trans (by exact_mod_cast hXN)
  have hb_ne : (N : ℤ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hb_le : (Int.natAbs (N : ℤ) : ℝ) ≤ (N : ℝ) ^ 2 := by
    rw [Int.natAbs_natCast]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    nlinarith only [hN1]
  obtain ⟨hSD_J, hSD_Jb⟩ := hSD_1 (N : ℝ) hN_ge_sd (N : ℤ) hb_ne hb_le
  have hj_eq_r' : r' + 1 + (if Even (N : ℤ) then 0 else 1) = j := by
    have hEvZ : Even (N : ℤ) := by rwa [Int.even_natCast]
    rw [if_pos hEvZ]; dsimp [r']; omega
  -- Smallness condition for euler_Gb_G_near_one
  have heuler_small : 2 * (13 + 2 * sN N) * ξ ≤ η := by
    have hsN_ξ : sN N * ξ ≤ η / 10 := by
      have h1 : sN N * ξ ≤ (c_small * Real.log (Real.log (N : ℝ))) * ((r' : ℝ) / (Real.log (Real.log (N : ℝ)) / 2)) :=
        mul_le_mul hsN_le_c (div_le_div_of_nonneg_left hr'_R_pos.le (by positivity) hm_ge_half) hξ_nn (by positivity)
      have h2 : (c_small * Real.log (Real.log (N : ℝ))) * ((r' : ℝ) / (Real.log (Real.log (N : ℝ)) / 2)) =
          2 * c_small * (r' : ℝ) := by field_simp [hL2N_pos.ne']
      rw [h2] at h1
      have hc_η : c_small ≤ η / (100 * ((r' : ℝ) + 1)) := min_le_right _ _
      have h3 : 2 * c_small * (r' : ℝ) ≤ η / 10 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_η (by norm_num : (0 : ℝ) ≤ 2)) hr'_R_pos.le
        have h4 : 2 * (η / (100 * ((r' : ℝ) + 1))) * (r' : ℝ) ≤ η / 10 := by
          rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hη_pos, hr'_R_pos]
        exact this.trans h4
      exact h1.trans h3
    linarith
  -- Part 1: piJb j N
  have hJb_bound : |(piJb j N : ℝ) - H j N| ≤ ε * H j N := by
    have hr'_sd : (r' : ℝ) ≤ R1f * m := by
      have : (r' : ℝ) = ξ * m := by dsimp [ξ]; field_simp [hm_pos.ne']
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) hm_pos.le
    obtain ⟨G1, hlim1, hbd1⟩ := hSD_Jb r' (by simpa only [R1f, m, sN, Int.natAbs_natCast] using hr'_sd)
    have hGb_eq : ∀ y : ℕ,
        (∏ p ∈ (Finset.range y).filter Nat.Prime,
          Real.exp (((r' : ℝ) / (Real.log (Real.log (N : ℝ)) - ∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ))) *
            Real.log (1 - 1 / (p : ℝ))) *
          (if 2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ)) then
            1 + ((p : ℝ) - 1) * ((r' : ℝ) / (Real.log (Real.log (N : ℝ)) - ∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ))) /
              (((p : ℝ) - 2) * (p : ℝ))
          else if p = 2 then (if Even (N : ℤ) then 1 else 1 / 2) else 1)) = Gb N ξ y := by
      intro y; unfold Gb Phib; refine Finset.prod_congr rfl fun p hp => ?_
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      simp only [Int.natAbs_natCast, Int.even_natCast, Int.natCast_dvd_natCast, hpp, true_and]; rfl
    have hlim1' : Filter.Tendsto (fun y : ℕ => Gb N ξ y) Filter.atTop (nhds G1) := hlim1.congr hGb_eq
    have hG1_near : |G1 - 1| ≤ η := by
      have hlim_abs : Filter.Tendsto (fun y : ℕ => |Gb N ξ y - 1|) Filter.atTop (nhds |G1 - 1|) :=
        (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hlim1'
      exact le_of_tendsto' hlim_abs fun y =>
        ((euler_Gb_G_near_one hEvN (by omega) hξ_nn hξ_le_14 (by linarith) y).1).trans heuler_small
    have hbd1' : |(∑ n ∈ Finset.Icc 1 N,
        if ArithmeticFunction.cardFactors n = j then
          (if (true : Bool) = true then (if Squarefree n then 1 else 0) else 1) * rfun N n
        else 0) - ((N : ℝ) / Real.log (N : ℝ) * m ^ r' / (Nat.factorial r' : ℝ)) *
          (Real.exp (sN N * ξ) * G1 / Real.Gamma (1 + ξ))| ≤
        C_sd * ((N : ℝ) / Real.log (N : ℝ) * m ^ r' / (Nat.factorial r' : ℝ)) * ((r' : ℝ) + 1) / m ^ 2 := by
      convert hbd1 using 1
      · congr 1; congr 1
        rw [Nat.floor_natCast]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hj_eq_r']; simp only [↓reduceIte, rfun, rho, Int.natAbs_natCast]
        have hev : Even ((N : ℤ) * (n : ℤ)) ↔ Even (N * n) := by rw [← Nat.cast_mul, Int.even_natCast]
        simp only [hev]
      · simp only [sN, m, Int.natAbs_natCast]
    simpa only [↓reduceIte] using htransfer true G1 hG1_near hbd1'
  -- Part 2: piJ j N (divisibility ∀ p ≤ 1, p ∣ N holds vacuously!)
  have hJ_bound : |(piJ j N : ℝ) - H j N| ≤ ε * H j N := by
    have hr'_sd : (r' : ℝ) ≤ R1g * m := by
      have : (r' : ℝ) = ξ * m := by dsimp [ξ]; field_simp [hm_pos.ne']
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) hm_pos.le
    have hdivZ : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ 1 → (p : ℤ) ∣ (N : ℤ) := by
      intro p hp hp1
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    obtain ⟨G2, hlim2, hbd2⟩ := hSD_J r' (by simpa only [R1g, Rp, pR, m, sN, Int.natAbs_natCast] using hr'_sd) hdivZ
    have hG_eq : ∀ y : ℕ,
        (∏ p ∈ (Finset.range y).filter Nat.Prime,
          Real.exp (((r' : ℝ) / (Real.log (Real.log (N : ℝ)) - ∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ))) *
            Real.log (1 - 1 / (p : ℝ))) *
          (if 2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ)) then
            1 + ((p : ℝ) - 1) * ((r' : ℝ) / (Real.log (Real.log (N : ℝ)) - ∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ))) /
              (((p : ℝ) - 2) * ((p : ℝ) - ((r' : ℝ) / (Real.log (Real.log (N : ℝ)) - ∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)))))
          else if p = 2 then (if Even (N : ℤ) then 1 else 1 / (2 - ((r' : ℝ) / (Real.log (Real.log (N : ℝ)) - ∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ))))) else 1)) = G N ξ y := by
      intro y; unfold G Phi; refine Finset.prod_congr rfl fun p hp => ?_
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      simp only [Int.natAbs_natCast, Int.even_natCast, Int.natCast_dvd_natCast, hpp, true_and]; rfl
    have hlim2' : Filter.Tendsto (fun y : ℕ => G N ξ y) Filter.atTop (nhds G2) := hlim2.congr hG_eq
    have hG2_near : |G2 - 1| ≤ η := by
      have hlim_abs : Filter.Tendsto (fun y : ℕ => |G N ξ y - 1|) Filter.atTop (nhds |G2 - 1|) :=
        (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hlim2'
      exact le_of_tendsto' hlim_abs fun y =>
        ((euler_Gb_G_near_one hEvN (by omega) hξ_nn hξ_le_14 (by linarith) y).2).trans heuler_small
    have hbd2' : |(∑ n ∈ Finset.Icc 1 N,
        if ArithmeticFunction.cardFactors n = j then
          (if (false : Bool) = true then (if Squarefree n then 1 else 0) else 1) * rfun N n
        else 0) - ((N : ℝ) / Real.log (N : ℝ) * m ^ r' / (Nat.factorial r' : ℝ)) *
          (Real.exp (sN N * ξ) * G2 / Real.Gamma (1 + ξ))| ≤
        C_sd * ((N : ℝ) / Real.log (N : ℝ) * m ^ r' / (Nat.factorial r' : ℝ)) * ((r' : ℝ) + 1) / m ^ 2 := by
      convert hbd2 using 1
      · congr 1; congr 1
        rw [Nat.floor_natCast]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hj_eq_r']; simp only [Bool.false_eq_true, ↓reduceIte, one_mul, rfun, rho, Int.natAbs_natCast]
        have hev : Even ((N : ℤ) * (n : ℤ)) ↔ Even (N * n) := by rw [← Nat.cast_mul, Int.even_natCast]
        simp only [hev]
      · simp only [sN, m, Int.natAbs_natCast]
    simpa only [Bool.false_eq_true, ↓reduceIte] using htransfer false G2 hG2_near hbd2'
  refine ⟨?_, ?_, ?_⟩
  · change (1 - ε) * H j N ≤ (piJb j N : ℝ)
    linarith [(abs_le.mp hJb_bound).1]
  · change (piJb j N : ℝ) ≤ (piJ j N : ℝ)
    exact_mod_cast piJb_le_piJ j N
  · change (piJ j N : ℝ) ≤ (1 + ε) * H j N
    linarith [(abs_le.mp hJ_bound).2]

end
end KcOmegaVeryShortAsymptotic.Assembly
