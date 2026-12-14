import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.BinaryReduction
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LiuCore
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.SteppedParseval

/-! Extracted and adapted from #2753 Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.DyadicCore, Apache-2.0. -/

/-! The clipped prime estimate and denominator bounds use LinnikTripleCenteredEnergy
by ranko-sama, revision 57de868b029435038cdb1efc946b5e09d7b17258. -/

namespace GBLin.LongArc
open Finset Filter MeasureTheory GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open GoldbachLinnikTriple (wave_continuous maxDenominator_bounds_local)
open LinnikK3Outside.SteppedVariance (sharpSum continuous_sharpSum)
open scoped Topology Interval Classical

noncomputable section

def cut (N : ℕ) : ℕ := ⌊(N : ℝ) ^ Goldbach.eW.jw⌋₊

def S (N : ℕ) : ℝ → ℂ := wave N (LinnikFirstInput.clippedWeight (cut N))

def cap (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (49997 / 100000 : ℝ)⌋₊

def Q (N : ℕ) : Finset ℕ := stableArcDenominators (cap N)

theorem S_continuous (N : ℕ) : Continuous (S N) := wave_continuous N _

theorem cut_tendsto : Tendsto cut atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (show 0 < Goldbach.eW.jw by norm_num [Goldbach.eW.jw])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem cut_le {N : ℕ} (hN : 1 ≤ N) : cut N ≤ N := by
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
    (show Goldbach.eW.jw ≤ 1 by norm_num [Goldbach.eW.jw])).trans_eq (Real.rpow_one _)

private theorem mass_any : ∀ᶠ N : ℕ in atTop, ∀ B : ℕ,
    (∫ t in Set.Ioc (0:ℝ) 1, ‖wave N (LinnikFirstInput.clippedWeight B) t‖^2)
      ≤ 2 * (N:ℝ) * Real.log N := by
  have htheta : Tendsto (fun N : ℕ => Chebyshev.theta (N : ℝ) / (N : ℝ)) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htheta.eventually_lt_const (show (1:ℝ)<2 by norm_num),
    eventually_ge_atTop 1] with N h hN
  have hn : (0:ℝ) < N := by positivity
  intro B
  have hh := (realCorrelation_eq_primeDifferenceWeight N B 0).trans_le
    ((primeDifference_zero_le N B).trans
      (mul_le_mul_of_nonneg_right ((div_lt_iff₀ hn).mp h).le (Real.log_natCast_nonneg _)))
  simpa [realCorrelation, phase] using hh

theorem Sp_continuous (N : ℕ) : Continuous (Sp N) := by
  unfold Sp ph
  fun_prop

theorem Sp_eq (N : ℕ) : Sp N = wave N (LinnikFirstInput.clippedWeight 0) := by
  ext1 t
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · simp [LinnikFirstInput.clippedWeight, pw, hp, hp.pos, ph, phase]
  · simp [LinnikFirstInput.clippedWeight, pw, hp, ph, phase]

theorem Sp_sub_S {N : ℕ} (hn : 1 ≤ N) (t : ℝ) : Sp N t - S N t = Sp (cut N) t := by
  unfold Sp S wave LinnikFirstInput.clippedWeight
  rw [← Finset.sum_sub_distrib]
  have hsub_rng : range (cut N + 1) ⊆ range (N + 1) :=
    Finset.range_mono (Nat.succ_le_succ (cut_le hn))
  rw [← sum_subset hsub_rng]
  · apply sum_congr rfl
    intro p hp
    have hpB := Nat.lt_succ_iff.mp (mem_range.mp hp)
    have hnot : ¬ (cut N < p ∧ Nat.Prime p) := by omega
    simp [hnot]
  · intro p _ hnot
    have hpB : cut N < p := by
      simp only [mem_range] at hnot
      omega
    by_cases hpr : Nat.Prime p <;> simp [pw, hpB, hpr, ph, phase]

private theorem Sp_sub_SΛ {N : ℕ} (hn : 1 ≤ N) :
    (∫ t in Set.Ioc (0:ℝ) 1, ‖Sp N t - (sharpSum N ArithmeticFunction.vonMangoldt) t‖^2) ≤ 2*Real.sqrt N*(Real.log N)^2 := by
  have hh := primePowerRemoval_L2_le hn 0
  have he : windowWeightedSum 0 N ArithmeticFunction.vonMangoldt = (sharpSum N ArithmeticFunction.vonMangoldt) := by
    ext1 t
    unfold sharpSum windowWeightedSum
    rw [show Icc 1 N = Ioc 0 N by ext n; simp only [mem_Ioc,mem_Icc]; omega]
    rfl
  rw [he, ← Sp_eq, intervalIntegral.integral_of_le zero_le_one] at hh
  simpa only [norm_sub_rev ((sharpSum N ArithmeticFunction.vonMangoldt) _) (Sp N _)] using hh

private theorem two_short (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∫ t in Set.Ioc (0:ℝ) 1, ‖Sp N t - S N t‖ ^ 2)
        ≤ ε * N / (Real.log N)^4 ∧
      (∫ t in Set.Ioc (0:ℝ) 1,
          ‖Sp N t - sharpSum N ArithmeticFunction.vonMangoldt t‖ ^ 2)
        ≤ ε * N / (Real.log N)^4 := by
  have hs : 0 < (1 - Goldbach.eW.jw : ℝ) := by norm_num [Goldbach.eW.jw]
  have hratio : Tendsto (fun N : ℕ =>
      (N : ℝ) ^ Goldbach.eW.jw * Real.log N ^ 6 / N) atTop (𝓝 0) := by
    have hlo := ((isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ) hs).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply hlo.congr'
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hn : (0 : ℝ) < N := by positivity
    simp only [Function.comp_apply, Real.rpow_natCast]
    rw [Real.rpow_sub hn, Real.rpow_one]
    field_simp [hn.ne', (Real.rpow_pos_of_pos hn Goldbach.eW.jw).ne']
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hlog.eventually_ge_atTop 1,
      cut_tendsto.eventually_ge_atTop 1, cut_tendsto.eventually mass_any,
      hratio.eventually_lt_const (show 0 < ε / 2 by positivity)] with N hN hl hcut hmass hlim
  have hn : (0:ℝ) < N := by positivity
  change 1 ≤ Real.log N at hl
  have hlogp : 0 < Real.log N := by linarith
  have hh : 2 * (N:ℝ)^Goldbach.eW.jw * Real.log N ^ 2 ≤ ε * N / (Real.log N)^4 := by
    rw [le_div_iff₀ (by positivity)]
    have hx := (div_lt_iff₀ hn).mp hlim
    linarith
  constructor
  · simp_rw [Sp_sub_S hN, Sp_eq (cut N)]
    refine (hmass 0).trans (le_trans ?_ hh)
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
    · exact (Real.log_le_log (by positivity) (show (cut N : ℝ) ≤ N by exact_mod_cast cut_le hN)).trans
        (by nlinarith)
    · exact Real.log_natCast_nonneg _
    · positivity
  · refine (Sp_sub_SΛ hN).trans (le_trans ?_ hh)
    rw [Real.sqrt_eq_rpow]
    gcongr
    · exact_mod_cast hN
    · norm_num [Goldbach.eW.jw]

theorem clip_energy (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∫ t in Set.Ioc (0:ℝ) 1, ‖Sp N t - S N t‖ ^ 2) ≤ ε * N / (Real.log N)^4 :=
  (two_short ε hε).mono fun _ h => h.1

theorem cut_energy (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∫ t in Set.Ioc (0:ℝ) 1, ‖S N t - sharpSum N ArithmeticFunction.vonMangoldt t‖ ^ 2)
        ≤ ε * N / (Real.log N)^4 := by
  filter_upwards [two_short (ε / 4) (by positivity)] with N h
  let F := sharpSum N ArithmeticFunction.vonMangoldt
  have cF : Continuous F := continuous_sharpSum _ _
  have hh (A B : ℝ → ℂ) (ha : Continuous A) (hb : Continuous B) :
      IntegrableOn (fun t => ‖A t - B t‖ ^ 2) (Set.Ioc (0:ℝ) 1) :=
    ((ha.sub hb).norm.pow 2).integrableOn_Ioc
  calc
    _ ≤ ∫ t in Set.Ioc (0:ℝ) 1, 2 * ‖Sp N t - S N t‖ ^ 2 + 2 * ‖Sp N t - F t‖ ^ 2 := by
      apply integral_mono (hh _ _ (S_continuous _) cF)
        (((hh _ _ (Sp_continuous _) (S_continuous _)).const_mul _).add
          ((hh _ _ (Sp_continuous _) cF).const_mul _))
      intro t
      have ht := GoldbachLinnikTriple.norm_sq_add_le_weighted 1 zero_lt_one
        (S N t - Sp N t) (Sp N t - F t)
      rw [sub_add_sub_cancel, norm_sub_rev (S N t) (Sp N t)] at ht
      norm_num at ht
      exact ht
    _ ≤ _ := by
      rw [integral_add ((hh _ _ (Sp_continuous _) (S_continuous _)).const_mul _)
        ((hh _ _ (Sp_continuous _) cF).const_mul _), integral_const_mul, integral_const_mul]
      unfold F
      exact (add_le_add (mul_le_mul_of_nonneg_left h.1 (by norm_num : (0:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)

theorem Q_covers {N q : ℕ} (hq : 1 ≤ q) (h : 3 * q ≤ cap N) : q ∈ Q N :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨hq, by omega⟩, (maxDenominator_bounds_local q).2.trans h⟩

theorem Q_interval : ∀ᶠ N : ℕ in atTop, Icc 1 ⌊(N : ℝ) ^ (49995 / 100000 : ℝ)⌋₊ ⊆ Q N := by
  have hp : Tendsto (fun N : ℕ => (N:ℝ)^(2/100000:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/100000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hp.eventually_ge_atTop 3, eventually_ge_atTop 1] with N hh hN
  intro q hq
  obtain ⟨hq,hq'⟩ := mem_Icc.mp hq
  apply Q_covers hq
  apply Nat.le_floor
  rw [show (49997 / 100000 : ℝ) = 2 / 100000 + 49995 / 100000 by norm_num,
    Real.rpow_add (by positivity)]
  push_cast
  exact mul_le_mul hh ((Nat.le_floor_iff (by positivity)).mp hq') (by positivity) (by positivity)

end
end GBLin.LongArc
