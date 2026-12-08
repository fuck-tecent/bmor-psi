import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.RhSchoenfeldPiAssembly
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.KcDeviationMultipleOfEven.P0

namespace KCDevMult

open Complex Real Finset MeasureTheory Set Filter DirichletCharacter
open scoped BigOperators Topology Interval Classical

theorem gamma_nine_twentieths_decay (t : ℝ) :
    ‖Complex.Gamma (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      (Real.Gamma (9 / 20) / Real.Gamma (1 / 2) * Real.sqrt (2 * Real.pi)) *
        Real.exp (-Real.pi * |t| / 2) := by
  let s : ℂ := ((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I
  have hsre : s.re = 9 / 20 := by simp [s]
  have hsim : s.im = t := by simp [s]
  have hp := GoldbachDensity.gamma_norm_shift_le s (1 / 20) (by rw [hsre]; norm_num) (by norm_num)
  rw [hsre, show (9 / 20 : ℝ) + 1 / 20 = 1 / 2 by norm_num] at hp
  have hh := GoldbachDensity.gamma_half_decay (s := s + ((1 / 20 : ℝ) : ℂ)) (by simp [s]; norm_num)
  simp only [Complex.add_im, Complex.ofReal_im, add_zero, hsim] at hh
  have hGhalf : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG920 : 0 < Real.Gamma (9 / 20 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  apply ((le_div_iff₀ hGhalf).mpr hp).trans
  calc
    Real.Gamma (9 / 20) * ‖Complex.Gamma (s + ((1 / 20 : ℝ) : ℂ))‖ / Real.Gamma (1 / 2)
        ≤ Real.Gamma (9 / 20) * (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |t| / 2)) /
            Real.Gamma (1 / 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hG920.le) hGhalf.le
    _ = (Real.Gamma (9 / 20) / Real.Gamma (1 / 2) * Real.sqrt (2 * Real.pi)) *
          Real.exp (-Real.pi * |t| / 2) := by ring

private lemma b1_support_indicator_subset {α β : Type*} [Zero β] (s : Set α) (f : α → β) :
    Function.support (s.indicator f) ⊆ s := by
  intro x hx
  by_contra hnot
  exact hx (Set.indicator_of_notMem hnot f)

theorem zeroSlice_bound :
    ∃ Kz : ℝ, 0 < Kz ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (k : ℤ),
      (zeroSlice χ k).Finite ∧
        (∑ᶠ ρ : ℂ, (zeroSlice χ k).indicator
          (fun ρ => (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℝ)) ρ) ≤
          Kz * Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|)) := by
  obtain ⟨Kz, hKz, hSlice⟩ := Goldbach.uniform_dirichlet_zero_slice LFunction_eq_zero_re
  refine ⟨Kz, hKz, ?_⟩
  intro q _ χ k
  obtain ⟨hfin, hbd⟩ := hSlice q χ (k : ℝ)
  have hsub : zeroSlice χ k ⊆ Goldbach.criticalZeroSlice (Goldbach.regularizedL χ) (k : ℝ) := by
    intro z hz
    refine ⟨hz.1, hz.2.1, ?_, hz.2.2.2.2⟩
    rw [abs_le]
    exact ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2.1]⟩
  have hfin_k : (zeroSlice χ k).Finite := hfin.subset hsub
  refine ⟨hfin_k, ?_⟩
  have hsupp1 : (Function.support ((zeroSlice χ k).indicator
      (fun ρ => (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℝ)))).Finite :=
    hfin_k.subset (b1_support_indicator_subset _ _)
  have hsupp2 : (Function.support ((Goldbach.criticalZeroSlice (Goldbach.regularizedL χ) (k : ℝ)).indicator
      (fun ρ => (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℝ)))).Finite :=
    hfin.subset (b1_support_indicator_subset _ _)
  refine (finsum_le_finsum hsupp1 hsupp2 ?_).trans hbd
  intro ρ
  by_cases hρ : ρ ∈ zeroSlice χ k
  · simp [Set.indicator_of_mem hρ, Set.indicator_of_mem (hsub hρ)]
  · rw [Set.indicator_of_notMem hρ]
    by_cases hρ' : ρ ∈ Goldbach.criticalZeroSlice (Goldbach.regularizedL χ) (k : ℝ)
    · rw [Set.indicator_of_mem hρ']; exact Nat.cast_nonneg _
    · rw [Set.indicator_of_notMem hρ']

private lemma b1_norm_zeroSliceSum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0 < z.re) (Kz : ℝ)
    (hSlice : ∀ k : ℤ, (zeroSlice χ k).Finite ∧
      (∑ᶠ ρ : ℂ, (zeroSlice χ k).indicator
        (fun ρ => (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℝ)) ρ) ≤
        Kz * Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|)))
    (k : ℤ) :
    ‖zeroSliceSum χ z k‖ ≤
      (Real.sqrt (2 * Real.pi) * ‖z‖ ^ (-(1 / 2) : ℝ) * Real.exp (z.re / ‖z‖)) *
        (Kz * Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|))) *
        Real.exp (-(z.re / ‖z‖) * |(k : ℝ)|) := by
  obtain ⟨hfin, hcount⟩ := hSlice k
  let cz : ℝ := z.re / ‖z‖
  have hnorm_pos : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have hcz_pos : 0 < cz := div_pos hz hnorm_pos
  let S : Finset ℂ := hfin.toFinset
  have hS : ∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ zeroSlice χ k := fun ρ => hfin.mem_toFinset
  have hsum_eq : zeroSliceSum χ z k =
      ∑ ρ ∈ S, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℂ) *
        GoldbachDensity.gammaKernel z ρ := by
    unfold zeroSliceSum
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · apply Finset.sum_congr rfl
      intro ρ hρ
      rw [Set.indicator_of_mem ((hS ρ).mp hρ)]
    · intro ρ hρ
      rw [Finset.mem_coe, hS]
      exact b1_support_indicator_subset _ _ hρ
  have hcnt_eq : (∑ ρ ∈ S, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℝ)) =
      ∑ᶠ ρ : ℂ, (zeroSlice χ k).indicator
        (fun ρ => (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℝ)) ρ := by
    symm
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · apply Finset.sum_congr rfl
      intro ρ hρ
      rw [Set.indicator_of_mem ((hS ρ).mp hρ)]
    · intro ρ hρ
      rw [Finset.mem_coe, hS]
      exact b1_support_indicator_subset _ _ hρ
  let M : ℝ := Real.sqrt (2 * Real.pi) * ‖z‖ ^ (-(1 / 2) : ℝ) *
    Real.exp cz * Real.exp (-cz * |(k : ℝ)|)
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  rw [hsum_eq]
  calc
    ‖∑ ρ ∈ S, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℂ) *
        GoldbachDensity.gammaKernel z ρ‖
        ≤ ∑ ρ ∈ S, ‖(analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℂ) *
            GoldbachDensity.gammaKernel z ρ‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ S, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℝ) * M := by
        apply Finset.sum_le_sum
        intro ρ hρ
        have hmem := (hS ρ).mp hρ
        have hre : ρ.re = 1 / 2 :=
          Goldbach.regularizedL_zero_line χ LFunction_eq_zero_re hmem.1 hmem.2.2.2.2
        have hgm := GoldbachDensity.gamma_half_mellin_decay hre hz
        have him_lb : |(k : ℝ)| - 1 ≤ |ρ.im| := by
          have h1 : |ρ.im - (k : ℝ)| ≤ 1 := by
            rw [abs_le]
            exact ⟨by linarith [hmem.2.2.1], by linarith [hmem.2.2.2.1]⟩
          have h2 : |(k : ℝ)| - |ρ.im| ≤ |(k : ℝ) - ρ.im| := abs_sub_abs_le_abs_sub _ _
          rw [abs_sub_comm] at h2
          linarith
        have hexp : Real.exp (-cz * |ρ.im|) ≤ Real.exp cz * Real.exp (-cz * |(k : ℝ)|) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [hcz_pos, him_lb]
        rw [norm_mul, Complex.norm_natCast]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc
          ‖GoldbachDensity.gammaKernel z ρ‖
              ≤ Real.sqrt (2 * Real.pi) * ‖z‖ ^ (-(1 / 2) : ℝ) * Real.exp (-cz * |ρ.im|) := by
                simpa only [GoldbachDensity.gammaKernel, cz] using hgm
          _ ≤ Real.sqrt (2 * Real.pi) * ‖z‖ ^ (-(1 / 2) : ℝ) *
                (Real.exp cz * Real.exp (-cz * |(k : ℝ)|)) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = M := by dsimp [M]; ring
    _ = (∑ ρ ∈ S, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℝ)) * M :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (Kz * Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|))) * M := by
        rw [hcnt_eq]
        exact mul_le_mul_of_nonneg_right hcount hM_nn
    _ = (Real.sqrt (2 * Real.pi) * ‖z‖ ^ (-(1 / 2) : ℝ) * Real.exp cz) *
          (Kz * Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|))) * Real.exp (-cz * |(k : ℝ)|) := by
        dsimp [M]; ring

private lemma b1_summable_log_exp_int (q : ℕ) [NeZero q] {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|)) * Real.exp (-c * |(k : ℝ)|)) := by
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_neZero q
  let T : ℝ := max 1 (1 / c)
  have hT : 1 ≤ T := le_max_left _ _
  have hT_ge : 1 / c ≤ T := le_max_right _ _
  have hT_pos : 0 < T := by linarith
  let C0 : ℝ := Real.log ((2 * (q : ℝ)) * (2 + T)) + 2
  have hdom : ∀ k : ℤ,
      Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|)) * Real.exp (-c * |(k : ℝ)|) ≤
        C0 * Real.exp (-|(k : ℝ)| / (2 * T)) := by
    intro k
    have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|)) :=
      Real.log_nonneg (by nlinarith [abs_nonneg (k : ℝ)])
    have hc_le : -c * |(k : ℝ)| ≤ -|(k : ℝ)| / T := by
      have h1 : 1 / T ≤ c := (div_le_iff₀ hT_pos).mpr (by
        have := (div_le_iff₀ hc).mp hT_ge
        linarith)
      have h2 : |(k : ℝ)| / T ≤ c * |(k : ℝ)| := by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right (by simpa [one_div] using h1) (abs_nonneg _)
      rw [neg_div]
      linarith
    have hstep1 :
        Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|)) * Real.exp (-c * |(k : ℝ)|) ≤
          Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|)) * Real.exp (-|(k : ℝ)| / T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc_le) hlog_nn
    exact hstep1.trans (GoldbachDensity.laplace_log_damp (by linarith) hT (abs_nonneg (k : ℝ)))
  have hgeom_nat : Summable (fun n : ℕ => Real.exp (-(n : ℝ) / (2 * T))) := by
    simpa only [mul_neg, div_eq_mul_inv, neg_mul] using
      Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr (by positivity : 0 < 2 * T)))
  have hgeom_int : Summable (fun k : ℤ => Real.exp (-|(k : ℝ)| / (2 * T))) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine hgeom_nat.congr fun n => ?_
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · refine hgeom_nat.congr fun n => ?_
      simp [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  refine (hgeom_int.mul_left C0).of_nonneg_of_le (fun k => ?_) hdom
  exact mul_nonneg (Real.log_nonneg (by nlinarith [abs_nonneg (k : ℝ)])) (Real.exp_pos _).le

theorem ZChar_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : 0 < z.re) :
    Summable (fun k : ℤ => ‖zeroSliceSum χ z k‖) := by
  obtain ⟨Kz, hKz, hSlice⟩ := zeroSlice_bound
  have hnorm_pos : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have hcz_pos : 0 < z.re / ‖z‖ := div_pos hz hnorm_pos
  let C1 : ℝ := (Real.sqrt (2 * Real.pi) * ‖z‖ ^ (-(1 / 2) : ℝ) * Real.exp (z.re / ‖z‖)) * Kz
  have hs := (b1_summable_log_exp_int q hcz_pos).mul_left C1
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
  have h := b1_norm_zeroSliceSum_le χ hz Kz (hSlice q χ) k
  simpa only [C1, mul_assoc] using h

set_option maxHeartbeats 800000 in
private lemma b1_left_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun t : ℝ =>
      Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I) *
        GoldbachDensity.gammaKernel z (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨A, _, hA, _, hBounds⟩ :=
    Goldbach.dirichlet_contour_bounds LFunction_eq_zero_re Goldbach.uniform_dirichlet_log_control
  have hbLeft := (hBounds q χ).1
  have hnorm_pos : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  let cz : ℝ := z.re / ‖z‖
  have hcz_pos : 0 < cz := div_pos hz hnorm_pos
  let B0 : ℝ := Real.Gamma (9 / 20) / Real.Gamma (1 / 2) * Real.sqrt (2 * Real.pi)
  have hB0 : 0 ≤ B0 := by
    dsimp [B0]
    positivity [Real.Gamma_pos_of_pos (show (0 : ℝ) < 9 / 20 by norm_num),
      Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
  let T : ℝ := max 1 (1 / cz)
  have hT : 1 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := by linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_neZero q
  let C0 : ℝ := A * B0 * ‖z‖ ^ (-(9 / 20) : ℝ) * (Real.log (2 * (q : ℝ) * (2 + T)) + 2)
  have hmass := GoldbachDensity.damped_abs_mass hT_pos
  have hexp_int : Integrable (fun t : ℝ => Real.exp (-|t| / (2 * T))) := by
    by_contra h
    rw [integral_undef h] at hmass
    linarith
  have hcont : Continuous (fun t : ℝ =>
      Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I) *
        GoldbachDensity.gammaKernel z (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    apply (Goldbach.contourLog_continuous_left χ LFunction_eq_zero_re).mul
    apply continuous_iff_continuousAt.mpr
    intro t
    have hre : (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I).re = 9 / 20 := by simp
    have ha := GoldbachDensity.gammaKernel_analyticAt hz (s := ((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)
      (by rw [hre]; norm_num)
    exact ha.continuousAt.comp
      (f := fun u : ℝ => ((9 / 20 : ℝ) : ℂ) + (u : ℂ) * I)
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  apply (hexp_int.const_mul C0).mono' hcont.aestronglyMeasurable
  refine Eventually.of_forall fun t => ?_
  let s : ℂ := ((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I
  have hsre : s.re = 9 / 20 := by simp [s]
  have hsim : s.im = t := by simp [s]
  have hker := GoldbachDensity.gammaKernel_damping (z := z) (s := s) (B := B0) hz hB0
    (by
      rw [hsim]
      change ‖Complex.Gamma (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ B0 * Real.exp (-Real.pi * |t| / 2)
      exact gamma_nine_twentieths_decay t)
  rw [hsre, hsim] at hker
  have hld := hbLeft t
  have hlog_nn : 0 ≤ Goldbach.logHeight q t :=
    zero_le_one.trans (Goldbach.logHeight_ge_one q t)
  have hc_le : -cz * |t| ≤ -|t| / T := by
    have h1 : 1 / T ≤ cz := (div_le_iff₀ hT_pos).mpr (by
      have := (div_le_iff₀ hcz_pos).mp (le_max_right 1 (1 / cz))
      linarith)
    have h2 : |t| / T ≤ cz * |t| := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [one_div] using h1) (abs_nonneg _)
    rw [neg_div]; linarith
  have hdamp := GoldbachDensity.laplace_log_damp (q := 2 * (q : ℝ)) (by linarith) hT (abs_nonneg t)
  have hfac_nn : 0 ≤ A * B0 * ‖z‖ ^ (-(9 / 20) : ℝ) :=
    mul_nonneg (mul_nonneg hA.le hB0) (Real.rpow_nonneg (norm_nonneg _) _)
  change ‖Goldbach.contourLog χ s * GoldbachDensity.gammaKernel z s‖ ≤ _
  rw [norm_mul]
  calc
    ‖Goldbach.contourLog χ s‖ * ‖GoldbachDensity.gammaKernel z s‖
        ≤ (A * Goldbach.logHeight q t) * (B0 * ‖z‖ ^ (-(9 / 20) : ℝ) * Real.exp (-cz * |t|)) :=
          mul_le_mul hld (by simpa only [cz] using hker) (norm_nonneg _) (mul_nonneg hA.le hlog_nn)
    _ ≤ (A * B0 * ‖z‖ ^ (-(9 / 20) : ℝ)) *
          (Real.log (2 * (q : ℝ) * (2 + |t|)) * Real.exp (-|t| / T)) := by
          have h1 : Real.exp (-cz * |t|) ≤ Real.exp (-|t| / T) := Real.exp_le_exp.mpr hc_le
          have h2 : (A * Goldbach.logHeight q t) * (B0 * ‖z‖ ^ (-(9 / 20) : ℝ) * Real.exp (-cz * |t|)) =
              (A * B0 * ‖z‖ ^ (-(9 / 20) : ℝ)) * (Goldbach.logHeight q t * Real.exp (-cz * |t|)) := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hlog_nn) hfac_nn
    _ ≤ (A * B0 * ‖z‖ ^ (-(9 / 20) : ℝ)) *
          ((Real.log (2 * (q : ℝ) * (2 + T)) + 2) * Real.exp (-|t| / (2 * T))) :=
          mul_le_mul_of_nonneg_left hdamp hfac_nn
    _ = C0 * Real.exp (-|t| / (2 * T)) := by dsimp [C0]; ring

private lemma b1_right_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun t : ℝ =>
      (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * I)) *
        GoldbachDensity.gammaKernel z (2 + (t : ℂ) * I)) := by
  have hG := GoldbachDensity.gammaKernel_vertical_integrable hz (σ := 2) (by norm_num) (by norm_num)
  have hm (t : ℝ) :
      (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * I)) *
        GoldbachDensity.gammaKernel z (2 + (t : ℂ) * I) =
      GoldbachDensityProgression.negLogL χ (GoldbachDensityProgression.verticalPoint 2 t) *
        GoldbachDensity.gammaKernel z (((2 : ℝ) : ℂ) + (t : ℂ) * I) := by
    simp [GoldbachDensityProgression.negLogL, logDeriv_apply, GoldbachDensityProgression.verticalPoint, neg_div]
  simp_rw [hm]
  apply (hG.norm.const_mul GoldbachDensityProgression.rightLineBound).mono'
    ((GoldbachDensityProgression.negLogL_continuous_right χ).aestronglyMeasurable.mul hG.aestronglyMeasurable)
  refine Eventually.of_forall fun t => ?_
  simp only [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (GoldbachDensityProgression.negLogL_bound_right χ (by simp [GoldbachDensityProgression.verticalPoint]))
    (norm_nonneg _)

set_option maxHeartbeats 2000000 in
theorem smoothedTwist_explicit_formula {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0 < z.re) :
    GoldbachDensity.smoothedTwist χ z - (if χ = 1 then z⁻¹ else 0) =
      -ZChar χ z + LChar χ z := by
  obtain ⟨A, B, hA, hB, hBounds⟩ :=
    Goldbach.dirichlet_contour_bounds LFunction_eq_zero_re Goldbach.uniform_dirichlet_log_control
  obtain ⟨Kz, hKz, hSlice⟩ := zeroSlice_bound
  obtain ⟨hbLeft, hbGood⟩ := hBounds q χ
  let F := Goldbach.regularizedL χ
  let K := GoldbachDensity.gammaKernel z
  let δ := Goldbach.principalFlag χ
  let G (s : ℂ) : ℂ := Goldbach.contourLog χ s * K s
  let right (t : ℝ) : ℂ :=
    (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * I)) * K (2 + (t : ℂ) * I)
  let good (u : ℝ) : Prop :=
    (∀ ρ : ℂ, 0 < ρ.re → F ρ = 0 → ρ.im ≠ u) ∧
      ∀ σ ∈ Set.Icc (9 / 20 : ℝ) 2,
        ‖Goldbach.contourLog χ ((σ : ℂ) + (u : ℂ) * I)‖ ≤ B * Goldbach.logHeight q u ^ 2
  obtain ⟨lo, up, hEncl, hSign, hGood, hLoLim, hUpLim, hLoAbs, hUpAbs⟩ :=
    Goldbach.exists_height_sequences good hbGood
  choose S hZeros hInside hReal using
    fun n : ℕ => Goldbach.exists_regularizedL_contourZeros χ LFunction_eq_zero_re (lo n) (up n)
      (hGood n).1.1 (hGood n).2.1
  let zeros (n : ℕ) : ℂ := ∑ ρ ∈ S n, (analyticOrderNatAt F ρ : ℂ) * K ρ
  let leftInt (n : ℕ) : ℂ := ∫ t : ℝ in lo n..up n, G (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)
  let horizontal (u : ℝ) : ℂ := ∫ σ : ℝ in (9 / 20 : ℝ)..2, G ((σ : ℂ) + (u : ℂ) * I)
  let err (n : ℕ) : ℂ := I * (horizontal (lo n) - horizontal (up n))
  have hRight (t : ℝ) : G (2 + (t : ℂ) * I) = right t := by
    let s : ℂ := 2 + (t : ℂ) * I
    have hsr : s.re = 2 := by simp [s]
    have hne : s ≠ 1 := by
      intro hs
      have e := congrArg Complex.re hs
      rw [hsr, one_re] at e
      norm_num at e
    have hLne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne)
      (by rw [hsr]; norm_num)
    change (-logDeriv F s + δ / (s - 1)) * K s =
      (-logDeriv (DirichletCharacter.LFunction χ) s) * K s
    rw [Goldbach.logDeriv_regularizedL_eq χ hne hLne]
    ring
  have hRect (n : ℕ) :
      (∫ t : ℝ in lo n..up n, right t) =
        leftInt n + (2 * Real.pi) • (δ * z⁻¹ - zeros n) + err n := by
    have hFanalytic : AnalyticOnNhd ℂ F (Set.Icc (9 / 20 : ℝ) 2 ×ℂ Set.Icc (lo n) (up n)) :=
      (Goldbach.analytic_regularizedL χ).mono (Set.subset_univ _)
    have hKanalytic : AnalyticOnNhd ℂ K (Set.Icc (9 / 20 : ℝ) 2 ×ℂ Set.Icc (lo n) (up n)) := by
      intro s hs
      exact GoldbachDensity.gammaKernel_analyticAt hz ((by norm_num : (0 : ℝ) < 9 / 20).trans_le hs.1.1)
    have hr := Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul F K (S n) δ
      (by norm_num) (by norm_num) (hSign n).1 (hSign n).2 hFanalytic hKanalytic
      (fun s hs => ⟨fun h => (hZeros n s).2 ⟨hs, h⟩, fun h => ((hZeros n s).1 h).2⟩)
      (fun s hs => ⟨(hInside n s hs).1.1, (hInside n s hs).1.2,
        (hInside n s hs).2.1, (hInside n s hs).2.2⟩)
      (fun s _ => Goldbach.regularizedL_analyticOrder_ne_top χ s)
      (Goldbach.regularizedL_ne_zero_at_one χ)
    have hr' := Goldbach.right_vertical_integral_of_rect hr
    change (∫ t : ℝ in lo n..up n, G (((2 : ℝ) : ℂ) + (t : ℂ) * I)) = _ at hr'
    have hIntegral : (∫ t : ℝ in lo n..up n, G (((2 : ℝ) : ℂ) + (t : ℂ) * I)) =
        ∫ t : ℝ in lo n..up n, right t := by
      simp only [ofReal_ofNat, hRight]
    rw [hIntegral] at hr'
    have hK1 : K 1 = z⁻¹ := by simp [K, GoldbachDensity.gammaKernel, Complex.cpow_neg_one]
    rw [hK1] at hr'
    simpa only [Complex.real_smul, ofReal_mul, ofReal_ofNat, leftInt, horizontal, err, zeros,
      G, Goldbach.contourLog] using hr'
  have hRightLim : Tendsto (fun n => ∫ t : ℝ in lo n..up n, right t) atTop (𝓝 (∫ t : ℝ, right t)) :=
    intervalIntegral_tendsto_integral (b1_right_integrable χ hz) hLoLim hUpLim
  have hLeftLim : Tendsto leftInt atTop
      (𝓝 (∫ t : ℝ, G (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (b1_left_integrable χ hz) hLoLim hUpLim
  have hHorizLim : ∀ seq : ℕ → ℝ, Tendsto (fun n => |seq n|) atTop atTop →
      (∀ n, ∀ σ ∈ Set.Icc (9 / 20 : ℝ) 2,
        ‖Goldbach.contourLog χ ((σ : ℂ) + (seq n : ℂ) * I)‖ ≤ B * Goldbach.logHeight q (seq n) ^ 2) →
      Tendsto (fun n => horizontal (seq n)) atTop (𝓝 0) := by
    intro seq hSeqAbs hSeqBd
    obtain ⟨Bker, hBker, hKer⟩ := GoldbachDensity.gammaKernel_strip_bound hz
    have hnorm_pos : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
    let cz : ℝ := z.re / ‖z‖
    have hcz_pos : 0 < cz := div_pos hz hnorm_pos
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_neZero q
    let M : ℝ := 2 * B * Bker * (2 * (q : ℝ)) ^ 2
    have hlim0 : Tendsto (fun n => M * ((3 + |seq n|) ^ 4 * Real.exp (-cz * |seq n|))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n => 3 + |seq n|) atTop atTop :=
        tendsto_atTop_mono (fun n => by linarith [abs_nonneg (seq n)]) hSeqAbs
      have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 cz hcz_pos).comp h3
      have hscaled := hbase.const_mul (M * Real.exp (3 * cz))
      rw [mul_zero] at hscaled
      refine hscaled.congr fun n => ?_
      dsimp only [Function.comp_def]
      rw [Real.rpow_ofNat]
      have hexp_eq : Real.exp (3 * cz) * Real.exp (-cz * (3 + |seq n|)) = Real.exp (-cz * |seq n|) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        M * Real.exp (3 * cz) * ((3 + |seq n|) ^ 4 * Real.exp (-cz * (3 + |seq n|)))
            = M * ((3 + |seq n|) ^ 4 * (Real.exp (3 * cz) * Real.exp (-cz * (3 + |seq n|)))) := by ring
        _ = M * ((3 + |seq n|) ^ 4 * Real.exp (-cz * |seq n|)) := by rw [hexp_eq]
    refine squeeze_zero_norm (a := fun n => M * ((3 + |seq n|) ^ 4 * Real.exp (-cz * |seq n|))) ?_ hlim0
    intro n
    let u := seq n
    have hlog_le : Goldbach.logHeight q u ≤ 2 * (q : ℝ) * (3 + |u|) := by
      have hpos : 0 < 2 * (q : ℝ) * (2 + |u|) := by positivity
      have h1 := Real.log_le_sub_one_of_pos hpos
      unfold Goldbach.logHeight
      nlinarith [hq1, abs_nonneg u]
    have hlog2 : Goldbach.logHeight q u ^ 2 ≤ (2 * (q : ℝ)) ^ 2 * (3 + |u|) ^ 2 := by
      have hnn : 0 ≤ Goldbach.logHeight q u := zero_le_one.trans (Goldbach.logHeight_ge_one q u)
      have := pow_le_pow_left₀ hnn hlog_le 2
      rwa [mul_pow] at this
    have hbd_int : ∀ σ ∈ Set.uIoc (9 / 20 : ℝ) 2,
        ‖G ((σ : ℂ) + (u : ℂ) * I)‖ ≤
          (B * (2 * (q : ℝ)) ^ 2 * Bker) * ((3 + |u|) ^ 4 * Real.exp (-cz * |u|)) := by
      intro σ hσ
      rw [Set.uIoc_of_le (by norm_num)] at hσ
      have hσIcc : σ ∈ Set.Icc (9 / 20 : ℝ) 2 := ⟨hσ.1.le, hσ.2⟩
      let s : ℂ := (σ : ℂ) + (u : ℂ) * I
      have hsre : s.re = σ := by simp [s]
      have hsim : s.im = u := by simp [s]
      have h1 := hSeqBd n σ hσIcc
      have h2 := hKer s (by rw [hsre]; linarith [hσIcc.1]) (by rw [hsre]; exact hσIcc.2)
      rw [hsim] at h2
      change ‖Goldbach.contourLog χ s * K s‖ ≤ _
      rw [norm_mul]
      calc
        ‖Goldbach.contourLog χ s‖ * ‖K s‖
            ≤ (B * Goldbach.logHeight q u ^ 2) * (Bker * (3 + |u|) ^ 2 * Real.exp (-cz * |u|)) :=
              mul_le_mul h1 (by simpa only [K, cz] using h2) (norm_nonneg _) (by positivity)
        _ ≤ (B * ((2 * (q : ℝ)) ^ 2 * (3 + |u|) ^ 2)) *
              (Bker * (3 + |u|) ^ 2 * Real.exp (-cz * |u|)) := by gcongr
        _ = (B * (2 * (q : ℝ)) ^ 2 * Bker) * ((3 + |u|) ^ 4 * Real.exp (-cz * |u|)) := by ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
    change ‖∫ σ : ℝ in (9 / 20 : ℝ)..2, G ((σ : ℂ) + (u : ℂ) * I)‖ ≤ _
    refine hint.trans ?_
    have hlen : |(2 : ℝ) - 9 / 20| ≤ 2 := by norm_num
    have hfac : 0 ≤ (B * (2 * (q : ℝ)) ^ 2 * Bker) * ((3 + |u|) ^ 4 * Real.exp (-cz * |u|)) := by
      positivity
    calc
      (B * (2 * (q : ℝ)) ^ 2 * Bker) * ((3 + |u|) ^ 4 * Real.exp (-cz * |u|)) * |(2 : ℝ) - 9 / 20|
          ≤ (B * (2 * (q : ℝ)) ^ 2 * Bker) * ((3 + |u|) ^ 4 * Real.exp (-cz * |u|)) * 2 :=
            mul_le_mul_of_nonneg_left hlen hfac
      _ = M * ((3 + |u|) ^ 4 * Real.exp (-cz * |u|)) := by dsimp [M, u]; ring
  have hErrLim : Tendsto err atTop (𝓝 0) := by
    have h1 := hHorizLim lo hLoAbs (fun n => (hGood n).1.2)
    have h2 := hHorizLim up hUpAbs (fun n => (hGood n).2.2)
    simpa only [err, sub_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => I) atTop (𝓝 I)).mul (h1.sub h2)
  have hZerosLim : Tendsto zeros atTop (𝓝 (ZChar χ z)) := by
    have hsumZ : Summable (fun k : ℤ => zeroSliceSum χ z k) := (ZChar_summable χ hz).of_norm
    let a (n : ℕ) : ℤ := Int.floor (lo n) + 1
    let b (n : ℕ) : ℤ := Int.floor (up n) - 1
    have ha_lim : Tendsto a atTop atBot := by
      rw [tendsto_atBot]
      intro M
      filter_upwards [hLoLim.eventually_le_atBot ((M : ℝ) - 2)] with n hn
      have h1 : (Int.floor (lo n) : ℝ) ≤ lo n := Int.floor_le (lo n)
      have h2 : (a n : ℝ) ≤ (M : ℝ) := by dsimp [a]; push_cast; linarith
      exact_mod_cast h2
    have hb_lim : Tendsto b atTop atTop := by
      rw [tendsto_atTop]
      intro M
      filter_upwards [hUpLim.eventually_ge_atTop ((M : ℝ) + 2)] with n hn
      have h1 : up n < (Int.floor (up n) : ℝ) + 1 := Int.lt_floor_add_one (up n)
      have h2 : (M : ℝ) ≤ (b n : ℝ) := by dsimp [b]; push_cast; linarith
      exact_mod_cast h2
    have hInnerLim : Tendsto (fun n => ∑ k ∈ Finset.Icc (a n) (b n), zeroSliceSum χ z k)
        atTop (𝓝 (ZChar χ z)) := by
      have hhas := hsumZ.hasSum
      change Tendsto (fun s : Finset ℤ => ∑ k ∈ s, zeroSliceSum χ z k) atTop (𝓝 (ZChar χ z)) at hhas
      refine hhas.comp ?_
      rw [Filter.tendsto_atTop]
      intro s
      have ha_ev : ∀ᶠ n in atTop, ∀ k ∈ s, a n ≤ k := by
        by_cases hs : s.Nonempty
        · filter_upwards [ha_lim.eventually_le_atBot (s.min' hs)] with n hn k hk
          exact hn.trans (Finset.min'_le s k hk)
        · exact Eventually.of_forall fun n k hk => absurd ⟨k, hk⟩ hs
      have hb_ev : ∀ᶠ n in atTop, ∀ k ∈ s, k ≤ b n := by
        by_cases hs : s.Nonempty
        · filter_upwards [hb_lim.eventually_ge_atTop (s.max' hs)] with n hn k hk
          exact (Finset.le_max' s k hk).trans hn
        · exact Eventually.of_forall fun n k hk => absurd ⟨k, hk⟩ hs
      filter_upwards [ha_ev, hb_ev] with n hna hnb k hk
      exact Finset.mem_Icc.mpr ⟨hna k hk, hnb k hk⟩
    have hDiffLim : Tendsto (fun n => zeros n - ∑ k ∈ Finset.Icc (a n) (b n), zeroSliceSum χ z k)
        atTop (𝓝 0) := by
      have hnorm_pos : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
      let cz : ℝ := z.re / ‖z‖
      have hcz_pos : 0 < cz := div_pos hz hnorm_pos
      let C1 : ℝ := (Real.sqrt (2 * Real.pi) * ‖z‖ ^ (-(1 / 2) : ℝ) * Real.exp cz) * Kz
      let B_slice (k : ℤ) : ℝ :=
        C1 * (Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|)) * Real.exp (-cz * |(k : ℝ)|))
      have hB_lim : Tendsto (fun k : ℤ => B_slice k) cofinite (𝓝 0) :=
        ((b1_summable_log_exp_int q hcz_pos).mul_left C1).tendsto_cofinite_zero
      have hFloLim : Tendsto (fun n => Int.floor (lo n)) atTop cofinite :=
        (tendsto_atBot.mpr fun M => by
          filter_upwards [hLoLim.eventually_le_atBot (M : ℝ)] with n hn
          exact Int.floor_le_iff.mpr (by linarith)).mono_right atBot_le_cofinite
      have hFupLim : Tendsto (fun n => Int.floor (up n)) atTop cofinite :=
        (tendsto_atTop.mpr fun M => by
          filter_upwards [hUpLim.eventually_ge_atTop (M : ℝ)] with n hn
          exact Int.le_floor.mpr hn).mono_right atTop_le_cofinite
      have hBoundLim : Tendsto (fun n => B_slice (Int.floor (lo n)) + B_slice (Int.floor (up n)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => B_slice (Int.floor (lo n)) + B_slice (Int.floor (up n)))
            atTop (𝓝 (0 + 0)) := (hB_lim.comp hFloLim).add (hB_lim.comp hFupLim)
        rwa [add_zero] at h1
      refine squeeze_zero_norm ?_ hBoundLim
      intro n
      have hInnerSub : ∀ k ∈ Finset.Icc (a n) (b n), ∀ ρ ∈ zeroSlice χ k, ρ ∈ S n := by
        intro k hk ρ hρ
        obtain ⟨hka, hkb⟩ := Finset.mem_Icc.mp hk
        have hre : ρ.re = 1 / 2 :=
          Goldbach.regularizedL_zero_line χ LFunction_eq_zero_re hρ.1 hρ.2.2.2.2
        have hlo_lt : lo n < (k : ℝ) := by
          have h1 : lo n < (Int.floor (lo n) : ℝ) + 1 := Int.lt_floor_add_one (lo n)
          have h2 : ((Int.floor (lo n) + 1 : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hka
          push_cast at h2; linarith
        have hup_ge : (k : ℝ) + 1 ≤ up n := by
          have h1 : (Int.floor (up n) : ℝ) ≤ up n := Int.floor_le (up n)
          have h2 : (k : ℝ) ≤ ((Int.floor (up n) - 1 : ℤ) : ℝ) := by exact_mod_cast hkb
          push_cast at h2; linarith
        exact (hZeros n ρ).mpr
          ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith [hρ.2.2.1], by linarith [hρ.2.2.2.1]⟩⟩, hρ.2.2.2.2⟩
      have hS_in_slices : ∀ ρ ∈ S n, ⌊ρ.im⌋ ∈ Finset.Icc (Int.floor (lo n)) (Int.floor (up n)) := by
        intro ρ hρ
        have hmem := (hInside n ρ hρ).2
        refine Finset.mem_Icc.mpr ⟨Int.floor_mono hmem.1.le, Int.floor_mono hmem.2.le⟩
      let innerSet : Finset ℂ := (S n).filter (fun ρ => ⌊ρ.im⌋ ∈ Finset.Icc (a n) (b n))
      let bdrySet : Finset ℂ := (S n).filter (fun ρ => ¬ ⌊ρ.im⌋ ∈ Finset.Icc (a n) (b n))
      have hInnerSum : ∑ k ∈ Finset.Icc (a n) (b n), zeroSliceSum χ z k =
          ∑ ρ ∈ innerSet, (analyticOrderNatAt F ρ : ℂ) * K ρ := by
        have hpart :
            ∑ ρ ∈ innerSet, (analyticOrderNatAt F ρ : ℂ) * K ρ =
              ∑ k ∈ Finset.Icc (a n) (b n),
                ∑ ρ ∈ innerSet.filter (fun ρ => ⌊ρ.im⌋ = k), (analyticOrderNatAt F ρ : ℂ) * K ρ := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ : ℂ => ⌊ρ.im⌋)]
          intro ρ hρ
          exact (Finset.mem_filter.mp hρ).2
        rw [hpart]
        apply Finset.sum_congr rfl
        intro k hk
        unfold zeroSliceSum
        have heq_set : ∀ ρ : ℂ, ρ ∈ innerSet.filter (fun ρ => ⌊ρ.im⌋ = k) ↔ ρ ∈ zeroSlice χ k := by
          intro ρ
          simp only [Finset.mem_filter, innerSet]
          constructor
          · rintro ⟨⟨hρS, _⟩, hfl⟩
            have hreal := hReal n ρ hρS
            have hre := Goldbach.regularizedL_zero_line χ LFunction_eq_zero_re hreal.1 hreal.2
            refine ⟨by linarith, by linarith, ?_, ?_, hreal.2⟩
            · rw [← hfl]; exact Int.floor_le ρ.im
            · rw [← hfl]; exact Int.lt_floor_add_one ρ.im
          · intro hρ
            have hfl : ⌊ρ.im⌋ = k := Int.floor_eq_iff.mpr ⟨hρ.2.2.1, hρ.2.2.2.1⟩
            exact ⟨⟨hInnerSub k hk ρ hρ, hfl ▸ hk⟩, hfl⟩
        rw [finsum_eq_sum_of_support_subset _ (s := innerSet.filter (fun ρ => ⌊ρ.im⌋ = k))]
        · apply Finset.sum_congr rfl
          intro ρ hρ
          rw [Set.indicator_of_mem ((heq_set ρ).mp hρ)]
        · intro ρ hρ
          rw [Finset.mem_coe, heq_set]
          exact b1_support_indicator_subset _ _ hρ
      have hSplit : zeros n - ∑ k ∈ Finset.Icc (a n) (b n), zeroSliceSum χ z k =
          ∑ ρ ∈ bdrySet, (analyticOrderNatAt F ρ : ℂ) * K ρ := by
        rw [hInnerSum]
        have hsum :
            (∑ ρ ∈ innerSet, (analyticOrderNatAt F ρ : ℂ) * K ρ) +
              (∑ ρ ∈ bdrySet, (analyticOrderNatAt F ρ : ℂ) * K ρ) = zeros n :=
          Finset.sum_filter_add_sum_filter_not (S n)
            (fun ρ => ⌊ρ.im⌋ ∈ Finset.Icc (a n) (b n))
            (fun ρ => (analyticOrderNatAt F ρ : ℂ) * K ρ)
        linear_combination -hsum
      rw [hSplit]
      have hbdry_sub : bdrySet ⊆
          (hSlice q χ (Int.floor (lo n))).1.toFinset ∪ (hSlice q χ (Int.floor (up n))).1.toFinset := by
        intro ρ hρ
        obtain ⟨hρS, hnot⟩ := Finset.mem_filter.mp hρ
        have hfl_in := Finset.mem_Icc.mp (hS_in_slices ρ hρS)
        have hreal := hReal n ρ hρS
        have hre := Goldbach.regularizedL_zero_line χ LFunction_eq_zero_re hreal.1 hreal.2
        have hcases : ⌊ρ.im⌋ = Int.floor (lo n) ∨ ⌊ρ.im⌋ = Int.floor (up n) := by
          by_contra hne
          push Not at hne
          apply hnot
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · dsimp [a]; omega
          · dsimp [b]; omega
        rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
        rcases hcases with h1 | h2
        · left
          refine ⟨by linarith, by linarith, ?_, ?_, hreal.2⟩
          · rw [← h1]; exact Int.floor_le ρ.im
          · rw [← h1]; exact Int.lt_floor_add_one ρ.im
        · right
          refine ⟨by linarith, by linarith, ?_, ?_, hreal.2⟩
          · rw [← h2]; exact Int.floor_le ρ.im
          · rw [← h2]; exact Int.lt_floor_add_one ρ.im
      have hslice_norm_sum : ∀ k : ℤ,
          ∑ ρ ∈ (hSlice q χ k).1.toFinset, ‖(analyticOrderNatAt F ρ : ℂ) * K ρ‖ ≤ B_slice k := by
        intro k
        obtain ⟨hfin_k, hcnt_k⟩ := hSlice q χ k
        let Sk := hfin_k.toFinset
        have hSk : ∀ ρ, ρ ∈ Sk ↔ ρ ∈ zeroSlice χ k := fun ρ => hfin_k.mem_toFinset
        have hcnt_eq : (∑ ρ ∈ Sk, (analyticOrderNatAt F ρ : ℝ)) =
            ∑ᶠ ρ : ℂ, (zeroSlice χ k).indicator (fun ρ => (analyticOrderNatAt F ρ : ℝ)) ρ := by
          symm
          rw [finsum_eq_sum_of_support_subset _ (s := Sk)]
          · apply Finset.sum_congr rfl; intro ρ hρ; rw [Set.indicator_of_mem ((hSk ρ).mp hρ)]
          · intro ρ hρ; rw [Finset.mem_coe, hSk]; exact b1_support_indicator_subset _ _ hρ
        let Mk : ℝ := Real.sqrt (2 * Real.pi) * ‖z‖ ^ (-(1 / 2) : ℝ) *
          Real.exp cz * Real.exp (-cz * |(k : ℝ)|)
        calc
          ∑ ρ ∈ Sk, ‖(analyticOrderNatAt F ρ : ℂ) * K ρ‖
              ≤ ∑ ρ ∈ Sk, (analyticOrderNatAt F ρ : ℝ) * Mk := by
                apply Finset.sum_le_sum
                intro ρ hρ
                have hmem := (hSk ρ).mp hρ
                have hre := Goldbach.regularizedL_zero_line χ LFunction_eq_zero_re hmem.1 hmem.2.2.2.2
                have hgm := GoldbachDensity.gamma_half_mellin_decay hre hz
                have him_lb : |(k : ℝ)| - 1 ≤ |ρ.im| := by
                  have h1 : |ρ.im - (k : ℝ)| ≤ 1 := by
                    rw [abs_le]; exact ⟨by linarith [hmem.2.2.1], by linarith [hmem.2.2.2.1]⟩
                  have h2 : |(k : ℝ)| - |ρ.im| ≤ |(k : ℝ) - ρ.im| := abs_sub_abs_le_abs_sub _ _
                  rw [abs_sub_comm] at h2; linarith
                have hexp : Real.exp (-cz * |ρ.im|) ≤ Real.exp cz * Real.exp (-cz * |(k : ℝ)|) := by
                  rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [hcz_pos, him_lb]
                rw [norm_mul, Complex.norm_natCast]
                apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
                calc
                  ‖K ρ‖ ≤ Real.sqrt (2 * Real.pi) * ‖z‖ ^ (-(1 / 2) : ℝ) * Real.exp (-cz * |ρ.im|) := by
                        simpa only [K, GoldbachDensity.gammaKernel, cz] using hgm
                  _ ≤ Real.sqrt (2 * Real.pi) * ‖z‖ ^ (-(1 / 2) : ℝ) *
                        (Real.exp cz * Real.exp (-cz * |(k : ℝ)|)) :=
                        mul_le_mul_of_nonneg_left hexp (by positivity)
                  _ = Mk := by dsimp [Mk]; ring
          _ = (∑ ρ ∈ Sk, (analyticOrderNatAt F ρ : ℝ)) * Mk := (Finset.sum_mul _ _ _).symm
          _ ≤ (Kz * Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|))) * Mk := by
              rw [hcnt_eq]; exact mul_le_mul_of_nonneg_right hcnt_k (by dsimp [Mk]; positivity)
          _ = B_slice k := by dsimp [B_slice, C1, Mk]; ring
      have hunion_le : ∀ s1 s2 : Finset ℂ,
          (∑ ρ ∈ s1 ∪ s2, ‖(analyticOrderNatAt F ρ : ℂ) * K ρ‖) ≤
            (∑ ρ ∈ s1, ‖(analyticOrderNatAt F ρ : ℂ) * K ρ‖) +
            (∑ ρ ∈ s2, ‖(analyticOrderNatAt F ρ : ℂ) * K ρ‖) := by
        intro s1 s2
        have h := Finset.sum_union_inter (s₁ := s1) (s₂ := s2)
          (f := fun ρ => ‖(analyticOrderNatAt F ρ : ℂ) * K ρ‖)
        have hnn : 0 ≤ ∑ ρ ∈ s1 ∩ s2, ‖(analyticOrderNatAt F ρ : ℂ) * K ρ‖ :=
          Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith
      calc
        ‖∑ ρ ∈ bdrySet, (analyticOrderNatAt F ρ : ℂ) * K ρ‖
            ≤ ∑ ρ ∈ bdrySet, ‖(analyticOrderNatAt F ρ : ℂ) * K ρ‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ (hSlice q χ (Int.floor (lo n))).1.toFinset ∪
              (hSlice q χ (Int.floor (up n))).1.toFinset,
              ‖(analyticOrderNatAt F ρ : ℂ) * K ρ‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg hbdry_sub (fun _ _ _ => norm_nonneg _)
        _ ≤ (∑ ρ ∈ (hSlice q χ (Int.floor (lo n))).1.toFinset, ‖(analyticOrderNatAt F ρ : ℂ) * K ρ‖) +
            (∑ ρ ∈ (hSlice q χ (Int.floor (up n))).1.toFinset, ‖(analyticOrderNatAt F ρ : ℂ) * K ρ‖) :=
              hunion_le _ _
        _ ≤ B_slice (Int.floor (lo n)) + B_slice (Int.floor (up n)) := by
              exact add_le_add (hslice_norm_sum _) (hslice_norm_sum _)
    have heq : zeros = fun n =>
        (zeros n - ∑ k ∈ Finset.Icc (a n) (b n), zeroSliceSum χ z k) +
          ∑ k ∈ Finset.Icc (a n) (b n), zeroSliceSum χ z k := by
      funext n; ring
    rw [heq]
    simpa only [zero_add] using hDiffLim.add hInnerLim
  have hRhsLim : Tendsto (fun n => leftInt n + (2 * Real.pi) • (δ * z⁻¹ - zeros n) + err n)
      atTop (𝓝 ((∫ t : ℝ, G (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)) +
        (2 * Real.pi) • (δ * z⁻¹ - ZChar χ z) + 0)) :=
    (hLeftLim.add ((tendsto_const_nhds.sub hZerosLim).const_smul (2 * Real.pi))).add hErrLim
  have hEqInt : (∫ t : ℝ, right t) =
      (∫ t : ℝ, G (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)) +
        (2 * Real.pi) • (δ * z⁻¹ - ZChar χ z) := by
    have := tendsto_nhds_unique hRightLim (hRhsLim.congr fun n => (hRect n).symm)
    simpa only [add_zero] using this
  have hST := GoldbachDensity.smoothedTwist_eq_right_integral χ hz
  have hRightEq : (fun t : ℝ =>
      (-logDeriv (DirichletCharacter.LFunction χ) (GoldbachDensity.vertical 2 t)) *
        GoldbachDensity.gammaKernel z (GoldbachDensity.vertical 2 t)) = right := by
    funext t
    simp [GoldbachDensity.vertical, right, K]
  rw [hRightEq, hEqInt] at hST
  have hδ : δ * z⁻¹ = if χ = 1 then z⁻¹ else 0 := by
    by_cases hχ : χ = 1 <;> simp [δ, Goldbach.principalFlag, hχ]
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [smul_add, smul_smul, one_div_mul_cancel h2pi_ne, one_smul] at hST
  rw [hST, hδ]
  change (LChar χ z + ((if χ = 1 then z⁻¹ else 0) - ZChar χ z)) -
      (if χ = 1 then z⁻¹ else 0) = -ZChar χ z + LChar χ z
  ring

end KCDevMult
