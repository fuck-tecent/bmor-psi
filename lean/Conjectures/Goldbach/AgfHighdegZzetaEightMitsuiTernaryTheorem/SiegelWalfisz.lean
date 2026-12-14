import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.SiegelLattice
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.CycloPNT
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.SWDerivative
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.FiniteChars

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SWRiesz (Apache-2.0). -/

/- Adapted from zc635, QGold5SiegelWalfisz1 (Apache-2.0).
The analytic estimates now apply to an arbitrary family of ideal characters. -/
open NumberField Complex Real MeasureTheory Filter Topology
open scoped Classical FourierTransform
noncomputable section
namespace CMGold

private structure RieszData (K : Type) [Field K] [NumberField K] where
  P : ℝ → (Ideal (𝓞 K) →*₀ ℂ) → Prop
  hnorm : ∀ D ξ, P D ξ → ∀ I, ‖ξ I‖ ≤ 1
  hana : ∀ D ξ, P D ξ → ∀ s : ℂ, 1 ≤ s.re →
      AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) s
  hb : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ D ξ, P D ξ → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) ((σ : ℂ) + I * t)‖ ≤
        C * D ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ))

variable {K : Type} [Field K] [NumberField K]

private def qLogRieszVertical (ξ : Ideal (𝓞 K) →*₀ ℂ) (σ t : ℝ) : ℂ :=
  OAI.LargePrimeGaps.logRiesz (qLFunction ξ) ((σ : ℂ) + 2 * Real.pi * t * I)

private lemma qLogRieszVertical_contDiff (w : RieszData K)
    {T : ℝ} {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : w.P T ξ)
    {σ : ℝ} (hσ : 1 ≤ σ) : ContDiff ℝ ⊤ (qLogRieszVertical ξ σ) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ))
      ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := fun t =>
    w.hana T ξ hξ _ (by simp; exact hσ)
  convert OAI.LargePrimeGaps.vertical_contDiff h using 1
  ext t; dsimp only [qLogRieszVertical]; congr 1; ring

private lemma qLogRieszVertical_iteratedDeriv (w : RieszData K)
    {T : ℝ} {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : w.P T ξ)
    {σ : ℝ} (hσ : 1 ≤ σ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (qLogRieszVertical ξ σ) t =
      ((2 : ℂ) * Real.pi * I) ^ n *
        iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) ((σ : ℂ) + 2 * Real.pi * t * I) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ))
      ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := fun t =>
    w.hana T ξ hξ _ (by simp; exact hσ)
  have heq : qLogRieszVertical ξ σ =
      fun t : ℝ => OAI.LargePrimeGaps.logRiesz (qLFunction ξ) ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := by
    ext t; dsimp only [qLogRieszVertical]; congr 1; ring
  simpa only [heq, mul_assoc, mul_comm, mul_left_comm] using
    congrFun (OAI.LargePrimeGaps.vertical_iteratedDeriv h n) t

private lemma qLogRieszVertical_bound (w : RieszData K) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ T ξ, w.P T ξ → 1 ≤ T → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (qLogRieszVertical ξ σ) t‖ ≤
          (D * T ^ (1 / 2 : ℝ)) * OAI.LargePrimeGaps.decayMajorant t := by
  obtain ⟨D, hD, hb⟩ := w.hb n
  refine ⟨(2 * Real.pi) ^ n * D, by positivity, fun T ξ hξ hT σ t hσ hσ2 => ?_⟩
  have heq : (σ : ℂ) + 2 * Real.pi * t * I = (σ : ℂ) + I * ((2 * Real.pi * t : ℝ) : ℂ) := by
    push_cast; ring
  rw [qLogRieszVertical_iteratedDeriv w hξ hσ n t, norm_mul, norm_pow, heq]
  have hc : ‖(2 : ℂ) * Real.pi * I‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
  rw [hc]
  have ht : (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ)) ≤ OAI.LargePrimeGaps.decayMajorant t := by
    dsimp only [OAI.LargePrimeGaps.decayMajorant]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    norm_num
    nlinarith only [abs_nonneg t, Real.pi_gt_three]
  calc (2 * Real.pi) ^ n *
        ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ))
          ((σ : ℂ) + I * ((2 * Real.pi * t : ℝ) : ℂ))‖
      ≤ (2 * Real.pi) ^ n * (D * T ^ (1 / 2 : ℝ) *
          (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hb T ξ hξ σ (2 * Real.pi * t) hσ hσ2) (by positivity)
    _ ≤ (2 * Real.pi) ^ n * (D * T ^ (1 / 2 : ℝ) *
          OAI.LargePrimeGaps.decayMajorant t) := by gcongr
    _ = ((2 * Real.pi) ^ n * D * T ^ (1 / 2 : ℝ)) *
          OAI.LargePrimeGaps.decayMajorant t := by ring

private lemma qLogRieszVertical_integrable (w : RieszData K)
    {T : ℝ} {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : w.P T ξ) (hT : 1 ≤ T)
    {σ : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2) (n : ℕ) :
    Integrable (iteratedDeriv n (qLogRieszVertical ξ σ)) := by
  obtain ⟨D, _hD, hb⟩ := qLogRieszVertical_bound w n
  exact OAI.LargePrimeGaps.integrable_of_decay_bound
    ((qLogRieszVertical_contDiff w hξ hσ).continuous_iteratedDeriv n (by simp))
    (hb T ξ hξ hT σ · hσ hσ2)

private lemma qLogRiesz_mellinInv_bound (w : RieszData K) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ T ξ, w.P T ξ → 1 ≤ T → ∀ σ x : ℝ, 1 ≤ σ → σ ≤ 2 → 1 < x →
        ‖mellinInv σ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) (1 / x)‖ ≤
          D * T ^ (1 / 2 : ℝ) * x ^ σ / (Real.log x) ^ n := by
  obtain ⟨D, hD, hb⟩ := qLogRieszVertical_bound w n
  let J : ℝ := ∫ t, OAI.LargePrimeGaps.decayMajorant t
  refine ⟨D * (|J| + 1), by dsimp only [J]; positivity, fun T ξ hξ hT σ x hσ hσ2 hx => ?_⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hi := qLogRieszVertical_integrable w hξ hT hσ hσ2
  have hg := qLogRieszVertical_contDiff w hξ hσ
  have hb' : (∫ t, ‖iteratedDeriv n (qLogRieszVertical ξ σ) t‖) ≤
      D * T ^ (1 / 2 : ℝ) * J :=
    OAI.LargePrimeGaps.integral_norm_le_of_decay_bound
      (hg.continuous_iteratedDeriv n (by simp)) (hb T ξ hξ hT σ · hσ hσ2)
  have hf := OAI.LargePrimeGaps.fourierInv_decay hg hi n hb' (u := Real.log x)
    (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.2 hx0), norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.2 hx0)]
  have heq : -(Real.log (1 / x)) = Real.log x := by simp
  rw [heq]
  change (1 / x) ^ (-σ) * ‖𝓕⁻ (qLogRieszVertical ξ σ) (Real.log x)‖ ≤ _
  rw [one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, neg_neg]
  have hJ : J ≤ |J| + 1 := by linarith only [le_abs_self J]
  have hfac : 0 ≤ D * T ^ (1 / 2 : ℝ) := by positivity
  calc x ^ σ * ‖𝓕⁻ (qLogRieszVertical ξ σ) (Real.log x)‖
      ≤ x ^ σ * (D * T ^ (1 / 2 : ℝ) * J / |Real.log x| ^ n) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x ^ σ * (D * T ^ (1 / 2 : ℝ) * (|J| + 1) / (Real.log x) ^ n) := by
        rw [abs_of_pos hlog]; gcongr
    _ = D * (|J| + 1) * T ^ (1 / 2 : ℝ) * x ^ σ / (Real.log x) ^ n := by ring

private lemma qPrimeRiesz_mellinInv {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    OAI.LargePrimeGaps.rieszSum (qPrimeCoeff ξ) x =
      mellinInv σ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) (1 / x) := by
  have hf_eq : ∀ t : ℝ,
      LSeries (qPrimeCoeff ξ) ((σ : ℂ) + t * I) / (((σ : ℂ) + t * I) * (((σ : ℂ) + t * I) + 1)) =
        OAI.LargePrimeGaps.logRiesz (qLFunction ξ) ((σ : ℂ) + t * I) := by
    intro t
    have hre : (1 : ℝ) < ((σ : ℂ) + t * I).re := by simp [hσ]
    have hev : qLFunction ξ =ᶠ[𝓝 ((σ : ℂ) + t * I)] LSeries (qDirCoeff ξ) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show ((σ : ℂ) + t * I) ∈ {z : ℂ | (1 : ℝ) < z.re} from hre)] with z hz
      exact qLFunction_eq_LSeries hξ hz
    dsimp only [OAI.LargePrimeGaps.logRiesz]
    rw [hev.deriv_eq, qLFunction_eq_LSeries hξ hre, LSeries_qPrimeCoeff_eq_neg_logDeriv hξ hre]
  rw [← OAI.LargePrimeGaps.rieszSum_mellinInv hσ.le hx (qPrimeCoeff ξ)
    (LSeriesSummable_qPrimeCoeff hξ (by simpa using hσ))]
  unfold mellinInv
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [hf_eq t]

private lemma qPrimeWeighted_error_bound (w : RieszData K) (a : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ T ξ, w.P T ξ → 1 ≤ T → ∀ x : ℝ, 1 < x → 1 ≤ Real.log x →
        ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) x‖ ≤
          D * T ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
  obtain ⟨D, hD, hb⟩ := qLogRiesz_mellinInv_bound w ⌈a⌉₊
  refine ⟨D * Real.exp 1, by positivity, fun T ξ hξ hT x hx hL => ?_⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hσ : 1 < 1 + 1 / Real.log x := by linarith only [one_div_pos.2 hlog]
  have hσ2 : 1 + 1 / Real.log x ≤ 2 := by
    have : 1 / Real.log x ≤ 1 := (div_le_one hlog).2 hL
    linarith only [this]
  rw [OAI.LargePrimeGaps.weightedPrefix_eq_mul_rieszSum _ hx0,
    qPrimeRiesz_mellinInv (w.hnorm T ξ hξ) hσ hx0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx0]
  calc x * ‖mellinInv (1 + 1 / Real.log x) (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) (1 / x)‖
      ≤ x * (D * T ^ (1 / 2 : ℝ) *
          x ^ (1 + 1 / Real.log x) / (Real.log x) ^ ⌈a⌉₊) :=
        mul_le_mul_of_nonneg_left (hb T ξ hξ hT _ x hσ.le hσ2 hx) hx0.le
    _ = D * Real.exp 1 * T ^ (1 / 2 : ℝ) * x ^ 2 *
          (Real.log x) ^ (-(⌈a⌉₊ : ℝ)) := by
        rw [OAI.LargePrimeGaps.rpow_one_add_inv_log hx, Real.rpow_neg hlog.le, Real.rpow_natCast]
        ring
    _ ≤ D * Real.exp 1 * T ^ (1 / 2 : ℝ) * x ^ 2 *
          (Real.log x) ^ (-a) := by
        have hn : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
        gcongr

private lemma sum_idealBall_vm_eq_sum_qPrimeCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (X : ℕ) :
    ∑ J ∈ idealBall K X, (vm J : ℂ) * ξ J = ∑ n ∈ Finset.Ioc 0 X, qPrimeCoeff ξ n := by
  rw [sum_idealBall_eq_sum_norm, show Finset.Icc 1 X = Finset.Ioc 0 X from
    Finset.Icc_succ_left_eq_Ioc _ _]
  rfl

/-- Uniform prime sum bound for a family with analytic logarithmic
derivatives and integrable decay on the closed strip. -/
theorem cyclo_sw_of_riesz (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    (P : ℝ → (Ideal (𝓞 K) →*₀ ℂ) → Prop)
    (hnorm : ∀ D ξ, P D ξ → ∀ I, ‖ξ I‖ ≤ 1)
    (hana : ∀ D ξ, P D ξ → ∀ s : ℂ, 1 ≤ s.re →
      AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) s)
    (hb : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ D ξ, P D ξ → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) ((σ : ℂ) + I * t)‖ ≤
        C * D ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ D ξ, P D ξ → 1 ≤ D → D ≤ (Real.log (X : ℝ))^A →
        ‖∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I‖ ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  let w : RieszData K := ⟨P, hnorm, hana, hb⟩
  obtain ⟨D, hD, hb⟩ := qPrimeWeighted_error_bound w (A + 2 * B + 2)
  obtain ⟨Cpsi, hCpsi, hpsi⟩ := cyclo_prime_ideal_theorem K p 1 zero_lt_one
  have hev := (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (2 * B + 2) zero_lt_one).and
    (eventually_ge_atTop (Real.exp 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 3 ⌈X0⌉₊
  let Csmall : ℝ := (1 + Cpsi / Real.log 2) * (Real.log (N0 : ℝ)) ^ B
  let Cbig : ℝ := 5 * D + 4 * (deg K : ℝ)
  refine ⟨max Csmall Cbig, lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro X hX T ξ hξ hT hT_le
  have hnormξ := hnorm T ξ hξ
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have htriv : ‖∑ z ∈ idealBall K X, (vm z : ℂ) * ξ z‖ ≤
        ∑ z ∈ idealBall K X, vm z := by
      calc ‖∑ z ∈ idealBall K X, (vm z : ℂ) * ξ z‖
          ≤ ∑ z ∈ idealBall K X, ‖(vm z : ℂ) * ξ z‖ := norm_sum_le _ _
        _ ≤ ∑ z ∈ idealBall K X, vm z := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vm_nonneg z)]
            exact mul_le_of_le_one_right (vm_nonneg z) (hnormξ z)
    have hpsiX : ∑ z ∈ idealBall K X, vm z ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) := by
      have h1 := (abs_le.1 (hpsi X hX)).2
      rw [Real.rpow_one] at h1
      have hlog2 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      have hdiv : Cpsi * (X : ℝ) / Real.log (X : ℝ) ≤ (Cpsi / Real.log 2) * (X : ℝ) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num)) hlog2
      linarith only [h1, hdiv]
    have hlog_le : (Real.log (X : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlogX_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) hB.le
    calc ‖∑ z ∈ idealBall K X, (vm z : ℂ) * ξ z‖
        ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) := htriv.trans hpsiX
      _ = ((1 + Cpsi / Real.log 2) * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          field_simp [(Real.rpow_pos_of_pos hlogX_pos B).ne']
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hXpos.le) (by positivity)
          dsimp only [Csmall]
          have h1 : 0 < 1 + Cpsi / Real.log 2 := by
            have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
          exact mul_le_mul_of_nonneg_left hlog_le h1.le
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity)
  · push Not at hsmall
    have hX_ge_X0 : X0 ≤ (X : ℝ) := by
      have h1 : (⌈X0⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 3 ⌈X0⌉₊
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      linarith only [Nat.le_ceil X0, h1, h2]
    obtain ⟨hpower, hexp1⟩ := hX0 (X : ℝ) hX_ge_X0
    rw [Real.rpow_one] at hpower
    have hL1 : 1 ≤ Real.log (X : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp1
    let x : ℝ := (X : ℝ)
    let L : ℝ := Real.log x
    let k : ℝ := B + 2
    let a : ℝ := A + 2 * B + 2
    let Q : ℝ := T ^ (1 / 2 : ℝ)
    let h : ℝ := x / L ^ k
    have hx1 : 1 < x := by dsimp only [x]; exact_mod_cast (by omega : 1 < X)
    have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hKpos : 0 < k := by dsimp only [k]; linarith only [hB]
    have hapos : 0 < a := by dsimp only [a]; linarith only [hA, hB]
    have hpK : 0 < L ^ k := Real.rpow_pos_of_pos hL0 k
    have hh0 : 0 < h := div_pos hXpos hpK
    have hK1 : 1 ≤ L ^ k := Real.one_le_rpow hL1 hKpos.le
    have hhx : h ≤ x := div_le_self hXpos.le hK1
    have hKh : L ^ k ≤ x :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (show k ≤ 2 * B + 2 by dsimp only [k]; linarith only [hB])).trans hpower
    have hh1 : 1 ≤ h := (le_div_iff₀ hpK).2 (by simpa using hKh)
    have hy : 1 < x + h := by linarith only [hx1, hh0]
    have hy2 : x + h ≤ 2 * x := by linarith only [hhx]
    have hLy : L ≤ Real.log (x + h) := Real.log_le_log hXpos (by linarith only [hh0])
    have hLy1 : 1 ≤ Real.log (x + h) := hL1.trans hLy
    have hx2 : 2 ≤ x := by dsimp only [x]; exact_mod_cast hX
    have hLy2 : Real.log (x + h) ≤ 2 * L := by
      calc Real.log (x + h) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith only [hx1, hh0])
            (by nlinarith only [hx2, hy2])
        _ = 2 * L := by rw [Real.log_pow]; dsimp only [L]; norm_num
    have hQ_le : Q ≤ L ^ A := by
      have hq : Q ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
      rw [Real.rpow_one] at hq
      exact hq.trans hT_le
    have hEx : ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) x‖ ≤ D * Q * x ^ 2 * L ^ (-a) :=
      hb T ξ hξ hT x hx1 hL1
    have hEy : ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) (x + h)‖ ≤ 4 * D * Q * x ^ 2 * L ^ (-a) := by
      calc ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) (x + h)‖
          ≤ D * Q * (x + h) ^ 2 * (Real.log (x + h)) ^ (-a) := hb T ξ hξ hT (x + h) hy hLy1
        _ ≤ D * Q * (2 * x) ^ 2 * L ^ (-a) := by
            refine mul_le_mul ?_ (Real.rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.2 hapos.le))
              (by positivity) (by positivity)
            gcongr
        _ = 4 * D * Q * x ^ 2 * L ^ (-a) := by ring
    have hcoeff : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖qPrimeCoeff ξ n‖ ≤ 2 * (deg K : ℝ) * L := by
      intro n hn
      have hn0 : 0 < (n : ℝ) := by
        have := (Finset.mem_Ioc.1 hn).1
        exact_mod_cast (by omega : 0 < n)
      have hnx : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith only [hXpos, hh0])).1 (Finset.mem_Ioc.1 hn).2
      have h1 := norm_qPrimeCoeff_le hnormξ n
      have h2 : Real.log (n : ℝ) ≤ 2 * L := (Real.log_le_log hn0 hnx).trans hLy2
      have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (deg K))
      linarith only [h1, hmul]
    have hu := OAI.LargePrimeGaps.prefix_unsmoothing hXpos.le hh0 (show 0 ≤ 2 * (deg K : ℝ) * L by positivity)
      (qPrimeCoeff ξ) 0 hcoeff
    simp only [zero_mul, sub_zero, norm_zero, zero_div, add_zero, Nat.floor_natCast] at hu
    rw [sum_idealBall_vm_eq_sum_qPrimeCoeff ξ X]
    have htail : (h + 1) * (2 * (deg K : ℝ) * L) ≤ 4 * (deg K : ℝ) * x * L ^ (-B) := by
      have h1 : (h + 1) * (2 * (deg K : ℝ) * L) ≤ 4 * (deg K : ℝ) * h * L := by
        linarith only [mul_le_mul_of_nonneg_right hh1 (show 0 ≤ (deg K : ℝ) * L by positivity)]
      have h2 : 4 * (deg K : ℝ) * h * L = 4 * (deg K : ℝ) * x * L ^ (-(B + 1)) := by
        dsimp only [h, k]
        rw [div_eq_mul_inv, ← Real.rpow_neg hL0.le]
        calc 4 * (deg K : ℝ) * (x * L ^ (-(B + 2))) * L = 4 * (deg K : ℝ) * x * (L ^ (-(B + 2)) * L ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = 4 * (deg K : ℝ) * x * L ^ (-(B + 1)) := by rw [← Real.rpow_add hL0]; congr 2; ring
      have h3 : L ^ (-(B + 1)) ≤ L ^ (-B) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only)
      calc (h + 1) * (2 * (deg K : ℝ) * L) ≤ 4 * (deg K : ℝ) * x * L ^ (-(B + 1)) := h2 ▸ h1
        _ ≤ 4 * (deg K : ℝ) * x * L ^ (-B) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have herr : (‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) (x + h)‖ +
        ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) x‖) / h ≤ 5 * D * x * L ^ (-B) := by
      calc (‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) (x + h)‖ +
            ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) x‖) / h
          ≤ (5 * D * Q * x ^ 2 * L ^ (-a)) / h := by
            refine div_le_div_of_nonneg_right ?_ hh0.le
            linarith only [hEx, hEy]
        _ ≤ (5 * D * (L ^ A) * x ^ 2 * L ^ (-a)) / h := by gcongr
        _ = 5 * D * x * (L ^ A * L ^ (-a) * L ^ k) := by
            dsimp only [h]; field_simp [hXpos.ne', hpK.ne']
        _ = 5 * D * x * L ^ (-B) := by
            rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
            congr 2; dsimp only [a, k]; ring
    calc ‖∑ n ∈ Finset.Ioc 0 X, qPrimeCoeff ξ n‖
        ≤ (‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) (x + h)‖ +
            ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) x‖) / h + (h + 1) * (2 * (deg K : ℝ) * L) := hu
      _ ≤ 5 * D * x * L ^ (-B) + 4 * (deg K : ℝ) * x * L ^ (-B) := (add_le_add herr htail)
      _ = Cbig * x / L ^ B := by
          dsimp only [Cbig]; rw [Real.rpow_neg hL0.le, div_eq_mul_inv]; ring
      _ ≤ max Csmall Cbig * x / L ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity)

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SiegelWalfisz (Apache-2.0). -/

/- Adapted from zc635, QGold5SiegelWalfisz1, Apache-2.0.
Reduction to primitive quadratic characters and removal of the logarithmic
restriction on the parameter in the ideal prime number theorem. -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

private lemma uniform_vm_bound (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) →
        ‖∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I‖ ≤ C * X := by
  obtain ⟨C, hC, hb⟩ := cyclo_prime_ideal_theorem K p 1 zero_lt_one
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + C / Real.log 2, by positivity, ?_⟩
  intro X hX ξ hξ
  have h1 := (abs_le.1 (hb X hX)).2
  rw [Real.rpow_one] at h1
  have hlog : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hdiv : C * (X : ℝ) / Real.log (X : ℝ) ≤ (C / Real.log 2) * (X : ℝ) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) h₂ hlog
  calc ‖∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I‖
      ≤ ∑ I ∈ idealBall K X, ‖(vm I : ℂ) * ξ I‖ := norm_sum_le _ _
    _ ≤ ∑ I ∈ idealBall K X, vm I := by
      refine Finset.sum_le_sum fun I _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vm_nonneg I)]
      exact mul_le_of_le_one_right (vm_nonneg I) (hξ I)
    _ ≤ _ := by linarith only [h1, hdiv]

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]

private lemma primitive_sum_difference (r : RealRay K) (X : ℕ) :
    ‖(∑ I ∈ idealBall K X, (vm I : ℂ) * r.ξ I) -
      ∑ I ∈ idealBall K X, (vm I : ℂ) * r.primitive.ξ I‖ ≤
    2 * ∑ I ∈ (idealBall K X).filter (fun I => ¬ IsCoprime I (spanI r.d)), vm I := by
  rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  by_cases h : IsCoprime I (spanI r.d)
  · simp [h, r.eq_primitive I h]
  rw [ite_eq_left h, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (vm_nonneg I), mul_comm 2]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (vm_nonneg I)
  linarith only [r.norm_le_one I, r.primitive.norm_le_one I]

private lemma primitive_line_ready {δ C : ℝ} {M : ℕ} (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (r : RealRay K) (hr : r.Primitive) :
    LineReady δ (C * r.size ^ (M + 1)) r.ξ := by
  have hC0 := zero_lt_one.trans_le hC
  have hpow : r.size ^ M ≤ r.size ^ (M + 1) :=
    pow_le_pow_right₀ r.one_le_size (Nat.le_succ M)
  have hle : r.size ≤ C * r.size ^ (M + 1) := by
    have h : r.size ≤ r.size ^ (M + 1) := by
      simpa only [pow_one] using pow_le_pow_right₀ r.one_le_size
        (Nat.succ_le_succ (Nat.zero_le M))
    exact h.trans (le_mul_of_one_le_left (r.size_pos.le.trans h) hC)
  refine ⟨r.size_pow hC, r.norm_le_one, ?_, Or.inr ⟨r, hr, hle, rfl⟩⟩
  intro N hN
  exact (r.dirBound hray N hN).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC0.le) (by positivity))

private lemma mode_reduction {δ C B E D : ℝ} {M X : ℕ}
    (hC : 1 ≤ C) (hray : RayBound K δ C M) (hB : 0 < B) (hE : 0 < E)
    (hbad : ∀ d : 𝓞 K, d ≠ 0 →
      (∑ I ∈ (idealBall K X).filter (fun I => ¬ IsCoprime I (spanI d)), vm I) ≤
        E * nrm d * X / (Real.log (X : ℝ)) ^ B)
    (hL : C ≤ Real.log (X : ℝ)) (hD : 1 ≤ D) (hD' : D ≤ (Real.log (X : ℝ)) ^ B)
    (ξ : Ideal (𝓞 K) →*₀ ℂ) (hξ : ∀ I, ‖ξ I‖ ≤ 1) (hb : DirBound ξ δ D)
    (hsq : ModeSquare ξ δ D) :
    ∃ T ψ, LineReady (K := K) δ T ψ ∧
      T ≤ (Real.log (X : ℝ)) ^ (1 + B * ((M : ℝ) + 1)) ∧
      ‖(∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I) -
        ∑ I ∈ idealBall K X, (vm I : ℂ) * ψ I‖ ≤
      (2 * E) * D * X / (Real.log (X : ℝ)) ^ B := by
  have hL1 := hC.trans hL
  have hL0 := zero_lt_one.trans_le hL1
  have hD0 := zero_lt_one.trans_le hD
  rcases hsq with hsec | ⟨d, hd, hsize, χ, hχ, hχ₂, heval⟩
  · refine ⟨D, ξ, ⟨hD, hξ, hb, Or.inl hsec⟩, hD'.trans ?_, ?_⟩
    · apply Real.rpow_le_rpow_of_exponent_le hL1
      nlinarith only [mul_nonneg hB.le (Nat.cast_nonneg (α := ℝ) M)]
    · rw [sub_self, norm_zero]
      positivity
  obtain ⟨r, hr, rfl⟩ := RealRay.of_eval hd χ hχ hχ₂ heval
  have hrD : r.size ≤ D := hr.trans_le hsize
  have hrL := r.size_primitive_le.trans (hrD.trans hD')
  refine ⟨_, _, primitive_line_ready hC hray r.primitive r.primitive_isPrimitive, ?_, ?_⟩
  · rw [Real.rpow_add hL0, Real.rpow_one,
      show (M : ℝ) + 1 = ((M + 1 : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_mul_natCast hL0.le]
    exact mul_le_mul hL (pow_le_pow_left₀ r.primitive.size_pos.le hrL _) (pow_nonneg r.primitive.size_pos.le _) hL0.le
  · refine (primitive_sum_difference r X).trans ?_
    refine (mul_le_mul_of_nonneg_left (hbad r.d r.hd) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    calc 2 * (E * nrm r.d * X / (Real.log (X : ℝ)) ^ B)
        = 2 * E * r.size * X / (Real.log (X : ℝ)) ^ B := by unfold RealRay.size; ring
      _ ≤ _ := by gcongr

/-- Uniform Siegel-Walfisz bound for all nonprincipal modes. The parameter D
bounds the sums up to a cutoff for a mode and its square, or the modulus of a
quadratic mode. The dependence on D in the conclusion is linear. -/
theorem cyclo_siegel_walfisz_psi (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) : SWEstimate K δ := by
  intro B hB
  obtain ⟨V, hV, hu⟩ := uniform_vm_bound K p
  obtain ⟨E, hE, hbad⟩ := not_coprime_error K B hB
  obtain ⟨U, hU, hmain⟩ := cyclo_sw_of_riesz K p (LineReady δ)
    (fun _ _ h => h.norm_le) (qLogRiesz_analyticAt K p hδ hδ' hC hray)
    (qLogRiesz_bound K p hδ hδ' hC hray)
    (1 + B * ((M : ℝ) + 1)) B (by positivity) hB
  have hC0 := zero_lt_one.trans_le hC
  let A := max (V * C ^ B) (U + 2 * E)
  refine ⟨A, (show 0 < V * C ^ B by positivity).trans_le (le_max_left _ _), ?_⟩
  intro X hX D hD ξ hξ hb hsq
  have hD0 := zero_lt_one.trans_le hD
  have hL : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X from hX))
  by_cases hsmall : C ≤ Real.log (X : ℝ) ∧ D ≤ (Real.log (X : ℝ)) ^ B
  · obtain ⟨T, ψ, hψ, hT, hdiff⟩ := mode_reduction hC hray hB hE
      (hbad X hX) hsmall.1 hD hsmall.2 ξ hξ hb hsq
    have hψsum := hmain X hX T ψ hψ hψ.one_le hT
    have htri := norm_add_le
      ((∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I) - ∑ I ∈ idealBall K X, (vm I : ℂ) * ψ I)
      (∑ I ∈ idealBall K X, (vm I : ℂ) * ψ I)
    rw [sub_add_cancel] at htri
    have hum := hψsum.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hU.le hD) (Nat.cast_nonneg X))
      (Real.rpow_pos_of_pos hL B).le)
    refine (htri.trans (add_le_add hdiff hum)).trans ?_
    calc 2 * E * D * X / (Real.log (X : ℝ)) ^ B + U * D * X / (Real.log (X : ℝ)) ^ B
        = (U + 2 * E) * D * X / (Real.log (X : ℝ)) ^ B := by ring
      _ ≤ A * D * X / (Real.log (X : ℝ)) ^ B := by
        have : U + 2 * E ≤ A := le_max_right _ _
        gcongr
  have hsize : (Real.log (X : ℝ)) ^ B ≤ C ^ B * D := by
    rcases not_and_or.mp hsmall with hL' | hD'
    · exact (Real.rpow_le_rpow hL.le (le_of_not_ge hL') hB.le).trans
        (le_mul_of_one_le_right (by positivity) hD)
    · exact (le_of_not_ge hD').trans
        (le_mul_of_one_le_left hD0.le (Real.one_le_rpow hC hB.le))
  refine (hu X hX ξ hξ).trans ?_
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hL B)]
  calc V * (X : ℝ) * (Real.log (X : ℝ)) ^ B
      ≤ V * X * (C ^ B * D) := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = V * C ^ B * D * X := by ring
    _ ≤ A * D * X := by
      have : V * C ^ B ≤ A := le_max_left _ _
      gcongr

end CMGold
end

end
