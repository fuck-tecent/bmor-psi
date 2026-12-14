import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseSwitchedSoundness
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.CoarseLinearBridge#L128-L365 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators ArithmeticFunction.Omega

theorem product_sieve_sandwich {I₀ L₀ U₀ I₁ L₁ U₁ : ℝ}
    (hI₀ : 0 ≤ I₀) (hI₁ : 0 ≤ I₁)
    (hL₀ : L₀ ≤ I₀) (hU₀ : I₀ ≤ U₀)
    (hL₁ : L₁ ≤ I₁) (hU₁ : I₁ ≤ U₁) :
    L₀ * U₁ + U₀ * L₁ - U₀ * U₁ ≤ I₀ * I₁ ∧ I₀ * I₁ ≤ U₀ * U₁ := by
  have hU₁_nn : 0 ≤ U₁ := hI₁.trans hU₁
  constructor
  · have hid : I₀ * I₁ - (L₀ * U₁ + U₀ * L₁ - U₀ * U₁) =
        (I₀ - L₀) * U₁ + I₀ * (I₁ - L₁) + (U₀ - I₀) * (U₁ - L₁) := by ring
    have h1 : 0 ≤ (I₀ - L₀) * U₁ := mul_nonneg (sub_nonneg.mpr hL₀) hU₁_nn
    have h2 : 0 ≤ I₀ * (I₁ - L₁) := mul_nonneg hI₀ (sub_nonneg.mpr hL₁)
    have h3 : 0 ≤ (U₀ - I₀) * (U₁ - L₁) :=
      mul_nonneg (sub_nonneg.mpr hU₀) (sub_nonneg.mpr (hL₁.trans hU₁))
    linarith
  · have hid : U₀ * U₁ - I₀ * I₁ = (U₀ - I₀) * U₁ + I₀ * (U₁ - I₁) := by ring
    have h1 : 0 ≤ (U₀ - I₀) * U₁ := mul_nonneg (sub_nonneg.mpr hU₀) hU₁_nn
    have h2 : 0 ≤ I₀ * (U₁ - I₁) := mul_nonneg hI₀ (sub_nonneg.mpr hU₁)
    linarith

theorem linearCoarseCoeff_le_hi {b mTot : ℕ} {logD logN : ℝ}
    (hD : logD ≤ (mTot : ℝ)) (hN : logN ≤ (b : ℝ)) :
    max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * logD) + logN / 800 ≤
      (linearCoarseCoeffHi b mTot : ℝ) / (SCALE : ℝ) :=
  linearCoarseCoeff_le_hi' hD hN

theorem coarse_progression_bound_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N d r b mTot : ℕ} [NeZero d] (hd_odd : Odd d) (hcop : Nat.Coprime r d)
    (hLN42 : 4283 / 100 ≤ Real.log (N : ℝ))
    (hNb : Real.log (N : ℝ) ≤ (b : ℝ))
    (hdM : Real.log (d : ℝ) ≤ (mTot : ℝ))
    (hdN : Real.log (d : ℝ) ≤ Real.log (N : ℝ)) :
    |smoothedPsiAPCoprime
        BuchstabSwitchingK2.SmoothExplicitFormula.cesaroKernel (N : ℝ) 1 d r -
      ((N : ℝ) / 2) / (Nat.totient d : ℝ)| ≤
      Real.sqrt (N : ℝ) * ((linearCoarseCoeffHi b mTot : ℝ) / (SCALE : ℝ)) := by
  have h1 := linear_progression_error_bound_plain hGRH hd_odd hcop hLN42 hdN
  have h2 := linearCoarseCoeff_le_hi hdM hNb
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

noncomputable def linearGoodChenScore (N : ℕ) (volNorm : ℝ) : ℝ :=
  (∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N - p ∧ Ω (N - p) ≤ 2),
      (1 - (p : ℝ) / (N : ℝ))) / (((N : ℝ) / 2) * volNorm)

theorem exists_chen_rep_of_linearGoodChenScore_pos {N : ℕ} {volNorm : ℝ}
    (hN : 0 < N) (hvol : 0 < volNorm) (hpos : 0 < linearGoodChenScore N volNorm) :
    ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  unfold linearGoodChenScore at hpos
  have hden : 0 < ((N : ℝ) / 2) * volNorm := by
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    positivity
  have hsum_pos :
      0 < ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N - p ∧ Ω (N - p) ≤ 2),
          (1 - (p : ℝ) / (N : ℝ)) := by
    by_contra hle
    push Not at hle
    have hdiv_nonpos := div_nonpos_of_nonpos_of_nonneg hle hden.le
    linarith
  have hnonempty :
      ((Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N - p ∧ Ω (N - p) ≤ 2)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_pos
    exact lt_irrefl 0 hsum_pos
  rcases hnonempty with ⟨p, hp⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  refine ⟨p, N - p, hp.2.1, hp.2.2.1, (Nat.add_sub_of_le hp.1.le).symm, hp.2.2.2⟩

abbrev coarseOrdinaryLoDP := coarseOrdLoDP

theorem checkCoarseCellDP_unpack {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    {envTab : CoarseEnvTab} {c : CoarseCellCertDP}
    (hok : checkCoarseCellDP gs trajs envTab c = true) :
    3684 ≤ c.a ∧
    c.a < c.b ∧
    c.zBin < c.yBin ∧
    c.yBin ≤ c.ordCap ∧
    c.b < (c.zBin + 3 * c.yBin) * c.step ∧
    8 ≤ c.zBin * c.step ∧
    8 ≤ c.yBin * c.step ∧
    0 < c.netMarginLo ∧
    ∃ (g gDp : CoarsePrimeGrid) (traj : CoarseDpGridTraj) (ordLo swHi : Int),
      findCoarseGrid gs c.step = some g ∧
      findCoarseGrid gs c.dpStep = some gDp ∧
      findDpTraj trajs c.dpStep = some traj ∧
      5 * c.ordCap * c.step + 5 * gDp.head.thetaCap ≤ 3 * c.a ∧
      coarseOrdinaryLoDP gs trajs c = some ordLo ∧
      coarseSwitchedHiDP gs envTab c = some swHi ∧
      c.netMarginLo = ordLo - swHi := by
  obtain ⟨u⟩ := unpack_checkCoarseCellDP hok
  refine ⟨u.ha3684, by have := u.hab; omega, by have := u.hzy4; omega, u.hy_ord,
    by have := u.hb_lt_zy; omega, u.hz8, u.hy8, u.hnet_pos, ?_⟩
  refine ⟨u.g, u.gDp, u.traj,
    SCALE - c.lowerGapHi - u.lowerCharge - ceilDiv u.firstSum 2 - u.sqSum - (c.tailHi + c.endpointOrdHi),
    ceilDiv (c.smoothedMassHi * ceilDiv (c.volumeRatioHi * (SCALE + c.sieveGapHi)) SCALE) SCALE + u.remHi + c.swEndHi,
    u.hfg, u.hfgDp, u.hftr, u.hcap_bound, ?_, ?_, ?_⟩
  · unfold coarseOrdinaryLoDP coarseOrdLoDP
    have hrat0 : (u.dpRatio == 0) = false := by
      rcases u.hdpRatio_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
    simp only [← u.hdpRatio_def, hrat0, Bool.false_eq_true, ↓reduceIte,
      u.hfg, u.hfgDp, u.hftr, u.hgz, u.hcz, u.hlchg, u.hfw, u.hsw,
      bne_self_eq_false, Bind.bind, Option.bind]
  · unfold coarseSwitchedHiDP
    simp only [u.hfold, u.hrem_to, Bind.bind, Option.bind]
  · have := u.hnet_eq; omega

def CoarseLinearAnalyticPremise (gs : CoarseSharedGrids) (trajs : List CoarseDpGridTraj)
    (envTab : CoarseEnvTab) (envs : List CoarseEnvEntry) : Prop :=
  CitedPremises.UpstreamGRHPremise →
  checkCoarseSharedGrids gs = true →
  (∀ t ∈ trajs, CoarseDpGridTrajValid gs t) →
  envTab.size = envs.length →
  checkCoarseEnvList gs envTab 0 envs = true →
  ∀ (c : CoarseCellCertDP) (g gDp : CoarsePrimeGrid) (traj : CoarseDpGridTraj) (ordLo swHi : Int) (N : ℕ),
    checkCoarseCellDP gs trajs envTab c = true →
    c.b ≤ 57600 →
    300 ≤ c.zBin * c.step →
    (∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step) →
    findCoarseGrid gs c.step = some g →
    findCoarseGrid gs c.dpStep = some gDp →
    findDpTraj trajs c.dpStep = some traj →
    5 * c.ordCap * c.step + 5 * gDp.head.thetaCap ≤ 3 * c.a →
    c.b < (c.zBin + 3 * c.yBin) * c.step →
    Even N →
    (c.a : ℝ) ≤ Real.log (N : ℝ) →
    Real.log (N : ℝ) ≤ (c.b : ℝ) →
    coarseOrdinaryLoDP gs trajs c = some ordLo →
    coarseSwitchedHiDP gs envTab c = some swHi →
    ∃ volNorm : ℝ, 0 < volNorm ∧
      ((ordLo : ℝ) / (SCALE : ℝ) - (swHi : ℝ) / (SCALE : ℝ)) ≤ linearGoodChenScore N volNorm

theorem coarseLinearAnalyticPremise_of_grh
    (gs : CoarseSharedGrids) (trajs : List CoarseDpGridTraj)
    (envTab : CoarseEnvTab) (envs : List CoarseEnvEntry) :
    CoarseLinearAnalyticPremise gs trajs envTab envs := by
  intro hGRH hGrids hTrajs hEnvSz hEnvs c g gDp traj ordLo swHi N
    hok hRight hZ300 hGridMax _ _ _ _ hzy3 hEven hlo hhi hord hsw
  obtain ⟨u⟩ := unpack_checkCoarseCellDP hok
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    simp only [Nat.cast_zero, Real.log_zero] at hlo
    have ha_pos : (0 : ℝ) < (c.a : ℝ) := by
      exact_mod_cast (by have := u.ha3684; omega : 0 < c.a)
    linarith only [hlo, ha_pos]
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast (by have := u.ha3684; omega : 0 < c.a)) hlo
  set Z := Real.exp ((c.zBin * c.step : ℕ) : ℝ)
  set Y := Real.exp ((c.yBin * c.step : ℕ) : ℝ)
  have hV_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even hEven Z
  have hord_bd := coarseOrdLoDP_sound hGRH hGrids hTrajs hGridMax hok hRight hord hEven hlo hhi
  have hsw_bd := coarseSwitchedHiDP_sound hGRH hGrids hTrajs hEnvSz hEnvs hGridMax hok hRight hZ300 hsw hEven hlo hhi
  have hZ1 : 1 ≤ Z := Real.one_le_exp (Nat.cast_nonneg _)
  have hZY : Z ≤ Y :=
    Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right c.step (by have := u.hzy4; omega))
  have hNY : (N : ℝ) < Z * Y ^ 3 := by
    have hlog_lt : Real.log (N : ℝ) < ((c.zBin * c.step : ℕ) : ℝ) + 3 * ((c.yBin * c.step : ℕ) : ℝ) := by
      have h1 : (c.b : ℝ) < (((c.zBin + 3 * c.yBin) * c.step : ℕ) : ℝ) := by exact_mod_cast hzy3
      have h2 : (((c.zBin + 3 * c.yBin) * c.step : ℕ) : ℝ) =
          ((c.zBin * c.step : ℕ) : ℝ) + 3 * ((c.yBin * c.step : ℕ) : ℝ) := by push_cast; ring
      linarith only [hhi, h1, h2]
    have hexp_eq : Z * Y ^ 3 = Real.exp (((c.zBin * c.step : ℕ) : ℝ) + 3 * ((c.yBin * c.step : ℕ) : ℝ)) := by
      dsimp only [Z, Y]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
    rw [hexp_eq, ← Real.exp_log hNR]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hchen := chen_pointwise_weighted_strict_ineq .linear hZ1 hZY hNY
  have hdiff_le :
      ((ordLo : ℝ) / (SCALE : ℝ) - (swHi : ℝ) / (SCALE : ℝ)) *
        (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) ≤
      weightedChenCountStrict .linear N := by
    rw [sub_mul]
    linarith only [hord_bd, hsw_bd, hchen]
  have hstrict_le_good :
      weightedChenCountStrict .linear N ≤
        Real.log (N : ℝ) *
          ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N - p ∧ Ω (N - p) ≤ 2),
            (1 - (p : ℝ) / (N : ℝ)) := by
    unfold weightedChenCountStrict
    rw [Finset.mul_sum]
    have hsub :
        (Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N - p ∧ omegaMult (N - p) ≤ 2) ⊆
        (Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N - p ∧ Ω (N - p) ≤ 2) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
      simpa [ArithmeticFunction.cardFactors_apply, omegaMult] using hp.2.2.2
    refine (Finset.sum_le_sum fun p hp => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_range] at hp
      unfold primeShiftWeight modeWeight
      have h1 : 0 ≤ (1 : ℝ) - (p : ℝ) / (N : ℝ) := by
        have : (p : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNR).mpr (by exact_mod_cast hp.1.le)
        linarith
      have hlog_le : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hp.2.1.pos) (by exact_mod_cast hp.1.le)
      exact mul_le_mul_of_nonneg_right hlog_le h1
    · simp only [Finset.mem_filter, Finset.mem_range] at hp
      have h1 : 0 ≤ (1 : ℝ) - (p : ℝ) / (N : ℝ) := by
        have : (p : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNR).mpr (by exact_mod_cast hp.1.le)
        linarith
      exact mul_nonneg hlogN_pos.le h1
  refine ⟨sieveVolume N Z / Real.log (N : ℝ), div_pos hV_pos hlogN_pos, ?_⟩
  unfold linearGoodChenScore
  have hmode : modeVolumeX .linear (N : ℝ) = (N : ℝ) / 2 := by
    unfold modeVolumeX modeNormConst; ring
  rw [hmode] at hdiff_le
  have hden_pos : 0 < ((N : ℝ) / 2) * sieveVolume N Z := by positivity
  have h1 : (ordLo : ℝ) / (SCALE : ℝ) - (swHi : ℝ) / (SCALE : ℝ) ≤
      (Real.log (N : ℝ) * ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N - p ∧ Ω (N - p) ≤ 2),
        (1 - (p : ℝ) / (N : ℝ))) / (((N : ℝ) / 2) * sieveVolume N Z) :=
    (le_div_iff₀ hden_pos).mpr (hdiff_le.trans hstrict_le_good)
  have hrew :
      (Real.log (N : ℝ) * ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N - p ∧ Ω (N - p) ≤ 2),
        (1 - (p : ℝ) / (N : ℝ))) / (((N : ℝ) / 2) * sieveVolume N Z) =
      (∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N - p ∧ Ω (N - p) ≤ 2),
        (1 - (p : ℝ) / (N : ℝ))) / (((N : ℝ) / 2) * (sieveVolume N Z / Real.log (N : ℝ))) := by
    field_simp [hNR.ne', hV_pos.ne', hlogN_pos.ne']
  exact h1.trans_eq hrew

end BuchstabSwitchingK2.FiniteSlabs
